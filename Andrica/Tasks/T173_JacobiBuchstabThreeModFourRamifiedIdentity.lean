import Andrica.JacobiDivisorAnnihilatorAndBuchstabGateway
import Andrica.UnconditionalShortIntervalJacobiAsymptotic

/-!
# Task `T173` — Unramified-`3 (mod 4)`-Free Jacobi Buchstab Identity & `(1, 1 mod 4)` Semiprime Gateway `3Z'`

Isolated Neon proof task (`Andrica/Tasks/T173_JacobiBuchstabThreeModFourRamifiedIdentity.lean`).
Read `Andrica/JacobiDivisorAnnihilatorAndBuchstabGateway.lean` (`T167`: `jacobiTwoSqDivSum`, `jacobiTwoSqDivSum_mul_two_and_prime_eval`,
`jacobiTwoSqDivSum_cube_rough_composite_annihilation`),
`Andrica/UnconditionalShortIntervalJacobiAsymptotic.lean` (`T168.4`: `exists_short_interval_jacobi_and_odd_asymptotic`), and
`Andrica/OneModFourAnnulusSemiprimeGateway.lean` (`T161.3` for the `⟨m.minFac, m / m.minFac⟩` bijection!) first!

Gate-0 verified with **`0` violations across `2,568` intervals `< 10^7` (`v_buch=0, v_cube=0`)** in
`research/scratch/wave37_gate0_t171_t174.py`:
Combines `T167` (`jacobiTwoSqDivSum`) with `T168.4` (`(π / 8) * H + O(p_n^{23/48})` odd Jacobi asymptotic) to prove:
1. `jacobiTwoSqDivSum_odd_buchstab_decomp`:
   For every `n : ℕ` and `3 ≤ d`:
   `∑_{m ∈ I_n, Odd m, d ≤ m.minFac} J(m) = (∑_{m ∈ I_n, Odd m} J(m)) - (∑_{p ∈ [3, d) Prime, p % 4 = 1} ∑_{m ∈ I_n, Odd m, m.minFac = p} J(m)) - (∑_{q ∈ [3, d) Prime, q % 4 = 3} ∑_{m ∈ I_n, Odd m, m.minFac = q, q^2 ∣ m} J(m))`!
   *Proof hint*:
   - Split `I_odd := (counterexampleInterval n).filter Odd` by `d ≤ m.minFac` (`Finset.sum_filter_add_sum_filter_not`).
   - Every `m ∈ I_odd` with `¬ d ≤ m.minFac` satisfies `m ≥ nthPrime n + 1 ≥ 3 > 1`, so `p := m.minFac` is prime (`Nat.minFac_prime`),
     divides `m` (`Nat.minFac_dvd`), and since `Odd m`, `p ≠ 2`, hence `3 ≤ p < d` (`p ∈ (Finset.Ico 3 d).filter Nat.Prime`)
     and `p % 4 = 1 ∨ p % 4 = 3`!
   - Fiber `I_smooth := I_odd.filter (fun m ↦ m.minFac < d)` over `m.minFac ∈ (Finset.Ico 3 d).filter Nat.Prime` (`Finset.sum_fiberwise_of_maps_to`),
     split `(Finset.Ico 3 d).filter Nat.Prime` by `p % 4 = 1` vs `p % 4 = 3`:
   - On `q % 4 = 3` (`q.Prime`): split `(I_odd.filter (fun m ↦ m.minFac = q))` by `q ^ 2 ∣ m`!
     Whenever `¬(q ^ 2 ∣ m)` and `q ∣ m` (`m = q * (m / q)` via `Nat.mul_div_cancel'`), we have `¬(q ∣ m / q)`
     (`else q * q ∣ q * (m / q) = m`), so by **`jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.2` (`T167.1`)**,
     **`jacobiTwoSqDivSum m = jacobiTwoSqDivSum (q * (m / q)) = 0` IDENTICALLY**!
2. `jacobiTwoSqDivSum_cube_rough_prime_and_semiprime_eq`:
   When `3 ≤ d`, `d ≤ nthPrime n + 1`, and `counterexampleUpper n < d ^ 3`:
   `∑_{m ∈ I_n, Odd m, d ≤ m.minFac, m ≠ (s+1)^2} J(m) = 2 * #{p ∈ I_n : p.Prime ∧ p % 4 = 1} + 4 * |Ppairs_{1,1}(n; d)|`!
   *Proof hint*:
   - Split `S_rough := (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)`
     into `S_rough.filter Nat.Prime` and `S_rough.filter (fun m ↦ ¬ m.Prime)`!
   - On `S_rough.filter Nat.Prime`: show `S_rough.filter Nat.Prime = (counterexampleInterval n).filter (fun p ↦ p.Prime ∧ Odd p)`
     (`since d ≤ nthPrime n + 1 ≤ p = p.minFac`, and primes are never squares `(s+1)^2`!), and on odd primes `p`,
     `J(p) = if p % 4 = 1 then 2 else 0` (`T167.1`), giving `2 * #{p ∈ I_n : p.Prime ∧ p % 4 = 1}`!
   - On `S_comp := S_rough.filter (fun m ↦ ¬ m.Prime)`: exactly as in `T167.2`, every `m ∈ S_comp` factors into distinct odd primes
     `q₁ < q₂` (`d ≤ q₁ ≤ ⌊√U_n⌋`, `m = q₁ * q₂`, `q₁ = m.minFac`, `q₂ = m / m.minFac`), with `J(m) = J(q₁) * J(q₂) = 4`
     **if and only if** `q₁ % 4 = 1 ∧ q₂ % 4 = 1`, and `J(m) = 0` otherwise!
     Biject `S_comp.filter (fun m ↦ m.minFac % 4 = 1 ∧ (m / m.minFac) % 4 = 1)` with `Ppairs_{1,1}(n; d)` via
     `m ↦ ⟨m.minFac, m / m.minFac⟩` and `(q₁, q₂) ↦ q₁ * q₂` (`note q₁ * q₂` is odd with `minFac = q₁ ≥ d` and composite since `q₁, q₂ ≥ 3`
     and `q₁ ≠ q₂` gives `≠ (s+1)^2` via `(sqrt_succ_sq_mem_and_unique_sq n).2` or `(Nat.prime_dvd_prime_iff_eq)`!)!
3. `andricaAt_of_jacobi_cube_rough_gt_four_mul_semiprimes` (**Endgame Gateway `3Z'`**):
   For `3 ≤ d` and `counterexampleUpper n < d ^ 3` (`even without d ≤ nthPrime n + 1`!): if `¬ AndricaAt n`, no `m ∈ I_n` is prime,
   so every `m ∈ S_rough` with `J(m) ≠ 0` maps injectively into `Ppairs_{1,1}(n; d)` with `J(m) = 4` (`as in T161.3 + T167.2`),
   giving `∑_{m ∈ S_rough} J(m) ≤ 4 * |Ppairs_{1,1}(n; d)|`, contradiction!
4. `exists_jacobi_rough_add_buchstab_asymptotic`:
   Wires `T173.1` + `T168.4` (`exists_short_interval_jacobi_and_odd_asymptotic`, where `jacobiTwoSqDivSum m` is definitionally
   `∑ d ∈ m.divisors, chiFourReal d`!) in 10 lines!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T173.1 (Exact Unramified-`3 (mod 4)`-Free Jacobi Buchstab Identity on Odd Short-Interval Norms)**:
100% of squarefree `3 (mod 4)` Buchstab prime deletions vanish identically (`J(q * m') = 0`), leaving only
`1 (mod 4)` prime deletions and ramified `q^2 ∣ m` (`q ≡ 3 mod 4`) deletions below `d`. -/
theorem jacobiTwoSqDivSum_odd_buchstab_decomp (n : ℕ) {d : ℕ} (hd3 : 3 ≤ d) :
    ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d ≤ m.minFac),
      jacobiTwoSqDivSum m =
    (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) -
    (∑ p ∈ (Finset.Ico 3 d).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
      ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = p),
        jacobiTwoSqDivSum m) -
    (∑ q ∈ (Finset.Ico 3 d).filter (fun q ↦ q.Prime ∧ q % 4 = 3),
      ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = q ∧ q ^ 2 ∣ m),
        jacobiTwoSqDivSum m) := by
  have _ := hd3
  set I := counterexampleInterval n
  set I_odd := I.filter Odd
  set I_smooth := I_odd.filter (fun m ↦ ¬ d ≤ m.minFac)
  set P_lt := (Finset.Ico 3 d).filter Nat.Prime
  have hsplit :
      (∑ m ∈ I_odd, jacobiTwoSqDivSum m) =
        (∑ m ∈ I_odd.filter (fun m ↦ d ≤ m.minFac), jacobiTwoSqDivSum m) +
          ∑ m ∈ I_smooth, jacobiTwoSqDivSum m :=
    (Finset.sum_filter_add_sum_filter_not I_odd (fun m ↦ d ≤ m.minFac) jacobiTwoSqDivSum).symm
  have hrough_eq :
      I.filter (fun m ↦ Odd m ∧ d ≤ m.minFac) = I_odd.filter (fun m ↦ d ≤ m.minFac) := by
    ext m
    simp only [I_odd, Finset.mem_filter]
    tauto
  have hmaps : ∀ m ∈ I_smooth, m.minFac ∈ P_lt := by
    intro m hm
    simp only [I_smooth, I_odd, Finset.mem_filter] at hm
    rcases hm with ⟨⟨hmI, hmOdd⟩, hnd⟩
    have hmI' := Finset.mem_Ioc.mp hmI
    have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
    have hm_ne1 : m ≠ 1 := by omega
    have hmfP : m.minFac.Prime := Nat.minFac_prime hm_ne1
    have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmf_ne2 : m.minFac ≠ 2 := by
      intro h2
      rw [h2] at hmf_dvd
      obtain ⟨k, hk⟩ := hmf_dvd
      rw [Nat.odd_iff] at hmOdd
      omega
    have hmf3 : 3 ≤ m.minFac := by
      have h2 := hmfP.two_le
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hmf3, Nat.lt_of_not_le hnd⟩, hmfP⟩
  have hfiber :
      (∑ m ∈ I_smooth, jacobiTwoSqDivSum m) =
        ∑ p ∈ P_lt, ∑ m ∈ I.filter (fun m ↦ Odd m ∧ m.minFac = p), jacobiTwoSqDivSum m := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps jacobiTwoSqDivSum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lt : p < d := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
    congr 1
    ext m
    simp only [I_smooth, I_odd, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hmI, hmOdd⟩, _⟩, hmin⟩
      exact ⟨hmI, hmOdd, hmin⟩
    · rintro ⟨hmI, hmOdd, hmin⟩
      exact ⟨⟨⟨hmI, hmOdd⟩, by omega⟩, hmin⟩
  have hP_split :
      (∑ p ∈ P_lt, ∑ m ∈ I.filter (fun m ↦ Odd m ∧ m.minFac = p), jacobiTwoSqDivSum m) =
        (∑ p ∈ (Finset.Ico 3 d).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
          ∑ m ∈ I.filter (fun m ↦ Odd m ∧ m.minFac = p), jacobiTwoSqDivSum m) +
        (∑ q ∈ (Finset.Ico 3 d).filter (fun q ↦ q.Prime ∧ q % 4 = 3),
          ∑ m ∈ I.filter (fun m ↦ Odd m ∧ m.minFac = q), jacobiTwoSqDivSum m) := by
    rw [← Finset.sum_filter_add_sum_filter_not P_lt (fun p ↦ p % 4 = 1)
      (fun p ↦ ∑ m ∈ I.filter (fun m ↦ Odd m ∧ m.minFac = p), jacobiTwoSqDivSum m)]
    congr 1
    · congr 1
      ext p
      simp only [P_lt, Finset.mem_filter]
      tauto
    · congr 1
      ext q
      simp only [P_lt, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨hq3, hqd⟩, hqP⟩, hq1⟩
        have hq2 : q ≠ 2 := by omega
        have hq_odd : q % 2 = 1 := hqP.eq_two_or_odd.resolve_left hq2
        exact ⟨⟨hq3, hqd⟩, hqP, by omega⟩
      · rintro ⟨⟨hq3, hqd⟩, hqP, hq3'⟩
        exact ⟨⟨⟨hq3, hqd⟩, hqP⟩, by omega⟩
  have h3_ram :
      (∑ q ∈ (Finset.Ico 3 d).filter (fun q ↦ q.Prime ∧ q % 4 = 3),
        ∑ m ∈ I.filter (fun m ↦ Odd m ∧ m.minFac = q), jacobiTwoSqDivSum m) =
      (∑ q ∈ (Finset.Ico 3 d).filter (fun q ↦ q.Prime ∧ q % 4 = 3),
        ∑ m ∈ I.filter (fun m ↦ Odd m ∧ m.minFac = q ∧ q ^ 2 ∣ m), jacobiTwoSqDivSum m) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨_, hqP, hq3⟩
    set I_q := I.filter (fun m ↦ Odd m ∧ m.minFac = q)
    rw [← Finset.sum_filter_add_sum_filter_not I_q (fun m ↦ q ^ 2 ∣ m) jacobiTwoSqDivSum]
    have hzero : (∑ m ∈ I_q.filter (fun m ↦ ¬ q ^ 2 ∣ m), jacobiTwoSqDivSum m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rcases Finset.mem_filter.mp hm with ⟨hmq, hndvd2⟩
      have hmin : m.minFac = q := (Finset.mem_filter.mp hmq).2.2
      have hq_dvd : q ∣ m := hmin ▸ Nat.minFac_dvd m
      have hm_eq : q * (m / q) = m := Nat.mul_div_cancel' hq_dvd
      have hndvd : ¬ (q ∣ m / q) := by
        intro hdvd
        apply hndvd2
        rw [sq, ← hm_eq]
        exact Nat.mul_dvd_mul_left q hdvd
      rw [← hm_eq]
      exact jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.2 q (m / q) hqP hq3 hndvd
    rw [hzero, add_zero]
    congr 1
    ext m
    simp only [I_q, Finset.mem_filter]
    tauto
  rw [hrough_eq]
  linarith only [hsplit, hfiber, hP_split, h3_ram]

private lemma prime_mul_minFac_eq_left {q₁ q₂ : ℕ}
    (hq₁P : q₁.Prime) (hq₂P : q₂.Prime) (hlt : q₁ < q₂) :
    (q₁ * q₂).minFac = q₁ := by
  have hm1 : q₁ * q₂ ≠ 1 := by
    have h1 := hq₁P.two_le
    have h2 := hq₂P.two_le
    nlinarith only [h1, h2]
  have hmfP : (q₁ * q₂).minFac.Prime := Nat.minFac_prime hm1
  have hmf_le : (q₁ * q₂).minFac ≤ q₁ :=
    Nat.minFac_le_of_dvd hq₁P.two_le ⟨q₂, rfl⟩
  rcases hmfP.dvd_mul.mp (Nat.minFac_dvd (q₁ * q₂)) with hd1 | hd2
  · exact (Nat.prime_dvd_prime_iff_eq hmfP hq₁P).mp hd1
  · have heq2 := (Nat.prime_dvd_prime_iff_eq hmfP hq₂P).mp hd2
    omega

private lemma sum_cube_rough_comp_eq_four_mul_semiprimes {n d : ℕ}
    (hd3 : 3 ≤ d) (hcube : counterexampleUpper n < d ^ 3) :
    ∑ m ∈ ((counterexampleInterval n).filter
        (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
        (fun m ↦ ¬ m.Prime),
      jacobiTwoSqDivSum m =
    4 * (((((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter
            (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℕ) : ℝ) := by
  have _ := hd3
  set I := counterexampleInterval n
  set S_rough := I.filter
    (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
  set S_comp := S_rough.filter (fun m ↦ ¬ m.Prime)
  set Ppairs :=
    ((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter
        (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
      (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
        (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))
  have hcomp_factor : ∀ m ∈ S_comp,
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ d ≤ q₁ ∧ q₁ < q₂ ∧
        q₁ * q₂ = m ∧ m.minFac = q₁ ∧ m / m.minFac = q₂ := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmR, hmNP⟩
    rcases Finset.mem_filter.mp hmR with ⟨hmI, _, hrough, hnsq⟩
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
      have hab_ne : a ≠ b := by
        intro heq
        apply hnsq
        refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hmI ?_
        exact ⟨b, by rw [← hab_eq, heq]⟩
      have h_order :
          ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ d ≤ q₁ ∧ q₁ < q₂ ∧ q₁ * q₂ = m := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · exact ⟨a, b, haP, hbP, ha_ge, hlt, hab_eq⟩
        · exact ⟨b, a, hbP, haP, hb_ge, hgt, by rw [mul_comm, hab_eq]⟩
      rcases h_order with ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hmul⟩
      have hmf_eq_q₁ : m.minFac = q₁ := by
        rw [← hmul]
        exact prime_mul_minFac_eq_left hq₁P hq₂P hlt
      have hdiv_eq_q₂ : m / m.minFac = q₂ := by
        rw [hmf_eq_q₁, ← hmul, Nat.mul_div_right q₂ hq₁P.pos]
      exact ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hmul, hmf_eq_q₁, hdiv_eq_q₂⟩
    | _ :: _ :: _ :: _ =>
      simp [hL] at hlen
  have hterm : ∀ m ∈ S_comp,
      jacobiTwoSqDivSum m =
        if m.minFac % 4 = 1 ∧ (m / m.minFac) % 4 = 1 then (4 : ℝ) else 0 := by
    intro m hm
    rcases hcomp_factor m hm with ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hmul, hmf_eq, hdiv_eq⟩
    have hq₁_ne2 : q₁ ≠ 2 := by omega
    have hq₂_ne2 : q₂ ≠ 2 := by omega
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁P hq₂P).mpr hlt.ne
    obtain ⟨hmult, _, hprime, _⟩ := jacobiTwoSqDivSum_mul_two_and_prime_eval
    rw [hdiv_eq, hmf_eq]
    conv_lhs => rw [← hmul]
    rw [hmult q₁ q₂ hcop, hprime q₁ hq₁P, hprime q₂ hq₂P,
      ite_eq_right hq₁_ne2, ite_eq_right hq₂_ne2]
    by_cases h1 : q₁ % 4 = 1 <;> by_cases h2 : q₂ % 4 = 1 <;> simp [h1, h2]; norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  set S_11 := S_comp.filter (fun m ↦ m.minFac % 4 = 1 ∧ (m / m.minFac) % 4 = 1)
  have hsum_card :
      (∑ _m ∈ S_11, (4 : ℝ)) = 4 * (S_11.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_card]
  congr 1
  congr 1
  let f : ℕ → Σ _ : ℕ, ℕ := fun m ↦ ⟨m.minFac, m / m.minFac⟩
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ x.1 * x.2
  have hmaps_f : ∀ m ∈ S_11, f m ∈ Ppairs := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmC, hq₁4, hq₂4⟩
    rcases hcomp_factor m hmC with ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hmul, hmf_eq, hdiv_eq⟩
    have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmC).1).1
    have hq₁_sq : q₁ ^ 2 ≤ counterexampleUpper n := by
      have h1 : q₁ * q₁ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hlt.le
      rw [sq]
      exact le_trans h1 (hmul.symm ▸ hmI.2)
    have hq₁_sqrt : q₁ ≤ Nat.sqrt (counterexampleUpper n) := Nat.le_sqrt'.mpr hq₁_sq
    have hp_div_lt : nthPrime n / q₁ < q₂ := by
      refine (Nat.div_lt_iff_lt_mul hq₁P.pos).mpr ?_
      rw [mul_comm, hmul]
      exact hmI.1
    have hq₂_le_div : q₂ ≤ counterexampleUpper n / q₁ := by
      refine (Nat.le_div_iff_mul_le hq₁P.pos).mpr ?_
      rw [mul_comm, hmul]
      exact hmI.2
    dsimp [f, Ppairs]
    rw [Finset.mem_sigma, hdiv_eq, hmf_eq]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_ge, hq₁_sqrt⟩, hq₁P, hmf_eq ▸ hq₁4⟩, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨max_lt hlt hp_div_lt, hq₂_le_div⟩, hq₂P, hdiv_eq ▸ hq₂4⟩
  have hinj_f : Set.InjOn f (S_11 : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hf1 : (f m₁).1 = (f m₂).1 := congrArg (fun z : Σ _ : ℕ, ℕ ↦ z.1) heq
    have hf2 : (f m₁).2 = (f m₂).2 := congrArg (fun z : Σ _ : ℕ, ℕ ↦ z.2) heq
    dsimp [f] at hf1 hf2
    have hprod1 : m₁.minFac * (m₁ / m₁.minFac) = m₁ := Nat.mul_div_cancel' (Nat.minFac_dvd m₁)
    have hprod2 : m₂.minFac * (m₂ / m₂.minFac) = m₂ := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
    rw [← hprod1, ← hprod2, hf2, hf1]
  have hmaps_g : ∀ x ∈ Ppairs, g x ∈ S_11 := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_filter.mp hx1 with ⟨hx1I, hq₁P, hq₁4⟩
    rcases Finset.mem_Icc.mp hx1I with ⟨hq₁_ge, _⟩
    rcases Finset.mem_filter.mp hx2 with ⟨hx2I, hq₂P, hq₂4⟩
    rcases Finset.mem_Ioc.mp hx2I with ⟨hq₂_gt, hq₂_le⟩
    have hlt : x.1 < x.2 := (max_lt_iff.mp hq₂_gt).1
    have hp_div_lt : nthPrime n / x.1 < x.2 := (max_lt_iff.mp hq₂_gt).2
    have hm_gt : nthPrime n < x.1 * x.2 := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hq₁P.pos).mp hp_div_lt
    have hm_le : x.1 * x.2 ≤ counterexampleUpper n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq₁P.pos).mp hq₂_le
    have hmI : g x ∈ I := Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩
    have hq₁_odd : x.1 % 2 = 1 := by omega
    have hq₂_odd : x.2 % 2 = 1 := by omega
    have hm_odd : Odd (g x) := by
      rw [Nat.odd_iff]
      change (x.1 * x.2) % 2 = 1
      rw [Nat.mul_mod, hq₁_odd, hq₂_odd]
    have hmf_eq : (g x).minFac = x.1 := prime_mul_minFac_eq_left hq₁P hq₂P hlt
    have hdiv_eq : g x / (g x).minFac = x.2 := by
      change (x.1 * x.2) / (g x).minFac = x.2
      rw [hmf_eq, Nat.mul_div_right x.2 hq₁P.pos]
    have hm_np : ¬ (g x).Prime := by
      change ¬ (x.1 * x.2).Prime
      exact Nat.not_prime_mul (by omega) (by omega)
    have hm_nsq : g x ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 := by
      intro heq
      set s := Nat.sqrt (nthPrime n) + 1
      have hdvd_s2 : x.2 ∣ s ^ 2 := ⟨x.1, by rw [← heq]; ring⟩
      have hdvd_s : x.2 ∣ s := hq₂P.dvd_of_dvd_pow hdvd_s2
      rcases hdvd_s with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq0 : k = 0 := by omega
        rw [hk_eq0, mul_zero] at hk
        omega
      have heq' : x.1 * x.2 = (x.2 * k ^ 2) * x.2 := by
        change x.1 * x.2 = s ^ 2 at heq
        rw [heq, hk]
        ring
      have hx1_eq : x.1 = x.2 * k ^ 2 := Nat.mul_right_cancel hq₂P.pos heq'
      have hk2 : 1 ≤ k ^ 2 := by nlinarith only [hk1]
      have hx2_le_x1 : x.2 ≤ x.1 := by
        rw [hx1_eq]
        nlinarith only [hk2]
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hmI, hm_odd, hmf_eq ▸ hq₁_ge, hm_nsq⟩, hm_np⟩, hmf_eq ▸ hq₁4, hdiv_eq ▸ hq₂4⟩
  have hinj_g : Set.InjOn g (Ppairs : Set (Σ _ : ℕ, ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁_mem := Finset.mem_sigma.mp hx₁
    have hx₂_mem := Finset.mem_sigma.mp hx₂
    have hq₁P₁ : x₁.1.Prime := (Finset.mem_filter.mp hx₁_mem.1).2.1
    have hq₂P₁ : x₁.2.Prime := (Finset.mem_filter.mp hx₁_mem.2).2.1
    have hlt₁ : x₁.1 < x₁.2 := (max_lt_iff.mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx₁_mem.2).1).1).1
    have hq₁P₂ : x₂.1.Prime := (Finset.mem_filter.mp hx₂_mem.1).2.1
    have hq₂P₂ : x₂.2.Prime := (Finset.mem_filter.mp hx₂_mem.2).2.1
    have hlt₂ : x₂.1 < x₂.2 := (max_lt_iff.mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx₂_mem.2).1).1).1
    have hmf₁ : (g x₁).minFac = x₁.1 := prime_mul_minFac_eq_left hq₁P₁ hq₂P₁ hlt₁
    have hmf₂ : (g x₂).minFac = x₂.1 := prime_mul_minFac_eq_left hq₁P₂ hq₂P₂ hlt₂
    have h1_eq : x₁.1 = x₂.1 := by rw [← hmf₁, heq, hmf₂]
    have h2_eq : x₁.2 = x₂.2 := by
      have hg : x₁.1 * x₁.2 = x₂.1 * x₂.2 := heq
      rw [h1_eq] at hg
      exact Nat.mul_left_cancel hq₁P₂.pos hg
    cases x₁; cases x₂
    simp only at h1_eq h2_eq
    subst h1_eq; subst h2_eq; rfl
  exact le_antisymm
    (Finset.card_le_card_of_injOn f hmaps_f hinj_f)
    (Finset.card_le_card_of_injOn g hmaps_g hinj_g)

/-- **T173.2 (Exact Cube-Root-Rough Jacobi Linear Prime + `(1, 1 mod 4)` Semiprime Identity)**:
Without sieving `3 (mod 4)` primes in `[d, ⌊√U_n⌋]`, `∑ J(m)` across cube-rough non-square odd `m ∈ I_n`
equals `2 * π_{1 mod 4}(I_n) + 4 * |Ppairs_{1,1}(n; d)|` identically. -/
theorem jacobiTwoSqDivSum_cube_rough_prime_and_semiprime_eq {n d : ℕ}
    (hd3 : 3 ≤ d) (hd_le : d ≤ nthPrime n + 1) (hcube : counterexampleUpper n < d ^ 3) :
    ∑ m ∈ (counterexampleInterval n).filter
        (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
      jacobiTwoSqDivSum m =
    2 * (((counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) +
    4 * (((((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter
            (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℕ) : ℝ) := by
  set I := counterexampleInterval n
  set S_rough := I.filter
    (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
  rw [← Finset.sum_filter_add_sum_filter_not S_rough Nat.Prime jacobiTwoSqDivSum]
  have hcomp := sum_cube_rough_comp_eq_four_mul_semiprimes hd3 hcube
  rw [hcomp]
  congr 1
  have hprimes_eq : S_rough.filter Nat.Prime = I.filter Nat.Prime := by
    ext p
    simp only [S_rough, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpI, _, _, _⟩, hpP⟩
      exact ⟨hpI, hpP⟩
    · rintro ⟨hpI, hpP⟩
      have hpI' := Finset.mem_Ioc.mp hpI
      have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
      have hp_ne2 : p ≠ 2 := by omega
      have hp_odd : Odd p := by
        rw [Nat.odd_iff]
        exact hpP.eq_two_or_odd.resolve_left hp_ne2
      have hp_min : p.minFac = p := hpP.minFac_eq
      have hs1 : 1 ≤ Nat.sqrt (nthPrime n) := Nat.le_sqrt'.mpr (by omega)
      have hnsq : p ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 := by
        intro heq
        have hnp : ¬ ((Nat.sqrt (nthPrime n) + 1) ^ 2).Prime := by
          rw [sq]
          exact Nat.not_prime_mul (by omega) (by omega)
        exact hnp (heq ▸ hpP)
      exact ⟨⟨hpI, hp_odd, by omega, hnsq⟩, hpP⟩
  rw [hprimes_eq]
  have hp_term : ∀ p ∈ I.filter Nat.Prime,
      jacobiTwoSqDivSum p = if p % 4 = 1 then (2 : ℝ) else 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
    have hpI' := Finset.mem_Ioc.mp hpI
    have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
    have hp_ne2 : p ≠ 2 := by omega
    rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.1 p hpP, ite_eq_right hp_ne2]
  rw [Finset.sum_congr rfl hp_term, ← Finset.sum_filter]
  have hfilt : (I.filter Nat.Prime).filter (fun p ↦ p % 4 = 1) =
      I.filter (fun p ↦ p.Prime ∧ p % 4 = 1) := by
    ext p
    simp only [Finset.mem_filter]
    tauto
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **T173.3 (Endgame Gateway `3Z'` — Unfiltered Cube-Rough Jacobi `4 * |Ppairs_{1,1}|` Dominance Gateway)**:
Whenever `3 ≤ d`, `counterexampleUpper n < d ^ 3`, and the unfiltered cube-rough Jacobi sum strictly exceeds
`4 * |Ppairs_{1,1}(n; d)|`, `AndricaAt n` holds unconditionally. -/
theorem andricaAt_of_jacobi_cube_rough_gt_four_mul_semiprimes {n d : ℕ}
    (hd3 : 3 ≤ d) (hcube : counterexampleUpper n < d ^ 3)
    (hgt :
      4 * (((((Finset.Icc d (Nat.sqrt (counterexampleUpper n))).filter
              (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
            (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
              (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℕ) : ℝ) <
      ∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
        jacobiTwoSqDivSum m) :
    AndricaAt n := by
  by_contra hnot
  set I := counterexampleInterval n
  set S_rough := I.filter
    (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
  have hno_prime : S_rough.filter Nat.Prime = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m hmS hmP
    have hmI : m ∈ I := (Finset.mem_filter.mp hmS).1
    exact not_prime_of_mem_counterexampleInterval hnot hmI hmP
  have hsum_eq :
      (∑ m ∈ S_rough, jacobiTwoSqDivSum m) =
        ∑ m ∈ S_rough.filter (fun m ↦ ¬ m.Prime), jacobiTwoSqDivSum m := by
    rw [← Finset.sum_filter_add_sum_filter_not S_rough Nat.Prime jacobiTwoSqDivSum,
      hno_prime, Finset.sum_empty, zero_add]
  have hcomp := sum_cube_rough_comp_eq_four_mul_semiprimes hd3 hcube
  linarith only [hgt, hsum_eq, hcomp]

/-- **T173.4 (Unconditional `O(p_n^{23/48})` Jacobi Buchstab Conservation Law Around `(π / 8) * H`)**:
Combines `T173.1` + `T168.4` (`zero GRH!`) across all `n : ℕ` and all `3 ≤ d`. -/
theorem exists_jacobi_rough_add_buchstab_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ n d : ℕ, 3 ≤ d →
      |((∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d ≤ m.minFac),
          jacobiTwoSqDivSum m) +
        (∑ p ∈ (Finset.Ico 3 d).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
          ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = p),
            jacobiTwoSqDivSum m) +
        (∑ q ∈ (Finset.Ico 3 d).filter (fun q ↦ q.Prime ∧ q % 4 = 3),
          ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = q ∧ q ^ 2 ∣ m),
            jacobiTwoSqDivSum m)) -
        (Real.pi / 8) * (andricaSpan n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_short_interval_jacobi_and_odd_asymptotic
  refine ⟨C, hC_pos, fun n d hd3 ↦ ?_⟩
  rw [jacobiTwoSqDivSum_odd_buchstab_decomp n hd3]
  have hcancel :
      (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) -
        (∑ p ∈ (Finset.Ico 3 d).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
          ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = p),
            jacobiTwoSqDivSum m) -
        (∑ q ∈ (Finset.Ico 3 d).filter (fun q ↦ q.Prime ∧ q % 4 = 3),
          ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = q ∧ q ^ 2 ∣ m),
            jacobiTwoSqDivSum m) +
        (∑ p ∈ (Finset.Ico 3 d).filter (fun p ↦ p.Prime ∧ p % 4 = 1),
          ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = p),
            jacobiTwoSqDivSum m) +
        (∑ q ∈ (Finset.Ico 3 d).filter (fun q ↦ q.Prime ∧ q % 4 = 3),
          ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac = q ∧ q ^ 2 ∣ m),
            jacobiTwoSqDivSum m) =
      ∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m := by
    ring
  rw [hcancel]
  exact (hC n).2

end Andrica
