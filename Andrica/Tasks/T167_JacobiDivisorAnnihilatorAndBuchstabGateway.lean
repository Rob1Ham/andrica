import Andrica.ChiFourTwistedHyperbolaAndOneModFourBounds

/-!
# Task `T167` — Jacobi Divisor Sum `J(m) = (1 * χ_{-4})(m)` Composite Annihilation & `1 (mod 4)` Gateway `3Z`

Isolated Neon proof task (`Andrica/Tasks/T167_JacobiDivisorAnnihilatorAndBuchstabGateway.lean`).
Read `Andrica/ChiFourTwistedHyperbolaAndOneModFourBounds.lean` (`chiFourReal`, `chiFourReal_mul_and_period_four_sum`),
`Andrica/OneModFourAnnulusSemiprimeGateway.lean` (`T161`), and `Andrica/CubeRootRoughDivisorAnnihilation.lean` (`T138`) first!

Gate-0 verified with **`0` violations across `5,004,999` odd integers and `2,545` intervals `< 10^7`** in
`research/scratch/wave36_r2prim_and_fourth_moment_correlations.py` and `research/scratch/wave36_gate0_t167_t170.py`:
Defines the Fermat-free Jacobi divisor convolution `jacobiTwoSqDivSum (m : ℕ) : ℝ := ∑ d ∈ m.divisors, chiFourReal d`
(`so r₂(m) = 4 * jacobiTwoSqDivSum m` for `m ≥ 1`) and proves:
1. `jacobiTwoSqDivSum_mul_two_and_prime_eval`:
   - Coprime multiplicativity `Nat.Coprime a b → jacobiTwoSqDivSum (a * b) = jacobiTwoSqDivSum a * jacobiTwoSqDivSum b`
     for all `a, b : ℕ` (handle `a = 0` or `b = 0` via `Nat.divisors_zero`; for `a ≠ 0, b ≠ 0`, use `Nat.Coprime.divisors_mul`
     or bijection `(d₁, d₂) ∈ a.divisors ×ˢ b.divisors ↦ d₁ * d₂` with `chiFourReal_mul_and_period_four_sum.1`!).
   - Parity invariance `jacobiTwoSqDivSum (2 * m) = jacobiTwoSqDivSum m` for all `m : ℕ` (`m = 0` trivial; for `m ≠ 0`,
     `chiFourReal d = 0` on even `d`, while odd `d` satisfies `d ∣ 2 * m ↔ d ∣ m` via `(Nat.prime_two.coprime_iff_not_dvd ...)`!).
   - Prime evaluation `p.Prime → jacobiTwoSqDivSum p = if p = 2 then 1 else if p % 4 = 1 then 2 else 0` (`Nat.Prime.divisors`).
   - **Automatic Unramified `3 (mod 4)` Buchstab Annihilation**: `q.Prime → q % 4 = 3 → ¬(q ∣ m) → jacobiTwoSqDivSum (q * m) = 0`
     (`since q.Prime.coprime_iff_not_dvd.mpr gives Nat.Coprime q m, and jacobiTwoSqDivSum q = 0`!).
2. `jacobiTwoSqDivSum_cube_rough_composite_annihilation`:
   Above cube-root roughness (`3 ≤ d`, `U_n < d^3`, `d ≤ m.minFac`) on `m ∈ counterexampleInterval n \ {(s + 1)^2}`,
   **without needing to sieve `3 (mod 4)` primes in `[d, ⌊√U_n⌋]`**:
   `jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) = if m.Prime ∧ m % 4 = 1 then 4 else 0`!
   *Proof hint*: If `m.Prime`, `m ≥ p_n + 1 ≥ 3`, so `m ≠ 2`, hence `J(m) ∈ {2, 0}` and `J(m) * (4 - J(m)) ∈ {4, 0}`.
   If `¬ m.Prime`, by `primeFactorsList_length_le_two_of_cube_gt` (`as in T161.2`), `m = q₁ * q₂` with `d ≤ q₁ < q₂` distinct odd primes,
   hence `Nat.Coprime q₁ q₂` (`(Nat.prime_dvd_prime_iff_eq hq₁ hq₂)`), so `J(m) = J(q₁) * J(q₂)` with `J(q_i) ∈ {0, 2}`,
   giving `J(m) ∈ {0, 4}` and `J(m) * (4 - J(m)) = 0` identically!
3. `squarefree_odd_jacobi_annihilator_nonpos_of_composite`:
   **Global Roughness-Free Squarefree Odd Annihilation (`∀ odd squarefree m ≥ 3`, zero interval or `d` hypothesis!)**:
   Prove first by strong induction on `t` that `Squarefree t → Odd t → jacobiTwoSqDivSum t = 0 ∨ 2 ≤ jacobiTwoSqDivSum t ∨ t = 1`
   (specifically `jacobiTwoSqDivSum t = 0 ∨ 1 ≤ jacobiTwoSqDivSum t`): then on composite squarefree odd `m ≥ 3`,
   factor `m = q₁ * (q₂ * u)` pairwise coprime odd primes `q₁, q₂` to get `J(m) = 0 ∨ 4 ≤ J(m)`!
4. `sum_cube_rough_jacobi_annihilator_eq_and_gateway` (**Endgame Gateway `3Z`**):
   Exact `4 * π_{1 mod 4}(I_n)` identity (when `d ≤ nthPrime n + 1`) and `> 0 → AndricaAt n` sufficiency!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Jacobi two-square divisor convolution `J(m) = ∑_{d ∣ m} χ_{-4}(d)` (`r₂(m) = 4 * J(m)` for `m ≥ 1`). -/
def jacobiTwoSqDivSum (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, chiFourReal d

/-- **T167.1 (Coprime Multiplicativity, `2`-Invariance, Prime Evaluation & Unramified `3 (mod 4)` Buchstab Vanishing)**:
`jacobiTwoSqDivSum` is multiplicative, satisfies `J(2 * m) = J(m)` for all `m`, evaluates to `{1, 2, 0}` on primes,
and vanishes identically on every unramified `3 (mod 4)` prime multiple `q * m` (`¬(q ∣ m)`). -/
theorem jacobiTwoSqDivSum_mul_two_and_prime_eval :
    (∀ a b : ℕ, Nat.Coprime a b →
      jacobiTwoSqDivSum (a * b) = jacobiTwoSqDivSum a * jacobiTwoSqDivSum b) ∧
    (∀ m : ℕ, jacobiTwoSqDivSum (2 * m) = jacobiTwoSqDivSum m) ∧
    (∀ p : ℕ, p.Prime →
      jacobiTwoSqDivSum p = if p = 2 then 1 else if p % 4 = 1 then 2 else 0) ∧
    (∀ q m : ℕ, q.Prime → q % 4 = 3 → ¬(q ∣ m) → jacobiTwoSqDivSum (q * m) = 0) := by
  have hmult : ∀ a b : ℕ, Nat.Coprime a b →
      jacobiTwoSqDivSum (a * b) = jacobiTwoSqDivSum a * jacobiTwoSqDivSum b := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp [jacobiTwoSqDivSum]
    · by_cases hb : b = 0
      · subst hb
        simp [jacobiTwoSqDivSum]
      · unfold jacobiTwoSqDivSum
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
        · intro p hp
          have hp_mem := Finset.mem_product.mp hp
          exact Nat.mem_divisors.mpr
            ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hp_mem.1)
              (Nat.dvd_of_mem_divisors hp_mem.2), mul_ne_zero ha hb⟩
        · intro p₁ hp₁ p₂ hp₂ hmul
          exact hab.mul_injOn_divisors hp₁ hp₂ hmul
        · intro g hg
          obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hg)
          exact ⟨(g₁, g₂), Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨hg₁, ha⟩, Nat.mem_divisors.mpr ⟨hg₂, hb⟩⟩, rfl⟩
        · intro p _
          exact (chiFourReal_mul_and_period_four_sum.1 p.1 p.2).symm
  have htwo : ∀ m : ℕ, jacobiTwoSqDivSum (2 * m) = jacobiTwoSqDivSum m := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      simp [jacobiTwoSqDivSum]
    · unfold jacobiTwoSqDivSum
      have hsplit1 :
          (∑ d ∈ (2 * m).divisors, chiFourReal d) =
            (∑ d ∈ (2 * m).divisors.filter Odd, chiFourReal d) +
              ∑ d ∈ (2 * m).divisors.filter (fun d ↦ ¬ Odd d), chiFourReal d :=
        (Finset.sum_filter_add_sum_filter_not (2 * m).divisors Odd chiFourReal).symm
      have hsplit2 :
          (∑ d ∈ m.divisors, chiFourReal d) =
            (∑ d ∈ m.divisors.filter Odd, chiFourReal d) +
              ∑ d ∈ m.divisors.filter (fun d ↦ ¬ Odd d), chiFourReal d :=
        (Finset.sum_filter_add_sum_filter_not m.divisors Odd chiFourReal).symm
      have heven1 :
          (∑ d ∈ (2 * m).divisors.filter (fun d ↦ ¬ Odd d), chiFourReal d) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [Finset.mem_filter, Nat.odd_iff] at hd
        have hd2 : d % 2 = 0 := by omega
        simp [chiFourReal, hd2]
      have heven2 :
          (∑ d ∈ m.divisors.filter (fun d ↦ ¬ Odd d), chiFourReal d) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [Finset.mem_filter, Nat.odd_iff] at hd
        have hd2 : d % 2 = 0 := by omega
        simp [chiFourReal, hd2]
      have hfilt : (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd_dvd, _⟩, hodd⟩
          have hd2 : ¬ 2 ∣ d := by
            intro h2
            rw [Nat.odd_iff] at hodd
            omega
          have hcop : Nat.Coprime d 2 :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr hd2).symm
          exact ⟨⟨hcop.dvd_of_dvd_mul_left hd_dvd, hm0⟩, hodd⟩
        · rintro ⟨⟨hd_dvd, _⟩, hodd⟩
          exact ⟨⟨dvd_mul_of_dvd_right hd_dvd 2, mul_ne_zero (by norm_num) hm0⟩, hodd⟩
      rw [hsplit1, heven1, add_zero, hsplit2, heven2, add_zero, hfilt]
  have hprime : ∀ p : ℕ, p.Prime →
      jacobiTwoSqDivSum p = if p = 2 then 1 else if p % 4 = 1 then 2 else 0 := by
    intro p hp
    unfold jacobiTwoSqDivSum
    rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
    have hchi1 : chiFourReal 1 = 1 := by simp [chiFourReal]
    rw [hchi1]
    by_cases hp2 : p = 2
    · subst hp2
      have hchi2 : chiFourReal 2 = 0 := by simp [chiFourReal]
      simp [hchi2]
    · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with h1 | h3
      · have hchip : chiFourReal p = 1 := by simp [chiFourReal, hp_odd, h1]
        simp [hp2, h1, hchip]
        norm_num
      · have hchip : chiFourReal p = -1 := by simp [chiFourReal, hp_odd, h3]
        simp [hp2, h3, hchip]
  have hbuch : ∀ q m : ℕ, q.Prime → q % 4 = 3 → ¬(q ∣ m) →
      jacobiTwoSqDivSum (q * m) = 0 := by
    intro q m hq hq3 hndvd
    have hcop : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hndvd
    rw [hmult q m hcop, hprime q hq]
    have hq2 : q ≠ 2 := by omega
    have hq1 : q % 4 ≠ 1 := by omega
    simp [hq2, hq1]
  exact ⟨hmult, htwo, hprime, hbuch⟩

/-- **T167.2 (Exact Cube-Root-Rough Jacobi Polynomial Composite Annihilation)**:
Above cube-root roughness (`3 ≤ d`, `U_n < d^3`, `d ≤ m.minFac`), `J(m) * (4 - J(m))` equals `+4` on `1 (mod 4)` primes
and `0` identically on `3 (mod 4)` primes and on `100%` of non-square composites (`all (1,1), (1,3), (3,1), (3,3) semiprimes`). -/
theorem jacobiTwoSqDivSum_cube_rough_composite_annihilation {n m d : ℕ}
    (hm : m ∈ counterexampleInterval n) (hd3 : 3 ≤ d) (hcube : counterexampleUpper n < d ^ 3)
    (hrough : d ≤ m.minFac) (hnsq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) =
      if m.Prime ∧ m % 4 = 1 then 4 else 0 := by
  obtain ⟨hmult, _, hprime, _⟩ := jacobiTwoSqDivSum_mul_two_and_prime_eval
  have hmI := Finset.mem_Ioc.mp hm
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  by_cases hmP : m.Prime
  · have hm2 : m ≠ 2 := by omega
    rw [hprime m hmP, ite_eq_right hm2]
    by_cases hm1 : m % 4 = 1
    · simp [hmP, hm1]
      norm_num
    · simp [hmP, hm1]
  · simp only [hmP, false_and, ↓reduceIte]
    have hlen : m.primeFactorsList.length ≤ 2 :=
      primeFactorsList_length_le_two_of_cube_gt hm hcube hrough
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
      exact False.elim (hmP (hprod ▸ hqP))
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
        refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hm ?_
        exact ⟨b, by rw [← hab_eq, heq]⟩
      have hcop : Nat.Coprime a b := (Nat.coprime_primes haP hbP).mpr hab_ne
      rw [← hab_eq, hmult a b hcop, hprime a haP, hprime b hbP, ite_eq_right ha2, ite_eq_right hb2]
      split_ifs <;> norm_num
    | _ :: _ :: _ :: _ =>
      simp [hL] at hlen

private lemma jacobiTwoSqDivSum_eq_zero_or_one_le_of_squarefree_odd :
    ∀ t : ℕ, Odd t → Squarefree t →
      jacobiTwoSqDivSum t = 0 ∨ 1 ≤ jacobiTwoSqDivSum t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro hodd hsqf
    obtain ⟨hmult, _, hprime, _⟩ := jacobiTwoSqDivSum_mul_two_and_prime_eval
    by_cases ht0 : t = 0
    · exact absurd (ht0 ▸ hsqf) not_squarefree_zero
    · by_cases ht1 : t = 1
      · subst ht1
        right
        simp [jacobiTwoSqDivSum, chiFourReal]
      · set p := t.minFac
        have hp : p.Prime := Nat.minFac_prime ht1
        have hp_dvd : p ∣ t := Nat.minFac_dvd t
        set u := t / p
        have hpu : p * u = t := Nat.mul_div_cancel' hp_dvd
        have hodd_pu : Odd (p * u) := hpu ▸ hodd
        have hp_odd : Odd p := (Nat.odd_mul.mp hodd_pu).1
        have hu_odd : Odd u := (Nat.odd_mul.mp hodd_pu).2
        have hp2 : p ≠ 2 := by
          intro h2
          rw [h2] at hp_odd
          exact absurd hp_odd (by decide)
        have hu_sqf : Squarefree u := Squarefree.of_mul_right (hpu ▸ hsqf)
        have hp_ndvd_u : ¬ (p ∣ u) := by
          intro hdvd
          have hpp : p * p ∣ t := by
            rw [← hpu]
            exact Nat.mul_dvd_mul_left p hdvd
          exact hp.not_isUnit (hsqf p hpp)
        have hcop : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hp_ndvd_u
        have hu_lt : u < t := Nat.div_lt_self (Nat.pos_of_ne_zero ht0) hp.one_lt
        have ih_u := ih u hu_lt hu_odd hu_sqf
        rw [← hpu, hmult p u hcop, hprime p hp, ite_eq_right hp2]
        split_ifs with hp1
        · rcases ih_u with hu0 | hu1
          · left; rw [hu0, mul_zero]
          · right; linarith
        · left; rw [zero_mul]

/-- **T167.3 (Global Roughness-Free Squarefree Odd Jacobi Annihilator Sign Law)**:
Across all odd squarefree `m ≥ 3` (with zero interval or roughness restriction), `J(m) * (4 - J(m))` equals `+4` on
`1 (mod 4)` primes, `0` on `3 (mod 4)` primes, and is `≤ 0` on every composite. -/
theorem squarefree_odd_jacobi_annihilator_nonpos_of_composite {m : ℕ}
    (hm3 : 3 ≤ m) (hodd : Odd m) (hsqf : Squarefree m) :
    (m.Prime → jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) = if m % 4 = 1 then 4 else 0) ∧
    (¬ m.Prime → jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) ≤ 0) := by
  obtain ⟨hmult, _, hprime, _⟩ := jacobiTwoSqDivSum_mul_two_and_prime_eval
  constructor
  · intro hmP
    have hm2 : m ≠ 2 := by omega
    rw [hprime m hmP, ite_eq_right hm2]
    split_ifs <;> norm_num
  · intro hmNP
    set q₁ := m.minFac
    have hm1 : m ≠ 1 := by omega
    have hq₁ : q₁.Prime := Nat.minFac_prime hm1
    have hq₁_dvd : q₁ ∣ m := Nat.minFac_dvd m
    set v := m / q₁
    have hqv : q₁ * v = m := Nat.mul_div_cancel' hq₁_dvd
    have hodd_qv : Odd (q₁ * v) := hqv ▸ hodd
    have hq₁_odd : Odd q₁ := (Nat.odd_mul.mp hodd_qv).1
    have hv_odd : Odd v := (Nat.odd_mul.mp hodd_qv).2
    have hq₁_ne2 : q₁ ≠ 2 := by
      intro h2
      rw [h2] at hq₁_odd
      exact absurd hq₁_odd (by decide)
    have hv_sqf : Squarefree v := Squarefree.of_mul_right (hqv ▸ hsqf)
    have hq₁_ndvd_v : ¬ (q₁ ∣ v) := by
      intro hdvd
      have hqq : q₁ * q₁ ∣ m := by
        rw [← hqv]
        exact Nat.mul_dvd_mul_left q₁ hdvd
      exact hq₁.not_isUnit (hsqf q₁ hqq)
    have hcop₁ : Nat.Coprime q₁ v := hq₁.coprime_iff_not_dvd.mpr hq₁_ndvd_v
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero] at hqv
      omega
    have hv_ne1 : v ≠ 1 := by
      intro hv1
      rw [hv1, mul_one] at hqv
      exact hmNP (hqv ▸ hq₁)
    set q₂ := v.minFac
    have hq₂ : q₂.Prime := Nat.minFac_prime hv_ne1
    have hq₂_dvd : q₂ ∣ v := Nat.minFac_dvd v
    set u := v / q₂
    have hqu : q₂ * u = v := Nat.mul_div_cancel' hq₂_dvd
    have hodd_qu : Odd (q₂ * u) := hqu ▸ hv_odd
    have hq₂_odd : Odd q₂ := (Nat.odd_mul.mp hodd_qu).1
    have hu_odd : Odd u := (Nat.odd_mul.mp hodd_qu).2
    have hq₂_ne2 : q₂ ≠ 2 := by
      intro h2
      rw [h2] at hq₂_odd
      exact absurd hq₂_odd (by decide)
    have hu_sqf : Squarefree u := Squarefree.of_mul_right (hqu ▸ hv_sqf)
    have hq₂_ndvd_u : ¬ (q₂ ∣ u) := by
      intro hdvd
      have hqq : q₂ * q₂ ∣ v := by
        rw [← hqu]
        exact Nat.mul_dvd_mul_left q₂ hdvd
      exact hq₂.not_isUnit (hv_sqf q₂ hqq)
    have hcop₂ : Nat.Coprime q₂ u := hq₂.coprime_iff_not_dvd.mpr hq₂_ndvd_u
    have hu_ge := jacobiTwoSqDivSum_eq_zero_or_one_le_of_squarefree_odd u hu_odd hu_sqf
    have hm_eq : jacobiTwoSqDivSum m =
        jacobiTwoSqDivSum q₁ * (jacobiTwoSqDivSum q₂ * jacobiTwoSqDivSum u) := by
      rw [← hqv, hmult q₁ v hcop₁, ← hqu, hmult q₂ u hcop₂]
    rw [hm_eq, hprime q₁ hq₁, hprime q₂ hq₂, ite_eq_right hq₁_ne2, ite_eq_right hq₂_ne2]
    split_ifs <;> rcases hu_ge with hu0 | hu1
    · simp [hu0]
    · nlinarith only [hu1]
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp

/-- **T167.4 (Endgame Gateway `3Z` — Exact Cube-Rough `4 * π_{1 mod 4}(I_n)` Identity & Positivity Gateway)**:
When `3 ≤ d ≤ nthPrime n + 1` and `U_n < d^3`, `∑ J(m)(4 - J(m))` equals `4 * #{p ∈ I_n : p.Prime ∧ p % 4 = 1}` identically;
and for any `3 ≤ d` with `U_n < d^3`, strict positivity forces `AndricaAt n`. -/
theorem sum_cube_rough_jacobi_annihilator_eq_and_gateway {n d : ℕ}
    (hd3 : 3 ≤ d) (hcube : counterexampleUpper n < d ^ 3) :
    (d ≤ nthPrime n + 1 →
      ∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
        jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) =
      4 * (((counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ)) ∧
    (0 < ∑ m ∈ (counterexampleInterval n).filter
        (fun m ↦ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
        jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) →
      AndricaAt n) := by
  set I := counterexampleInterval n
  set S := I.filter (fun m ↦ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
  have hterm : ∀ m ∈ S,
      jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) =
        if m.Prime ∧ m % 4 = 1 then (4 : ℝ) else 0 := by
    intro m hmS
    rcases Finset.mem_filter.mp hmS with ⟨hmI, hrough, hnsq⟩
    exact jacobiTwoSqDivSum_cube_rough_composite_annihilation hmI hd3 hcube hrough hnsq
  constructor
  · intro hd_le
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt_eq :
        S.filter (fun p ↦ p.Prime ∧ p % 4 = 1) =
          I.filter (fun p ↦ p.Prime ∧ p % 4 = 1) := by
      ext p
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpI, _, _⟩, hpP, hp4⟩
        exact ⟨hpI, hpP, hp4⟩
      · rintro ⟨hpI, hpP, hp4⟩
        have hpI' := Finset.mem_Ioc.mp hpI
        have hp_min : p.minFac = p := hpP.minFac_eq
        have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
        have hs1 : 1 ≤ Nat.sqrt (nthPrime n) := Nat.le_sqrt'.mpr (by omega)
        have hnsq : p ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 := by
          intro heq
          have hnp : ¬ ((Nat.sqrt (nthPrime n) + 1) ^ 2).Prime := by
            rw [sq]
            exact Nat.not_prime_mul (by omega) (by omega)
          exact hnp (heq ▸ hpP)
        exact ⟨⟨hpI, by omega, hnsq⟩, hpP, hp4⟩
    rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro hpos
    by_contra hnot
    have hzero :
        (∑ m ∈ S, jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m)) = 0 := by
      refine Finset.sum_eq_zero fun m hmS ↦ ?_
      rw [hterm m hmS]
      have hmI : m ∈ I := (Finset.mem_filter.mp hmS).1
      have hmNP : ¬ m.Prime := not_prime_of_mem_counterexampleInterval hnot hmI
      simp [hmNP]
    linarith

end Andrica
