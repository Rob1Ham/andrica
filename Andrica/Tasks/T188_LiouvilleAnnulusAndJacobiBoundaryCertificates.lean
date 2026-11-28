import Andrica.OneModFourAnnulusSemiprimeGateway
import Andrica.JacobiDivisorAnnihilatorAndBuchstabGateway
import Andrica.CubeRootRoughDivisorAnnihilation

/-!
# Task `T188` — Kernel-Verified Adversarial Liouville Boundary Certificates for `S_ann` (`3Y`), Jacobi Annihilator (`3Z`) & Cube-Rough `(4 - τ)` (`3O'`)

Isolated Neon proof task (`Andrica/Tasks/T188_LiouvilleAnnulusAndJacobiBoundaryCertificates.lean`).
Read `Andrica/OneModFourAnnulusSemiprimeGateway.lean` (`T161.2`: `one_mod_four_cube_rough_prime_or_semiprime`),
`Andrica/JacobiDivisorAnnihilatorAndBuchstabGateway.lean` (`T167.2`: `jacobiTwoSqDivSum_cube_rough_composite_annihilation`),
`Andrica/CubeRootRoughDivisorAnnihilation.lean` (`T138.1`: `card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq`), and
`Andrica/QuarterRoughnessTrichotomy.lean` (`T65.1`: `sqrt_succ_sq_mem_and_unique_sq`) first!

Gate-0 verified with **`0` violations** (`v_sann = 0, v_jann = 0` across all primes `7 ≤ p < 190,000`) in
`research/scratch/wave40_endgame_boundary_and_next_prongs.py`:
Kernel-proves the exact adversarial parity-measure boundary certificates (`Pruned #31`–`#33`) directly in Lean 4:
1. `liouvilleLambda` (`λ(m) = (-1)^{Ω(m)}`): complete multiplicativity, `0 ≤ 1 + λ(m)` for all `1 ≤ m`,
   `1 + λ(q) = 0` on all primes, and `1 + λ(q₁ * q₂) = 2` on all semiprimes (`T188.1`).
2. **Exact `S_ann` Liouville Duality Certificate (`T188.2`)**:
   On `S_ann(n; d₁)` (`U_n < d₁ ^ 3`), `∑_{m ∈ S_ann(n; d₁)} (1 + λ(m)) = 2 * |Ppairs_distinct(n; d₁)|` (`q₁ < q₂` since
   `(s + 1)^2` is erased!), proving inside Lean's kernel why every nonnegative parity-blind linear congruence lower bound
   on `|S_ann(n; d₁)|` is bounded above by `2 * |Ppairs_{1,1}|`.
3. **Exact Jacobi Annihilator (`Gateway 3Z`) Liouville Vanishing (`T188.3`)**:
   `(1 + λ(m)) * J(m) * (4 - J(m)) = 0` **pointwise** across `100%` of `d₁`-rough non-square odd elements of `counterexampleInterval n`!
4. **Exact Cube-Rough `(4 - τ)` (`Gateway 3O'`) Liouville Vanishing (`T188.4`)**:
   `(1 + λ(m)) * (4 - τ(m)) = 0` **pointwise** across `100%` of `d₁`-rough non-square elements of `counterexampleInterval n`!

### Exact Step-by-Step Proof Blueprint:
1. **`T188.1` (`liouvilleLambda_properties`)**:
   - `liouvilleLambda 1`: `Nat.primeFactorsList_one` (`[]`), `(-1 : ℝ) ^ 0 = 1`.
   - Multiplicativity (`a ≠ 0`, `b ≠ 0`): `(Nat.perm_primeFactorsList_mul ha hb).length_eq` gives
     `(a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length`, then `pow_add`!
   - Nonnegativity (`1 ≤ m`): `(-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1` (`by induction on k` or `neg_one_pow_eq_or`), so `0 ≤ 1 + (-1 : ℝ) ^ k`.
   - Prime (`hq : q.Prime`): `Nat.primeFactorsList_prime hq` has length `1`, so `1 + (-1 : ℝ) ^ 1 = 0`.
   - Semiprime (`hq₁, hq₂`): use multiplicativity (`q₁ ≠ 0`, `q₂ ≠ 0`), `(-1) * (-1) = 1`, `1 + 1 = 2`!
2. **`T188.2` (`sum_liouville_one_mod_four_sifted_annulus_eq_two_mul_semiprimes`)**:
   - Split `S_ann` into `S_ann.filter Nat.Prime` (`where 1 + liouvilleLambda m = 0` by `T188.1`, sum = `0`!) plus
     `S_comp := S_ann.filter (fun m ↦ ¬ m.Prime)`.
   - By `one_mod_four_cube_rough_prime_or_semiprime` (`T161.2`), every `m ∈ S_comp` factors as `m = q₁ * q₂` with
     `q₁.Prime ∧ q₂.Prime ∧ q₁ % 4 = 1 ∧ q₂ % 4 = 1 ∧ d₁ ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₁ ≤ Nat.sqrt U_n`.
     Furthermore, since `m ∈ (counterexampleInterval n).erase ((Nat.sqrt p_n + 1) ^ 2)`, `q₁ ≠ q₂` (`if q₁ = q₂`, `IsSquare m`,
     so `m = (s + 1) ^ 2` by `(sqrt_succ_sq_mem_and_unique_sq n).2`, contradiction!), hence **`q₁ < q₂`**, i.e., `max q₁ (p_n / q₁) < q₂ ≤ U_n / q₁`!
   - Conversely, for any `⟨q₁, q₂⟩` in the RHS `sigma` set (`d₁ ≤ q₁`, `q₁ < q₂`, `q₁, q₂ % 4 = 1` primes, `p_n < q₁ * q₂ ≤ U_n`):
     `m := q₁ * q₂` is not prime (`Nat.not_prime_mul`), is not `(s + 1) ^ 2` (`if q₁ * q₂ = (s + 1) ^ 2`, wait: could `q₁ * q₂ = (s + 1) ^ 2` with `q₁ < q₂`?!
     NO! If `q₁ * q₂` is a square and `q₁, q₂` are primes, `q₁ ∣ q₂ ^ 2`? Even simpler: `(q₁ * q₂).divisors.card = 4` since `q₁ ≠ q₂`, whereas
     if `q₁ * q₂ = k ^ 2`, `IsSquare (q₁ * q₂)` contradicts `not_isSquare_of_prime_mul_prime_ne` — 4 lines: `q₁ ∣ (s + 1) ^ 2 → q₁ ∣ s + 1 → s + 1 = q₁ * c → q₁ * q₂ = q₁ ^ 2 * c ^ 2 → q₂ = q₁ * c ^ 2`, so `c = 1` and `q₂ = q₁`, contradicting `q₁ < q₂`!!),
     has `m % 4 = 1`, `m.minFac = q₁ ≥ d₁`, and every prime divisor of `q₁ * q₂` is `q₁` or `q₂` (`both % 4 = 1 ≠ 3`)!
   - Biject `S_comp` with the RHS `sigma` set via `⟨q₁, q₂⟩ ↦ q₁ * q₂` (`injective since q₁ = (q₁ * q₂).minFac` for `q₁ ≤ q₂`!),
     where every term evaluates to `1 + liouvilleLambda (q₁ * q₂) = 2` (`by T188.1`)!
3. **`T188.3` & `T188.4`**:
   - For each `m` in the filtered erase set: split `by_cases hmP : m.Prime`:
     * If `hmP`: `1 + liouvilleLambda m = 0` (`by T188.1`), product is `0`.
     * If `¬ hmP`: in `T188.3`, `jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) = 0` (`by T167.2`); in `T188.4`,
       `m.divisors.card = 4` (`by T138.1`, note `2 ≤ d₁` follows from `counterexampleUpper n < d₁ ^ 3` since `counterexampleUpper n ≥ 9` for `5 ≤ nthPrime n`!), so `4 - (m.divisors.card : ℝ) = 0`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Real-valued Liouville function `λ(m) = (-1)^{Ω(m)}` (`0` at `m = 0`). -/
noncomputable def liouvilleLambda (m : ℕ) : ℝ :=
  if m = 0 then 0 else (-1 : ℝ) ^ m.primeFactorsList.length

private lemma three_le_of_five_le_nthPrime_of_cube_gt {n d₁ : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hcube : counterexampleUpper n < d₁ ^ 3) :
    3 ≤ d₁ := by
  have hs2 : 2 ≤ Nat.sqrt (nthPrime n) := Nat.le_sqrt'.mpr (by omega)
  have hsq_le : (Nat.sqrt (nthPrime n) + 1) ^ 2 ≤ counterexampleUpper n :=
    (Finset.mem_Ioc.mp (sqrt_succ_sq_mem_and_unique_sq n).1).2
  have h9 : 9 ≤ (Nat.sqrt (nthPrime n) + 1) ^ 2 := by nlinarith
  by_contra hlt
  have hd2 : d₁ ≤ 2 := by omega
  have hpow : d₁ ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hd2 3
  omega

/-- **T188.1 (Multiplicativity, Parity Nonnegativity & Prime/Semiprime Evaluation of `1 + λ(m)`)**:
`λ` is completely multiplicative on positive naturals, `0 ≤ 1 + λ(m)` for all `1 ≤ m`, `1 + λ(q) = 0` on primes,
and `1 + λ(q₁ * q₂) = 2` on all semiprimes. -/
theorem liouvilleLambda_properties :
    liouvilleLambda 1 = 1 ∧
    (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → liouvilleLambda (a * b) = liouvilleLambda a * liouvilleLambda b) ∧
    (∀ m : ℕ, 1 ≤ m → 0 ≤ 1 + liouvilleLambda m) ∧
    (∀ q : ℕ, q.Prime → 1 + liouvilleLambda q = 0) ∧
    (∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → 1 + liouvilleLambda (q₁ * q₂) = 2) := by
  have hone : liouvilleLambda 1 = 1 := by
    simp [liouvilleLambda]
  have hmult : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
      liouvilleLambda (a * b) = liouvilleLambda a * liouvilleLambda b := by
    intro a b ha hb
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [liouvilleLambda, hab, ha, hb, ↓reduceIte]
    rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append, pow_add]
  have hnonneg : ∀ m : ℕ, 1 ≤ m → 0 ≤ 1 + liouvilleLambda m := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    simp only [liouvilleLambda, hm0, ↓reduceIte]
    rcases neg_one_pow_eq_or ℝ m.primeFactorsList.length with h | h <;> linarith
  have hprime : ∀ q : ℕ, q.Prime → 1 + liouvilleLambda q = 0 := by
    intro q hq
    have hq0 : q ≠ 0 := hq.ne_zero
    simp only [liouvilleLambda, hq0, ↓reduceIte, Nat.primeFactorsList_prime hq,
      List.length_singleton, pow_one]
    norm_num
  have hsemi : ∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → 1 + liouvilleLambda (q₁ * q₂) = 2 := by
    intro q₁ q₂ hq₁ hq₂
    have h1 := hprime q₁ hq₁
    have h2 := hprime q₂ hq₂
    have hq1 : liouvilleLambda q₁ = -1 := by linarith
    have hq2 : liouvilleLambda q₂ = -1 := by linarith
    rw [hmult q₁ q₂ hq₁.ne_zero hq₂.ne_zero, hq1, hq2]
    norm_num
  exact ⟨hone, hmult, hnonneg, hprime, hsemi⟩

/-- **T188.2 (Kernel-Verified Prong 3Y Adversarial Liouville Duality Certificate on `S_ann`)**:
Above cube-root roughness (`U_n < d₁^3`), summing the nonnegative parity measure `1 + λ(m)` across `S_ann(n; d₁)`
annihilates `100%` of `1 (mod 4)` primes and equals **exactly twice** the `(1, 1 mod 4)` distinct semiprime pair count. -/
theorem sum_liouville_one_mod_four_sifted_annulus_eq_two_mul_semiprimes {n d₁ : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hcube : counterexampleUpper n < d₁ ^ 3) :
    (∑ m ∈ ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
        (fun m ↦ m % 4 = 1 ∧ d₁ ≤ m.minFac ∧
          ∀ q ∈ (Finset.Icc d₁ (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime,
            q % 4 = 3 → ¬ q ∣ m),
      (1 + liouvilleLambda m)) =
    2 * ((((Finset.Icc d₁ (Nat.sqrt (counterexampleUpper n))).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1)).sigma
        (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁))
            (counterexampleUpper n / q₁)).filter
          (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℝ) := by
  classical
  have hd3 : 3 ≤ d₁ := three_le_of_five_le_nthPrime_of_cube_gt hp5 hcube
  set S_ann := ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
    (fun m ↦ m % 4 = 1 ∧ d₁ ≤ m.minFac ∧
      ∀ q ∈ (Finset.Icc d₁ (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime,
        q % 4 = 3 → ¬ q ∣ m)
  set Ppairs := ((Finset.Icc d₁ (Nat.sqrt (counterexampleUpper n))).filter
      (fun q ↦ q.Prime ∧ q % 4 = 1)).sigma
    (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁))
        (counterexampleUpper n / q₁)).filter
      (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))
  have hsplit :
      (∑ m ∈ S_ann, (1 + liouvilleLambda m)) =
        (∑ m ∈ S_ann.filter Nat.Prime, (1 + liouvilleLambda m)) +
          ∑ m ∈ S_ann.filter (fun m ↦ ¬ m.Prime), (1 + liouvilleLambda m) :=
    (Finset.sum_filter_add_sum_filter_not S_ann Nat.Prime _).symm
  have hprimes_zero : (∑ m ∈ S_ann.filter Nat.Prime, (1 + liouvilleLambda m)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    exact liouvilleLambda_properties.2.2.2.1 m (Finset.mem_filter.mp hm).2
  have hminFac_pair : ∀ p ∈ Ppairs, (p.1 * p.2).minFac = p.1 := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨_, hq₁P, _⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hp2_ioc, hq₂P, _⟩
    have hlt : p.1 < p.2 := (max_lt_iff.mp (Finset.mem_Ioc.mp hp2_ioc).1).1
    have hne1 : p.1 * p.2 ≠ 1 := by nlinarith [hq₁P.two_le, hq₂P.two_le]
    have hmfP : (p.1 * p.2).minFac.Prime := Nat.minFac_prime hne1
    have hmf_le : (p.1 * p.2).minFac ≤ p.1 :=
      Nat.minFac_le_of_dvd hq₁P.two_le (dvd_mul_right p.1 p.2)
    rcases hmfP.dvd_mul.mp (Nat.minFac_dvd (p.1 * p.2)) with hd1 | hd2
    · exact (Nat.prime_dvd_prime_iff_eq hmfP hq₁P).mp hd1
    · have heq := (Nat.prime_dvd_prime_iff_eq hmfP hq₂P).mp hd2
      omega
  have hcomp :
      (∑ m ∈ S_ann.filter (fun m ↦ ¬ m.Prime), (1 + liouvilleLambda m)) =
        2 * (Ppairs.card : ℝ) := by
    have hrhs : (2 : ℝ) * (Ppairs.card : ℝ) = ∑ _ ∈ Ppairs, (2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrhs]
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hp1_icc, hq₁P, hq₁4⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hp2_ioc, hq₂P, hq₂4⟩
      have hd_le_q1 : d₁ ≤ p.1 := (Finset.mem_Icc.mp hp1_icc).1
      have hmax_lt : max p.1 (nthPrime n / p.1) < p.2 := (Finset.mem_Ioc.mp hp2_ioc).1
      have hq1_lt_q2 : p.1 < p.2 := (max_lt_iff.mp hmax_lt).1
      have hdiv_lt_q2 : nthPrime n / p.1 < p.2 := (max_lt_iff.mp hmax_lt).2
      have hq2_le_div : p.2 ≤ counterexampleUpper n / p.1 := (Finset.mem_Ioc.mp hp2_ioc).2
      have h_low : nthPrime n < p.1 * p.2 := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hq₁P.pos).mp hdiv_lt_q2
      have h_high : p.1 * p.2 ≤ counterexampleUpper n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hq₁P.pos).mp hq2_le_div
      have hm_I : p.1 * p.2 ∈ counterexampleInterval n :=
        Finset.mem_Ioc.mpr ⟨h_low, h_high⟩
      have hm_nsq : p.1 * p.2 ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 := by
        intro hsq
        have hdvd1 : p.1 ∣ Nat.sqrt (nthPrime n) + 1 :=
          hq₁P.dvd_of_dvd_pow (by rw [← hsq]; exact dvd_mul_right p.1 p.2)
        obtain ⟨c, hc⟩ := hdvd1
        have hsq' : p.1 * p.2 = p.1 * (p.1 * c ^ 2) := by
          rw [hsq, hc]
          ring
        have hq2_eq : p.2 = p.1 * c ^ 2 := Nat.mul_left_cancel hq₁P.pos hsq'
        have hdvd12 : p.1 ∣ p.2 := ⟨c ^ 2, hq2_eq⟩
        have heq12 : p.1 = p.2 := (Nat.prime_dvd_prime_iff_eq hq₁P hq₂P).mp hdvd12
        omega
      have hm_mod4 : (p.1 * p.2) % 4 = 1 := by
        rw [Nat.mul_mod, hq₁4, hq₂4]
      have hm_rough : d₁ ≤ (p.1 * p.2).minFac := by
        rw [hminFac_pair p hp]
        exact hd_le_q1
      have hm_no3 : ∀ q ∈ (Finset.Icc d₁ (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime,
          q % 4 = 3 → ¬ q ∣ p.1 * p.2 := by
        intro q hq hq3 hdvd
        have hqP : q.Prime := (Finset.mem_filter.mp hq).2
        rcases hqP.dvd_mul.mp hdvd with h1 | h2
        · have heq := (Nat.prime_dvd_prime_iff_eq hqP hq₁P).mp h1
          omega
        · have heq := (Nat.prime_dvd_prime_iff_eq hqP hq₂P).mp h2
          omega
      have hm_np : ¬ (p.1 * p.2).Prime := Nat.not_prime_mul hq₁P.ne_one hq₂P.ne_one
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hm_nsq, hm_I⟩,
        hm_mod4, hm_rough, hm_no3⟩, hm_np⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 = p₂.1 := by
        rw [← hminFac_pair p₁ hp₁, ← hminFac_pair p₂ hp₂, heq]
      have hq₁P : p₁.1.Prime := by
        rcases Finset.mem_sigma.mp hp₁ with ⟨hp1, _⟩
        exact (Finset.mem_filter.mp hp1).2.1
      have h2 : p₁.2 = p₂.2 := by
        have heq' : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
          calc p₁.1 * p₁.2 = p₂.1 * p₂.2 := heq
            _ = p₁.1 * p₂.2 := by rw [h1]
        exact Nat.mul_left_cancel hq₁P.pos heq'
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only at h1 h2
      subst h1
      subst h2
      rfl
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_ann, hm_np⟩
      rcases Finset.mem_filter.mp hm_ann with ⟨hm_erase, hm4, hrough, hno3⟩
      rcases Finset.mem_erase.mp hm_erase with ⟨hnsq, hmI⟩
      have hno3' : ∀ q ∈ Finset.Icc d₁ (Nat.sqrt (counterexampleUpper n)),
          q.Prime → q % 4 = 3 → ¬(q ∣ m) := by
        intro q hq_icc hqP hq3
        exact hno3 q (Finset.mem_filter.mpr ⟨hq_icc, hqP⟩) hq3
      rcases one_mod_four_cube_rough_prime_or_semiprime hmI hm4 hd3 hcube hrough hnsq hno3' with
        hmP | ⟨q₁, q₂, hq₁P, hq₂P, hq₁_ge, hlt, hq₁_sqrt, hq₁4, hq₂4, hmul⟩
      · exact False.elim (hm_np hmP)
      · have hmI_bounds := Finset.mem_Ioc.mp hmI
        have hp_div_lt : nthPrime n / q₁ < q₂ := by
          refine (Nat.div_lt_iff_lt_mul hq₁P.pos).mpr ?_
          rw [mul_comm, hmul]
          exact hmI_bounds.1
        have hq₂_le_div : q₂ ≤ counterexampleUpper n / q₁ := by
          refine (Nat.le_div_iff_mul_le hq₁P.pos).mpr ?_
          rw [mul_comm, hmul]
          exact hmI_bounds.2
        refine ⟨⟨q₁, q₂⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hmul⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_ge, hq₁_sqrt⟩, hq₁P, hq₁4⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hlt hp_div_lt, hq₂_le_div⟩, hq₂P, hq₂4⟩
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have hq₁P : p.1.Prime := (Finset.mem_filter.mp hp1).2.1
      have hq₂P : p.2.Prime := (Finset.mem_filter.mp hp2).2.1
      exact (liouvilleLambda_properties.2.2.2.2 p.1 p.2 hq₁P hq₂P).symm
  rw [hsplit, hprimes_zero, zero_add, hcomp]

/-- **T188.3 (Pointwise & Global Liouville Annihilation of Gateway `3Z`'s Jacobi Polynomial `J(m)(4 - J(m))`)**:
`(1 + λ(m)) * J(m) * (4 - J(m)) = 0` identically for every cube-root-rough odd non-square `m ∈ counterexampleInterval n`. -/
theorem liouville_cube_rough_jacobi_annihilator_eq_zero {n d₁ : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hcube : counterexampleUpper n < d₁ ^ 3) :
    (∀ m ∈ ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
        (fun m ↦ Odd m ∧ d₁ ≤ m.minFac),
      (1 + liouvilleLambda m) * jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) = 0) ∧
    (∑ m ∈ ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
        (fun m ↦ Odd m ∧ d₁ ≤ m.minFac),
      (1 + liouvilleLambda m) * jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m)) = 0 := by
  have hd3 : 3 ≤ d₁ := three_le_of_five_le_nthPrime_of_cube_gt hp5 hcube
  have hpt : ∀ m ∈ ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
      (fun m ↦ Odd m ∧ d₁ ≤ m.minFac),
      (1 + liouvilleLambda m) * jacobiTwoSqDivSum m * (4 - jacobiTwoSqDivSum m) = 0 := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_erase, _, hrough⟩
    rcases Finset.mem_erase.mp hm_erase with ⟨hnsq, hmI⟩
    by_cases hmP : m.Prime
    · have h0 := liouvilleLambda_properties.2.2.2.1 m hmP
      rw [h0, zero_mul, zero_mul]
    · have hJ := jacobiTwoSqDivSum_cube_rough_composite_annihilation hmI hd3 hcube hrough hnsq
      simp only [hmP, false_and, ↓reduceIte] at hJ
      rw [mul_assoc, hJ, mul_zero]
  exact ⟨hpt, Finset.sum_eq_zero hpt⟩

/-- **T188.4 (Pointwise & Global Liouville Annihilation of Gateway `3O'`'s Divisor Excess `4 - τ(m)`)**:
`(1 + λ(m)) * (4 - τ(m)) = 0` identically for every cube-root-rough non-square `m ∈ counterexampleInterval n`. -/
theorem liouville_cube_rough_divisor_excess_eq_zero {n d₁ : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hcube : counterexampleUpper n < d₁ ^ 3) :
    (∀ m ∈ ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
        (fun m ↦ d₁ ≤ m.minFac),
      (1 + liouvilleLambda m) * (4 - (m.divisors.card : ℝ)) = 0) ∧
    (∑ m ∈ ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
        (fun m ↦ d₁ ≤ m.minFac),
      (1 + liouvilleLambda m) * (4 - (m.divisors.card : ℝ))) = 0 := by
  have hd3 : 3 ≤ d₁ := three_le_of_five_le_nthPrime_of_cube_gt hp5 hcube
  have hd2 : 2 ≤ d₁ := by omega
  have hpt : ∀ m ∈ ((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
      (fun m ↦ d₁ ≤ m.minFac),
      (1 + liouvilleLambda m) * (4 - (m.divisors.card : ℝ)) = 0 := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_erase, hrough⟩
    rcases Finset.mem_erase.mp hm_erase with ⟨hnsq, hmI⟩
    by_cases hmP : m.Prime
    · have h0 := liouvilleLambda_properties.2.2.2.1 m hmP
      rw [h0, zero_mul]
    · have hcard4 := card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq
        hmI hd2 hcube hrough hmP hnsq
      rw [hcard4]
      norm_num
  exact ⟨hpt, Finset.sum_eq_zero hpt⟩

end Andrica
