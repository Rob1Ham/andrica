import Andrica.Counterexample
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Task `T38` — Stage II Prong 3: Sylvester–Schur Binomial Smoothness `↔` & Kummer Valuation Deficit

Goal: Prove all 5 target `theorem`s below with **zero `sorry`s** and **zero `native_decide`**,
keeping every `def` and `theorem` signature byte-for-byte unchanged.

Consult `research/mathlib_kb/12_wave9_euler_maclaurin_shifted_perron_binom.md` and
`Andrica/Counterexample.lean` first!
-/

namespace Andrica

/-- Exact length `1 + ⌊2 * √p_n⌋₊` of `counterexampleInterval n` (`counterexampleUpper n = nthPrime n + andricaSpan n`). -/
noncomputable def andricaSpan (n : ℕ) : ℕ :=
  1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊

/-- Critical Sylvester–Schur binomial coefficient `C(p_n + 1 + ⌊2√p_n⌋₊, 1 + ⌊2√p_n⌋₊)`. -/
noncomputable def andricaBinom (n : ℕ) : ℕ :=
  Nat.choose (counterexampleUpper n) (andricaSpan n)

private lemma counterexampleUpper_eq_add_andricaSpan (n : ℕ) :
    counterexampleUpper n = nthPrime n + andricaSpan n := by
  rw [counterexampleUpper_eq]
  unfold andricaSpan
  omega

private lemma andricaSpan_le_nthPrime {n : ℕ} (hp5 : 5 ≤ nthPrime n) :
    andricaSpan n ≤ nthPrime n := by
  have hp_pos : (0 : ℝ) < nthPrime n := by exact_mod_cast (by omega : 0 < nthPrime n)
  have hsqrt_lt : Real.sqrt (nthPrime n : ℝ) < (nthPrime n : ℝ) / 2 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have hp5R : (5 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast hp5
    nlinarith
  have hfloor_lt : ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ < nthPrime n :=
    (Nat.floor_lt (by positivity)).mpr (by linarith)
  unfold andricaSpan
  omega

private lemma dvd_andricaBinom_imp_exists_mem_counterexampleInterval {n q : ℕ}
    (hq : Nat.Prime q) (hdvd : q ∣ andricaBinom n) :
    ∃ m ∈ counterexampleInterval n, q ∣ m := by
  have hfac : (nthPrime n + 1).ascFactorial (andricaSpan n) =
      (andricaSpan n).factorial * andricaBinom n := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, ← counterexampleUpper_eq_add_andricaSpan]
    rfl
  have hdvd_asc : q ∣ (nthPrime n + 1).ascFactorial (andricaSpan n) := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hdvd _
  obtain ⟨i, hi, hqi⟩ := (Nat.Prime.dvd_ascFactorial_iff hq).mp hdvd_asc
  refine ⟨nthPrime n + 1 + i, ?_, hqi⟩
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq_add_andricaSpan]
  omega

private lemma prime_dvd_andricaBinom_iff {n q : ℕ}
    (hp5 : 5 ≤ nthPrime n) (hq : Nat.Prime q) (hlt : nthPrime n < q) :
    q ∣ andricaBinom n ↔ ∃ m ∈ counterexampleInterval n, q ∣ m := by
  refine ⟨dvd_andricaBinom_imp_exists_mem_counterexampleInterval hq, ?_⟩
  rintro ⟨m, hm, hqm⟩
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq_add_andricaSpan] at hm
  have hfac : (nthPrime n + 1).ascFactorial (andricaSpan n) =
      (andricaSpan n).factorial * andricaBinom n := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, ← counterexampleUpper_eq_add_andricaSpan]
    rfl
  have hdvd_asc : q ∣ (nthPrime n + 1).ascFactorial (andricaSpan n) := by
    refine (Nat.Prime.dvd_ascFactorial_iff hq).mpr ⟨m - (nthPrime n + 1), by omega, ?_⟩
    convert hqm using 1
    omega
  rw [hfac] at hdvd_asc
  rcases hq.dvd_mul.mp hdvd_asc with hfac_dvd | hbin_dvd
  · exfalso
    have hq_le : q ≤ andricaSpan n := (hq.dvd_factorial).mp hfac_dvd
    have hspan_le : andricaSpan n ≤ nthPrime n := andricaSpan_le_nthPrime hp5
    omega
  · exact hbin_dvd

/-- **T38a (Exact Sylvester–Schur Binomial Roughness Equivalence Above `p_n ≥ 5`)**:
For every `n : ℕ` with `5 ≤ nthPrime n`, `AndricaAt n` holds **if and only if** `andricaBinom n`
has at least one prime divisor strictly greater than `nthPrime n`. -/
theorem andricaAt_iff_exists_prime_dvd_andricaBinom {n : ℕ} (hp5 : 5 ≤ nthPrime n) :
    AndricaAt n ↔ ∃ q : ℕ, Nat.Prime q ∧ nthPrime n < q ∧ q ∣ andricaBinom n := by
  constructor
  · intro h
    obtain ⟨q, hq, hgt, hlt_sq⟩ := (andricaAt_iff_exists_prime_lt_sq n).mp h
    have hq_le : q ≤ counterexampleUpper n := Nat.le_floor hlt_sq.le
    have hq_mem : q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      exact ⟨hgt, hq_le⟩
    have hq_dvd : q ∣ andricaBinom n :=
      (prime_dvd_andricaBinom_iff hp5 hq hgt).mpr ⟨q, hq_mem, dvd_refl q⟩
    exact ⟨q, hq, hgt, hq_dvd⟩
  · rintro ⟨q, hq, hgt, hq_dvd⟩
    obtain ⟨m, hm, hqm⟩ := (prime_dvd_andricaBinom_iff hp5 hq hgt).mp hq_dvd
    have hm_mem := hm
    rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq_add_andricaSpan] at hm
    have hspan_le : andricaSpan n ≤ nthPrime n := andricaSpan_le_nthPrime hp5
    have hm_lt : m < 2 * q := by omega
    obtain ⟨k, hk⟩ := hqm
    have hk_ne_zero : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk_lt_two : k < 2 := by nlinarith
    have hk_eq_one : k = 1 := by omega
    have hm_eq_q : m = q := by rw [hk, hk_eq_one, mul_one]
    rw [hm_eq_q, counterexampleInterval, Finset.mem_Ioc, counterexampleUpper] at hm_mem
    have hle : (q : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp hm_mem.2
    have hne : (q : ℝ) ≠ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      natCast_ne_sqrt_prime_add_one_sq (nthPrime_prime n) q
    exact (andricaAt_iff_exists_prime_lt_sq n).mpr ⟨q, hq, hgt, hle.lt_of_ne hne⟩

/-- **T38b (Endgame Gateway 3B — Binomial Smoothness Reformulation of Full `AndricaConjecture`)**:
Full `AndricaConjecture` holds **if and only if** for every `n : ℕ` with `1,000,000 ≤ nthPrime n`,
`andricaBinom n` is NOT `nthPrime n`-smooth (has a prime factor `q > nthPrime n`). -/
theorem andricaConjecture_iff_binomial_roughness :
    AndricaConjecture ↔
      ∀ n : ℕ, 1000000 ≤ nthPrime n →
        ∃ q : ℕ, Nat.Prime q ∧ nthPrime n < q ∧ q ∣ andricaBinom n := by
  constructor
  · intro h n hn
    exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mp (h n)
  · intro h n
    by_cases hlt : nthPrime n < 1000000
    · exact andricaAt_of_nthPrime_lt_1000000 hlt
    · exact (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mpr (h n (by omega))

/-- **T38c (Kummer Prime-Power & Large-Prime Multiplicity Bounds on `andricaBinom n`)**:
For every `n : ℕ` and `q : ℕ`:
1. `q ^ (andricaBinom n).factorization q ≤ counterexampleUpper n`,
2. if `Nat.sqrt (counterexampleUpper n) < q`, then `(andricaBinom n).factorization q ≤ 1`,
3. if `¬ AndricaAt n` and `nthPrime n ≤ q`, then `(andricaBinom n).factorization q = 0`. -/
theorem factorization_andricaBinom_bounds (n q : ℕ) :
    q ^ (andricaBinom n).factorization q ≤ counterexampleUpper n ∧
      (Nat.sqrt (counterexampleUpper n) < q → (andricaBinom n).factorization q ≤ 1) ∧
      (¬ AndricaAt n → nthPrime n ≤ q → (andricaBinom n).factorization q = 0) := by
  have hupper_pos : 0 < counterexampleUpper n := by
    rw [counterexampleUpper_eq_add_andricaSpan]
    have := two_le_nthPrime n
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.pow_factorization_choose_le hupper_pos
  · intro hsqrt
    have hlt_sq : counterexampleUpper n < q ^ 2 := Nat.sqrt_lt'.mp hsqrt
    exact Nat.factorization_choose_le_one hlt_sq
  · intro hnot hpq
    by_cases hq : Nat.Prime q
    · by_contra hne
      have hdvd : q ∣ andricaBinom n := by
        by_contra hndvd
        exact hne (Nat.factorization_eq_zero_of_not_dvd hndvd)
      obtain ⟨m, hm, hqm⟩ := dvd_andricaBinom_imp_exists_mem_counterexampleInterval hq hdvd
      have hq_lt : q < nthPrime n := prime_dvd_lt_nthPrime_of_not_andricaAt hnot hm hq hqm
      omega
    · exact Nat.factorization_eq_zero_of_not_prime _ hq

/-- **T38d (Prong 3 Scaled Short-Interval Localization of Large Binomial Prime Factors)**:
If `¬ AndricaAt n`, then for every prime `q` with `andricaSpan n < q` and `q ∣ andricaBinom n`,
there exists a **unique** `m ∈ counterexampleInterval n` with `q ∣ m`, and its quotient `a = m / q`
satisfies `2 ≤ a`, `a * (andricaSpan n + 1) ≤ counterexampleUpper n`, and
`nthPrime n < a * q ∧ a * q ≤ counterexampleUpper n`. -/
theorem existsUnique_mul_mem_of_large_prime_dvd_andricaBinom {n q : ℕ}
    (hnot : ¬ AndricaAt n) (hq : Nat.Prime q) (hspan : andricaSpan n < q)
    (hdvd : q ∣ andricaBinom n) :
    (∃! m : ℕ, m ∈ counterexampleInterval n ∧ q ∣ m) ∧
      ∃ a : ℕ, 2 ≤ a ∧ a * (andricaSpan n + 1) ≤ counterexampleUpper n ∧
        nthPrime n < a * q ∧ a * q ≤ counterexampleUpper n := by
  obtain ⟨m, hm, hqm⟩ := dvd_andricaBinom_imp_exists_mem_counterexampleInterval hq hdvd
  have h2sqrt_lt_q : 2 * Real.sqrt (nthPrime n : ℝ) < (q : ℝ) := by
    have hfl : 2 * Real.sqrt (nthPrime n : ℝ) <
        (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : (andricaSpan n : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hspan
    unfold andricaSpan at hcast
    push_cast at hcast
    linarith
  refine ⟨⟨m, ⟨hm, hqm⟩, ?_⟩, ?_⟩
  · intro m' ⟨hm', hqm'⟩
    exact eq_of_dvd_mem_counterexampleInterval hm' hm h2sqrt_lt_q hqm' hqm
  · refine ⟨m / q, ?_, ?_, ?_⟩
    · have hm_not_prime : ¬ Nat.Prime m := not_prime_of_mem_counterexampleInterval hnot hm
      have hmul : (m / q) * q = m := Nat.div_mul_cancel hqm
      have hm_gt : nthPrime n < m := (Finset.mem_Ioc.mp hm).1
      have hne0 : m / q ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        omega
      have hne1 : m / q ≠ 1 := by
        intro h1
        rw [h1, one_mul] at hmul
        exact hm_not_prime (hmul ▸ hq)
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)) hne1.symm)
    · have hmul : (m / q) * q = m := Nat.div_mul_cancel hqm
      have hm_le : m ≤ counterexampleUpper n := (Finset.mem_Ioc.mp hm).2
      calc
        (m / q) * (andricaSpan n + 1) ≤ (m / q) * q :=
          Nat.mul_le_mul_left _ hspan
        _ = m := hmul
        _ ≤ counterexampleUpper n := hm_le
    · have hmul : (m / q) * q = m := Nat.div_mul_cancel hqm
      rw [hmul]
      exact Finset.mem_Ioc.mp hm

open Classical in
/-- **T38e (Quantitative Kummer–Chebyshev Log-Binomial Deficit Inequality Under `¬ AndricaAt n`)**:
If `¬ AndricaAt n`, then `Real.log (andricaBinom n : ℝ)` is bounded above by the Kummer small-prime
contribution (`q ≤ Nat.sqrt (counterexampleUpper n)`), the medium-prime Chebyshev sum (`≤ Chebyshev.theta (andricaSpan n)`),
and the multiplicity-1 prime divisors in `(andricaSpan n, nthPrime n)`:
`Real.log (andricaBinom n : ℝ) ≤ (Nat.primeCounting (Nat.sqrt (counterexampleUpper n)) : ℝ) * Real.log (counterexampleUpper n : ℝ) + Chebyshev.theta (andricaSpan n : ℝ) + ∑ q ∈ (Finset.Ioo (andricaSpan n) (nthPrime n)).filter Nat.Prime, if q ∣ andricaBinom n then Real.log (q : ℝ) else 0`. -/
theorem log_andricaBinom_le_of_not_andricaAt {n : ℕ} (hnot : ¬ AndricaAt n) :
    Real.log (andricaBinom n : ℝ) ≤
      (Nat.primeCounting (Nat.sqrt (counterexampleUpper n)) : ℝ) *
          Real.log (counterexampleUpper n : ℝ) +
        Chebyshev.theta (andricaSpan n : ℝ) +
        ∑ q ∈ (Finset.Ioo (andricaSpan n) (nthPrime n)).filter Nat.Prime,
          if q ∣ andricaBinom n then Real.log (q : ℝ) else 0 := by
  set N := counterexampleUpper n
  set L := andricaSpan n
  set p := nthPrime n
  set s := Nat.sqrt N
  set v : ℕ → ℕ := fun q ↦ (andricaBinom n).factorization q
  have hN_eq : N = p + L := counterexampleUpper_eq_add_andricaSpan n
  have hL_le_N : L ≤ N := by omega
  have hp_ge : 2 ≤ p := two_le_nthPrime n
  have hN_ge : 2 ≤ N := by omega
  have hprod : (∏ q ∈ Finset.range (N + 1), q ^ v q) = andricaBinom n :=
    Nat.prod_pow_factorization_choose N L hL_le_N
  have hlog_eq : Real.log (andricaBinom n : ℝ) =
      ∑ q ∈ Finset.range (N + 1), (v q : ℝ) * Real.log (q : ℝ) := by
    have hcast : (andricaBinom n : ℝ) = ∏ q ∈ Finset.range (N + 1), ((q ^ v q : ℕ) : ℝ) := by
      exact_mod_cast hprod.symm
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      push_cast
      rw [Real.log_pow]
    · intro q _
      rcases eq_or_ne q 0 with rfl | hq0
      · have hv0 : v 0 = 0 := Nat.factorization_eq_zero_of_not_prime _ Nat.not_prime_zero
        simp [hv0]
      · positivity
  set S := (Finset.range p).filter Nat.Prime
  have hlog_filter : Real.log (andricaBinom n : ℝ) =
      ∑ q ∈ S, (v q : ℝ) * Real.log (q : ℝ) := by
    rw [hlog_eq]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_range] at hq
      exact Finset.mem_range.mpr (by omega)
    · intro q _ hq_not
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and] at hq_not
      by_cases hqp : Nat.Prime q
      · have hp_le_q : p ≤ q := by
          by_contra hlt
          exact hq_not (by omega) hqp
        have hv0 : v q = 0 := (factorization_andricaBinom_bounds n q).2.2 hnot hp_le_q
        simp [hv0]
      · have hv0 : v q = 0 := Nat.factorization_eq_zero_of_not_prime _ hqp
        simp [hv0]
  have hsplit : ∑ q ∈ S, (v q : ℝ) * Real.log (q : ℝ) =
      (∑ q ∈ S.filter (· ≤ s), (v q : ℝ) * Real.log (q : ℝ)) +
        ((∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (· ≤ L), (v q : ℝ) * Real.log (q : ℝ)) +
          ∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (fun q ↦ ¬ q ≤ L),
            (v q : ℝ) * Real.log (q : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ s) (fun q ↦ (v q : ℝ) * Real.log (q : ℝ))]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not (S.filter (fun q ↦ ¬ q ≤ s)) (· ≤ L)
      (fun q ↦ (v q : ℝ) * Real.log (q : ℝ))).symm
  have h1 : ∑ q ∈ S.filter (· ≤ s), (v q : ℝ) * Real.log (q : ℝ) ≤
      (Nat.primeCounting s : ℝ) * Real.log (N : ℝ) := by
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hle_sum : ∑ q ∈ S.filter (· ≤ s), (v q : ℝ) * Real.log (q : ℝ) ≤
        ∑ _q ∈ S.filter (· ≤ s), Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      simp only [Finset.mem_filter, S, Finset.mem_range] at hq
      have hqp : Nat.Prime q := hq.1.2
      have hq_pos : 0 < q := hqp.pos
      have hpow_le : q ^ v q ≤ N := (factorization_andricaBinom_bounds n q).1
      have hlog_pow : Real.log ((q ^ v q : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
      push_cast at hlog_pow
      rwa [Real.log_pow] at hlog_pow
    have hcard : (S.filter (· ≤ s)).card ≤ Nat.primeCounting s := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      refine Finset.card_le_card fun q hq ↦ ?_
      simp only [Finset.mem_filter, S, Finset.mem_range] at hq
      exact Nat.mem_primesLE.mpr ⟨hq.2, hq.1.2⟩
    calc
      ∑ q ∈ S.filter (· ≤ s), (v q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S.filter (· ≤ s), Real.log (N : ℝ) := hle_sum
      _ = ((S.filter (· ≤ s)).card : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting s : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hlogN_nonneg
  have h2 : ∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (· ≤ L), (v q : ℝ) * Real.log (q : ℝ) ≤
      Chebyshev.theta (L : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log L]
    calc
      ∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (· ≤ L), (v q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (· ≤ L), Real.log (q : ℝ) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simp only [Finset.mem_filter, S, Finset.mem_range] at hq
            have hq_gt : s < q := by omega
            have hv1 : v q ≤ 1 := (factorization_andricaBinom_bounds n q).2.1 hq_gt
            have hv1R : (v q : ℝ) ≤ 1 := by exact_mod_cast hv1
            have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hq.1.1.2.one_lt.le)
            nlinarith
      _ ≤ ∑ q ∈ Nat.primesLE L, Real.log (q : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro q hq
            simp only [Finset.mem_filter, S, Finset.mem_range] at hq
            exact Nat.mem_primesLE.mpr ⟨hq.2, hq.1.1.2⟩
          · intro q hq _
            exact Real.log_nonneg (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hq).le)
  have h3 : ∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (fun q ↦ ¬ q ≤ L),
        (v q : ℝ) * Real.log (q : ℝ) ≤
      ∑ q ∈ (Finset.Ioo L p).filter Nat.Prime,
        if q ∣ andricaBinom n then Real.log (q : ℝ) else 0 := by
    have hsub : (S.filter (fun q ↦ ¬ q ≤ s)).filter (fun q ↦ ¬ q ≤ L) ⊆
        (Finset.Ioo L p).filter Nat.Prime := by
      intro q hq
      simp only [Finset.mem_filter, S, Finset.mem_range, Finset.mem_Ioo] at hq ⊢
      exact ⟨⟨by omega, hq.1.1.1⟩, hq.1.1.2⟩
    calc
      ∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (fun q ↦ ¬ q ≤ L),
          (v q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ q ∈ (S.filter (fun q ↦ ¬ q ≤ s)).filter (fun q ↦ ¬ q ≤ L),
              if q ∣ andricaBinom n then Real.log (q : ℝ) else 0 := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            simp only [Finset.mem_filter, S, Finset.mem_range] at hq
            have hq_gt : s < q := by omega
            have hv1 : v q ≤ 1 := (factorization_andricaBinom_bounds n q).2.1 hq_gt
            by_cases hdvd : q ∣ andricaBinom n
            · simp only [hdvd, ↓reduceIte]
              have hv1R : (v q : ℝ) ≤ 1 := by exact_mod_cast hv1
              have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) :=
                Real.log_nonneg (by exact_mod_cast hq.1.1.2.one_lt.le)
              nlinarith
            · simp only [hdvd, ↓reduceIte]
              have hv0 : v q = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
              simp [hv0]
      _ ≤ ∑ q ∈ (Finset.Ioo L p).filter Nat.Prime,
            if q ∣ andricaBinom n then Real.log (q : ℝ) else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Ioo] at hq
          split_ifs
          · exact Real.log_nonneg (by exact_mod_cast hq.2.one_lt.le)
          · exact le_rfl
  rw [hlog_filter, hsplit]
  linarith

end Andrica
