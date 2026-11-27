import Andrica.Counterexample
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Task T41 — Binomial Lower Bound, Exact Hyperbolic Divisor Decomposition & Prong 3C Gateway

Isolated Neon proof task for `Andrica/Counterexample.lean` (Stage II, Wave 10 — Prong 3).
Keep all public `theorem` names and signatures below byte-for-byte unchanged.
-/

namespace Andrica

private lemma counterexampleUpper_eq_add_andricaSpan' (n : ℕ) :
    counterexampleUpper n = nthPrime n + andricaSpan n := by
  rw [counterexampleUpper_eq]
  unfold andricaSpan
  omega

private lemma pow_le_succ_ascFactorial (a : ℕ) :
    ∀ k : ℕ, a ^ k ≤ (a + 1).ascFactorial k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) (pow_le_succ_ascFactorial a k)

private lemma andricaSpan_lt_nthPrime {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    andricaSpan n < nthPrime n := by
  have hp7R : (7 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast hp7
  have hsqrt_lt : 2 * Real.sqrt (nthPrime n : ℝ) < (nthPrime n : ℝ) - 1 := by
    have h1 : Real.sqrt (nthPrime n : ℝ) < ((nthPrime n : ℝ) - 1) / 2 :=
      (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    linarith
  have hfl : (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (nthPrime n : ℝ) :=
    Nat.floor_le (by positivity)
  have hcast : ((1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℕ) : ℝ) < (nthPrime n : ℝ) := by
    push_cast
    linarith
  unfold andricaSpan
  exact Nat.cast_lt.mp hcast

private lemma sqrt_counterexampleUpper_lt_andricaSpan (n : ℕ) :
    Nat.sqrt (counterexampleUpper n) < andricaSpan n := by
  refine Nat.sqrt_lt'.mpr ?_
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hN_le : (counterexampleUpper n : ℝ) ≤ (nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ) + 1 := by
    rw [counterexampleUpper_eq_add_andricaSpan']
    have hfl : (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (nthPrime n : ℝ) :=
      Nat.floor_le (by positivity)
    unfold andricaSpan
    push_cast
    linarith
  have hL_gt : 2 * Real.sqrt (nthPrime n : ℝ) < (andricaSpan n : ℝ) := by
    have hfl : 2 * Real.sqrt (nthPrime n : ℝ) < (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    unfold andricaSpan
    push_cast
    linarith
  have h4p : 4 * (nthPrime n : ℝ) < ((andricaSpan n : ℝ)) ^ 2 := by
    have hsq : (2 * Real.sqrt (nthPrime n : ℝ)) ^ 2 = 4 * (nthPrime n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    nlinarith [Real.sqrt_nonneg (nthPrime n : ℝ)]
  have hsqrt_le : Real.sqrt (nthPrime n : ℝ) ≤ (nthPrime n : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast (by omega : 1 ≤ nthPrime n)
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have hp2R : (2 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast hp2
  have hltR : (counterexampleUpper n : ℝ) < ((andricaSpan n ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_lt.mp hltR

private lemma dvd_andricaBinom_iff_exists_mem {n q : ℕ}
    (hq : Nat.Prime q) (hspan : andricaSpan n < q) :
    q ∣ andricaBinom n ↔ ∃ m ∈ counterexampleInterval n, q ∣ m := by
  have hfac : (nthPrime n + 1).ascFactorial (andricaSpan n) =
      (andricaSpan n).factorial * andricaBinom n := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, ← counterexampleUpper_eq_add_andricaSpan']
    rfl
  constructor
  · intro hdvd
    have hdvd_asc : q ∣ (nthPrime n + 1).ascFactorial (andricaSpan n) := by
      rw [hfac]
      exact dvd_mul_of_dvd_right hdvd _
    obtain ⟨i, hi, hqi⟩ := (Nat.Prime.dvd_ascFactorial_iff hq).mp hdvd_asc
    refine ⟨nthPrime n + 1 + i, ?_, hqi⟩
    rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq_add_andricaSpan']
    omega
  · rintro ⟨m, hm, hqm⟩
    rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq_add_andricaSpan'] at hm
    have hdvd_asc : q ∣ (nthPrime n + 1).ascFactorial (andricaSpan n) := by
      refine (Nat.Prime.dvd_ascFactorial_iff hq).mpr ⟨m - (nthPrime n + 1), by omega, ?_⟩
      convert hqm using 1
      omega
    rw [hfac] at hdvd_asc
    rcases hq.dvd_mul.mp hdvd_asc with hfac_dvd | hbin_dvd
    · exfalso
      have hq_le : q ≤ andricaSpan n := (hq.dvd_factorial).mp hfac_dvd
      omega
    · exact hbin_dvd

private lemma sum_Ioc_prime_log_eq_theta_sub {c b : ℕ} (hcb : c ≤ b) :
    (∑ q ∈ (Finset.Ioc c b).filter Nat.Prime, Real.log (q : ℝ)) =
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (c : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  have hsplit : (Finset.Icc 0 b).filter Nat.Prime =
      (Finset.Icc 0 c).filter Nat.Prime ∪ (Finset.Ioc c b).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hqb⟩, hqp⟩
      by_cases hqc : q ≤ c
      · left; exact ⟨⟨Nat.zero_le _, hqc⟩, hqp⟩
      · right; exact ⟨⟨Nat.lt_of_not_le hqc, hqb⟩, hqp⟩
    · rintro (⟨⟨_, hqc⟩, hqp⟩ | ⟨⟨hqc, hqb⟩, hqp⟩)
      · exact ⟨⟨Nat.zero_le _, le_trans hqc hcb⟩, hqp⟩
      · exact ⟨⟨Nat.zero_le _, hqb⟩, hqp⟩
  have hdisj : Disjoint ((Finset.Icc 0 c).filter Nat.Prime) ((Finset.Ioc c b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [Nat.floor_natCast, Nat.floor_natCast, hsplit, Finset.sum_union hdisj]
  ring

/-- **T41a (Multiplicative Binomial Lower Bound on `andricaBinom n`)**:
For every `n : ℕ`, `(nthPrime n) ^ (andricaSpan n) ≤ (andricaSpan n) ^ (andricaSpan n) * andricaBinom n`,
hence `(andricaSpan n : ℝ) * Real.log ((nthPrime n : ℝ) / (andricaSpan n : ℝ)) ≤ Real.log (andricaBinom n : ℝ)`. -/
theorem log_andricaBinom_ge_span_mul_log_div (n : ℕ) :
    (nthPrime n) ^ (andricaSpan n) ≤ (andricaSpan n) ^ (andricaSpan n) * andricaBinom n ∧
      (andricaSpan n : ℝ) * Real.log ((nthPrime n : ℝ) / (andricaSpan n : ℝ)) ≤
        Real.log (andricaBinom n : ℝ) := by
  set p := nthPrime n
  set L := andricaSpan n
  have hmul : p ^ L ≤ L ^ L * andricaBinom n := by
    have h1 : p ^ L ≤ (p + 1).ascFactorial L := pow_le_succ_ascFactorial p L
    have h2 : (p + 1).ascFactorial L = L.factorial * andricaBinom n := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose, ← counterexampleUpper_eq_add_andricaSpan']
      rfl
    have h3 : L.factorial ≤ L ^ L := Nat.factorial_le_pow L
    calc
      p ^ L ≤ (p + 1).ascFactorial L := h1
      _ = L.factorial * andricaBinom n := h2
      _ ≤ L ^ L * andricaBinom n := Nat.mul_le_mul_right _ h3
  refine ⟨hmul, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (nthPrime_prime n).pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 1 ≤ L := by unfold L andricaSpan; omega
    exact_mod_cast this
  have hbin_pos : (0 : ℝ) < (andricaBinom n : ℝ) := by
    have hL_le : L ≤ counterexampleUpper n := by
      rw [counterexampleUpper_eq_add_andricaSpan']
      omega
    exact_mod_cast Nat.choose_pos hL_le
  have hpow_pos : (0 : ℝ) < ((p ^ L : ℕ) : ℝ) := by exact_mod_cast pow_pos (nthPrime_prime n).pos L
  have hlog : Real.log (((p ^ L : ℕ) : ℝ)) ≤ Real.log (((L ^ L * andricaBinom n : ℕ) : ℝ)) :=
    Real.log_le_log hpow_pos (by exact_mod_cast hmul)
  push_cast at hlog
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  rw [Real.log_div hp_pos.ne' hL_pos.ne']
  linarith

open Classical in
/-- **T41b (Exact Hyperbolic Divisor Bijection for Large Prime Factors of `andricaBinom n`)**:
For every `n : ℕ` with `7 ≤ nthPrime n` (so `andricaSpan n < nthPrime n`), every prime
`q ∈ Finset.Ioc (andricaSpan n) (counterexampleUpper n)` dividing `andricaBinom n` divides a unique
`m ∈ counterexampleInterval n` with quotient `a = m / q ∈ Finset.Icc 1 (counterexampleUpper n / (andricaSpan n + 1))`,
partitioning the large-prime log-sum into `a = 1` (`θ(counterexampleUpper n) - θ(p_n)`) plus the
multi-scale cofactor Chebyshev differences `2 ≤ a ≤ counterexampleUpper n / (andricaSpan n + 1)`! -/
theorem sum_large_prime_dvd_andricaBinom_eq_multiscale_theta {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    (∑ q ∈ (Finset.Ioc (andricaSpan n) (counterexampleUpper n)).filter
        (fun q ↦ Nat.Prime q ∧ q ∣ andricaBinom n),
      Real.log (q : ℝ)) =
    (Chebyshev.theta (counterexampleUpper n : ℝ) - Chebyshev.theta (nthPrime n : ℝ)) +
      ∑ a ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
        (Chebyshev.theta ((counterexampleUpper n / a : ℕ) : ℝ) -
          Chebyshev.theta ((max (andricaSpan n) (nthPrime n / a) : ℕ) : ℝ)) := by
  set p := nthPrime n
  set L := andricaSpan n
  set N := counterexampleUpper n
  have hN_eq : N = p + L := counterexampleUpper_eq_add_andricaSpan' n
  have hL_lt_p : L < p := andricaSpan_lt_nthPrime hp7
  set A := Finset.Icc 1 (N / (L + 1))
  let P : ℕ → Finset ℕ := fun a ↦ (Finset.Ioc (max L (p / a)) (N / a)).filter Nat.Prime
  set Q := (Finset.Ioc L N).filter (fun q ↦ Nat.Prime q ∧ q ∣ andricaBinom n)
  have h2sqrt_lt_of_L_lt : ∀ q : ℕ, L < q → 2 * Real.sqrt (p : ℝ) < (q : ℝ) := by
    intro q hq
    have hfl : 2 * Real.sqrt (p : ℝ) < (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : (L : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq
    unfold L andricaSpan at hcast
    push_cast at hcast
    linarith
  have hQ_eq : Q = A.biUnion P := by
    ext q
    simp only [Q, A, P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hLq, hqN⟩, hqp, hqdvd⟩
      obtain ⟨m, hm, hqm⟩ := (dvd_andricaBinom_iff_exists_mem hqp hLq).mp hqdvd
      have hm_mem := hm
      rw [counterexampleInterval, Finset.mem_Ioc] at hm
      set a := m / q
      have hmul : a * q = m := Nat.div_mul_cancel hqm
      have ha_pos : 0 < a :=
        Nat.div_pos (Nat.le_of_dvd (lt_of_le_of_lt (Nat.zero_le _) hm.1) hqm) hqp.pos
      have ha_upper : a ≤ N / (L + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos L)]
        calc
          a * (L + 1) ≤ a * q := Nat.mul_le_mul_left a hLq
          _ = m := hmul
          _ ≤ N := hm.2
      have hpa_lt_q : p / a < q := by
        rw [Nat.div_lt_iff_lt_mul ha_pos, mul_comm, hmul]
        exact hm.1
      have hq_le_Na : q ≤ N / a := by
        rw [Nat.le_div_iff_mul_le ha_pos, mul_comm, hmul]
        exact hm.2
      exact ⟨a, ⟨ha_pos, ha_upper⟩, ⟨⟨max_lt hLq hpa_lt_q, hq_le_Na⟩, hqp⟩⟩
    · rintro ⟨a, ⟨ha1, ha_upper⟩, ⟨⟨hmax_lt, hq_le_Na⟩, hqp⟩⟩
      have ha_pos : 0 < a := ha1
      have hLq : L < q := lt_of_le_of_lt (le_max_left _ _) hmax_lt
      have hpa_lt_q : p / a < q := lt_of_le_of_lt (le_max_right _ _) hmax_lt
      have hp_lt_aq : p < a * q := by
        rw [mul_comm, ← Nat.div_lt_iff_lt_mul ha_pos]
        exact hpa_lt_q
      have haq_le_N : a * q ≤ N := by
        rw [mul_comm, ← Nat.le_div_iff_mul_le ha_pos]
        exact hq_le_Na
      have hm_mem : a * q ∈ counterexampleInterval n := by
        rw [counterexampleInterval, Finset.mem_Ioc]
        exact ⟨hp_lt_aq, haq_le_N⟩
      have hqdvd_m : q ∣ a * q := dvd_mul_left q a
      have hqdvd : q ∣ andricaBinom n :=
        (dvd_andricaBinom_iff_exists_mem hqp hLq).mpr ⟨a * q, hm_mem, hqdvd_m⟩
      have hq_le_N : q ≤ N := le_trans hq_le_Na (Nat.div_le_self N a)
      exact ⟨⟨hLq, hq_le_N⟩, hqp, hqdvd⟩
  have hdisj : (A : Set ℕ).PairwiseDisjoint P := by
    intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_coe, A, Finset.mem_Icc] at ha₁ ha₂
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hq₁ hq₂
    have hLq : L < q := lt_of_le_of_lt (le_max_left _ _) hq₁.1.1
    have h2sqrt : 2 * Real.sqrt (p : ℝ) < (q : ℝ) := h2sqrt_lt_of_L_lt q hLq
    have ha₁_pos : 0 < a₁ := ha₁.1
    have ha₂_pos : 0 < a₂ := ha₂.1
    have hm₁ : a₁ * q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      refine ⟨?_, ?_⟩
      · rw [mul_comm, ← Nat.div_lt_iff_lt_mul ha₁_pos]
        exact lt_of_le_of_lt (le_max_right _ _) hq₁.1.1
      · rw [mul_comm, ← Nat.le_div_iff_mul_le ha₁_pos]
        exact hq₁.1.2
    have hm₂ : a₂ * q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      refine ⟨?_, ?_⟩
      · rw [mul_comm, ← Nat.div_lt_iff_lt_mul ha₂_pos]
        exact lt_of_le_of_lt (le_max_right _ _) hq₂.1.1
      · rw [mul_comm, ← Nat.le_div_iff_mul_le ha₂_pos]
        exact hq₂.1.2
    have heq : a₁ * q = a₂ * q :=
      eq_of_dvd_mem_counterexampleInterval hm₁ hm₂ h2sqrt (dvd_mul_left q a₁) (dvd_mul_left q a₂)
    have hq_pos : 0 < q := hq₁.2.pos
    exact hne (Nat.mul_right_cancel hq_pos heq)
  rw [hQ_eq, Finset.sum_biUnion hdisj]
  have hinner : ∀ a ∈ A, (∑ q ∈ P a, Real.log (q : ℝ)) =
      Chebyshev.theta ((N / a : ℕ) : ℝ) -
        Chebyshev.theta ((max L (p / a) : ℕ) : ℝ) := by
    intro a ha
    simp only [A, Finset.mem_Icc] at ha
    have hle1 : L ≤ N / a := by
      have h1 : a * (L + 1) ≤ N := (Nat.le_div_iff_mul_le (Nat.succ_pos L)).mp ha.2
      have h2 : L + 1 ≤ N / a := (Nat.le_div_iff_mul_le ha.1).mpr (by linarith)
      omega
    have hle2 : p / a ≤ N / a := Nat.div_le_div_right (by omega)
    exact sum_Ioc_prime_log_eq_theta_sub (max_le hle1 hle2)
  rw [Finset.sum_congr rfl hinner]
  have h1_le : 1 ≤ N / (L + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos L)]
    omega
  dsimp only [A]
  rw [← Finset.insert_Icc_add_one_left_eq_Icc h1_le, Finset.sum_insert (by simp)]
  have h1_term : Chebyshev.theta ((N / 1 : ℕ) : ℝ) -
      Chebyshev.theta ((max L (p / 1) : ℕ) : ℝ) =
      Chebyshev.theta (N : ℝ) - Chebyshev.theta (p : ℝ) := by
    simp [Nat.div_one, max_eq_right hL_lt_p.le]
  rw [h1_term]
  norm_num

/-- **T41c (Exact Zero-Slack Hyperbolic Identity for Short-Interval `θ` Above `p_n ≥ 7`)**:
Expresses `θ(counterexampleUpper n) - θ(nthPrime n)` with **zero inequality slack** as
`log (andricaBinom n)` minus the small-prime Kummer carry sum (`q ≤ andricaSpan n`) minus the
multi-scale cofactor `θ`-sum (`2 ≤ a ≤ counterexampleUpper n / (andricaSpan n + 1)`). -/
theorem theta_counterexampleUpper_sub_eq_hyperbolic {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    Chebyshev.theta (counterexampleUpper n : ℝ) - Chebyshev.theta (nthPrime n : ℝ) =
      Real.log (andricaBinom n : ℝ) -
        (∑ q ∈ Nat.primesLE (andricaSpan n),
          ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) -
        ∑ a ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
          (Chebyshev.theta ((counterexampleUpper n / a : ℕ) : ℝ) -
            Chebyshev.theta ((max (andricaSpan n) (nthPrime n / a) : ℕ) : ℝ)) := by
  set p := nthPrime n
  set L := andricaSpan n
  set N := counterexampleUpper n
  set v : ℕ → ℕ := fun q ↦ (andricaBinom n).factorization q
  have hN_eq : N = p + L := counterexampleUpper_eq_add_andricaSpan' n
  have hL_le_N : L ≤ N := by omega
  have hbin_pos : 0 < andricaBinom n := Nat.choose_pos hL_le_N
  have hprod : (∏ q ∈ Finset.range (N + 1), q ^ v q) = andricaBinom n :=
    Nat.prod_pow_factorization_choose N L hL_le_N
  have hlog_range : Real.log (andricaBinom n : ℝ) =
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
  have hlog_primes : Real.log (andricaBinom n : ℝ) =
      ∑ q ∈ Nat.primesLE N, (v q : ℝ) * Real.log (q : ℝ) := by
    rw [hlog_range]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro q hq
      rw [Nat.mem_primesLE] at hq
      exact Finset.mem_range.mpr (by omega)
    · intro q _ hq_not
      rw [Nat.mem_primesLE] at hq_not
      by_cases hqp : Nat.Prime q
      · exfalso
        have hqN : q ≤ N := by
          have := Finset.mem_range.mp ‹q ∈ Finset.range (N + 1)›
          omega
        exact hq_not ⟨hqN, hqp⟩
      · have hv0 : v q = 0 := Nat.factorization_eq_zero_of_not_prime _ hqp
        simp [hv0]
  have hsplit_primes : Nat.primesLE N =
      Nat.primesLE L ∪ (Finset.Ioc L N).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_union, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hqN, hqp⟩
      by_cases hqL : q ≤ L
      · left; exact ⟨hqL, hqp⟩
      · right; exact ⟨⟨Nat.lt_of_not_le hqL, hqN⟩, hqp⟩
    · rintro (⟨hqL, hqp⟩ | ⟨⟨_, hqN⟩, hqp⟩)
      · exact ⟨le_trans hqL hL_le_N, hqp⟩
      · exact ⟨hqN, hqp⟩
  have hdisj_primes : Disjoint (Nat.primesLE L) ((Finset.Ioc L N).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Nat.mem_primesLE] at h1
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h2
    omega
  have hsqrt_lt : Nat.sqrt N < L := sqrt_counterexampleUpper_lt_andricaSpan n
  have hlarge_eq :
      (∑ q ∈ (Finset.Ioc L N).filter Nat.Prime, (v q : ℝ) * Real.log (q : ℝ)) =
      ∑ q ∈ (Finset.Ioc L N).filter (fun q ↦ Nat.Prime q ∧ q ∣ andricaBinom n),
        Real.log (q : ℝ) := by
    have hite :
        (∑ q ∈ (Finset.Ioc L N).filter Nat.Prime, (v q : ℝ) * Real.log (q : ℝ)) =
        ∑ q ∈ (Finset.Ioc L N).filter Nat.Prime,
          if q ∣ andricaBinom n then Real.log (q : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
      have hq_sqrt : Nat.sqrt N < q := lt_trans hsqrt_lt hq.1.1
      have hv1 : v q ≤ 1 := (factorization_andricaBinom_bounds n q).2.1 hq_sqrt
      by_cases hdvd : q ∣ andricaBinom n
      · have hv_pos : 0 < v q := Nat.Prime.factorization_pos_of_dvd hq.2 hbin_pos.ne' hdvd
        have hv_eq : v q = 1 := by omega
        simp [hdvd, hv_eq]
      · have hv0 : v q = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
        simp [hdvd, hv0]
    rw [hite, ← Finset.sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    tauto
  rw [hlog_primes, hsplit_primes, Finset.sum_union hdisj_primes, hlarge_eq,
    sum_large_prime_dvd_andricaBinom_eq_multiscale_theta hp7]
  linarith

/-- **T41d (Endgame Gateway 3C — Multi-Scale Hyperbolic `θ` Deficit Implies `AndricaAt n`)**:
Whenever the small-prime Kummer carry sum plus the multi-scale cofactor `θ`-sum is strictly less
than `Real.log (andricaBinom n : ℝ)` (`7 ≤ nthPrime n`), `AndricaAt n` holds! -/
theorem andricaAt_of_hyperbolic_theta_deficit {n : ℕ} (hp7 : 7 ≤ nthPrime n)
    (hdef :
      (∑ q ∈ Nat.primesLE (andricaSpan n),
          ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ a ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
          (Chebyshev.theta ((counterexampleUpper n / a : ℕ) : ℝ) -
            Chebyshev.theta ((max (andricaSpan n) (nthPrime n / a) : ℕ) : ℝ))) <
        Real.log (andricaBinom n : ℝ)) :
    AndricaAt n := by
  have hid := theta_counterexampleUpper_sub_eq_hyperbolic hp7
  have htheta : Chebyshev.theta (nthPrime n : ℝ) <
      Chebyshev.theta (counterexampleUpper n : ℝ) := by
    linarith
  have hfloor : Chebyshev.theta ((Real.sqrt (nthPrime n : ℝ) + 1) ^ 2) =
      Chebyshev.theta (counterexampleUpper n : ℝ) := by
    rw [Chebyshev.theta_eq_theta_coe_floor]
    rfl
  exact (andricaAt_iff_theta_lt_sq n).mpr (hfloor ▸ htheta)

end Andrica
