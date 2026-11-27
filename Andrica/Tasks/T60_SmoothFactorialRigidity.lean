import Andrica.MaximalSmoothDivisor
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Task `T60` — Upper-Octave `maxSmoothDiv` Rigidity & Exact Smooth-Set Factorial Valuation Bound

Isolated Neon proof task (`Andrica/Tasks/T60_SmoothFactorialRigidity.lean`).
Read `Andrica/MaximalSmoothDivisor.lean`, `Andrica/Counterexample.lean` (`ascFactorial_eq_factorial_mul_choose`),
and `research/mathlib_kb/18_wave15_sieve_vandermonde_minkowski_poisson.md` first!

Establishes for **every `n : ℕ`** (`0` violations across `664,579` primes):
1. `maxSmoothDiv_eq_of_upper_octave_prime_dvd` (`T60.1`): For any prime `q ≤ s + 1` with `U_n < 2 * q^2`
   and `m ∈ counterexampleInterval n \ {s * (s + 1), (s + 1) ^ 2}`, `q ∣ m ↔ maxSmoothDiv n m = q` and
   `q ∣ m → s + 2 ≤ m / q`!
2. `smooth_card_log_add_span_log_two_le_factorial_binom` (`T60.2`): Under `¬ AndricaAt n`, defining
   `g m := if m ∈ andricaSmoothSet n then m else maxSmoothDiv n m` embeds `∏_{m ∈ I_n} g m` as a divisor of
   the `(s + 1)`-smooth part of `(U_n)! / (p_n)! = H! * andricaBinom n`, proving:
   `|Smooth| * log((p_n + 1)/2) + H * log 2 ≤ ∑_{q ∈ primesLE (s + 1)} (v_q(H!) + v_q(C(U_n, H))) * log q`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma succ_mul_pred_lt_sq {a : ℕ} (ha : 1 ≤ a) : (a + 1) * (a - 1) < a ^ 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨b, rfl⟩
  simp only [Nat.add_one_sub_one]
  nlinarith

/-- **T60.1 (Upper-Octave Rigidity of `maxSmoothDiv`)**:
For every `n : ℕ`, prime `q ≤ Nat.sqrt (nthPrime n) + 1` with `counterexampleUpper n < 2 * q ^ 2`,
and `m ∈ counterexampleInterval n` outside `{s * (s + 1), (s + 1) ^ 2}` (`s = Nat.sqrt (nthPrime n)`),
`q` divides `m` if and only if `maxSmoothDiv n m = q`, and in that case `s + 2 ≤ m / q`. -/
theorem maxSmoothDiv_eq_of_upper_octave_prime_dvd {n m q : ℕ}
    (hm : m ∈ counterexampleInterval n)
    (hne1 : m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1))
    (hne2 : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
    (hq : q.Prime) (hq_le : q ≤ Nat.sqrt (nthPrime n) + 1)
    (hq_gt : counterexampleUpper n < 2 * q ^ 2) :
    (q ∣ m ↔ maxSmoothDiv n m = q) ∧ (q ∣ m → Nat.sqrt (nthPrime n) + 2 ≤ m / q) := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  have hmI := Finset.mem_Ioc.mp hm
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hpm : p < m := hmI.1
  have hmU : m ≤ U := hmI.2
  have hm0 : m ≠ 0 := by omega
  have hs1 : 1 ≤ s := by
    rw [show s = Nat.sqrt p from rfl]
    exact Nat.sqrt_pos.mpr (by omega)
  have hsq_le : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hU_eq : U = p + 1 + Nat.sqrt (4 * p) := by
    change counterexampleUpper n = nthPrime n + 1 + Nat.sqrt (4 * nthPrime n)
    rw [counterexampleUpper_eq, add_assoc,
      show 1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ = andricaSpan n from rfl,
      andricaSpan_eq_one_add_natSqrt]
    omega
  have h2s_le : 2 * s ≤ Nat.sqrt (4 * p) := by
    refine Nat.le_sqrt.mpr ?_
    nlinarith
  have hU_ge : (s + 1) ^ 2 ≤ U := by
    nlinarith
  obtain ⟨hd_dvd, hd1, hd_le, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
  set d := maxSmoothDiv n m
  have hq_dvd_iff : q ∣ m ↔ d = q := by
    constructor
    · intro hqm
      have hq_le_d : q ≤ d := hd_max q hqm hq_le
      set c := m / d
      have hdc : d * c = m := Nat.mul_div_cancel' hd_dvd
      have hqd : q ∣ d := by
        by_contra hnqd
        have hqc : q ∣ c := by
          have hqdc : q ∣ d * c := hdc ▸ hqm
          exact (hq.dvd_mul.mp hqdc).resolve_left hnqd
        obtain ⟨k, hk⟩ := hqc
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hk
          rw [hk, mul_zero] at hdc
          omega
        have hqd_lt : q < d := lt_of_le_of_ne hq_le_d (fun h ↦ hnqd (h ▸ dvd_rfl))
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)) with hk2 | hk1
        · have : 2 * q ^ 2 + 2 * q ≤ m := by
            rw [← hdc, hk]
            nlinarith
          nlinarith [hq.pos]
        · have hk1' : k = 1 := hk1.symm
          have hceqq : c = q := by rw [hk, hk1', mul_one]
          rw [hceqq] at hdc
          have hd_le' : d ≤ s + 1 := hd_le
          have hq_le_s : q ≤ s := by omega
          by_cases hds1 : d = s + 1
          · by_cases hqs : q = s
            · exact hne1 (by rw [← hdc, hds1, hqs, mul_comm])
            · have hq_lt_s : q + 1 ≤ s := by omega
              have hmq_le : m ≤ (s + 1) * (s - 1) := by
                rw [← hdc, hds1]
                exact Nat.mul_le_mul_left _ (by omega)
              have hss_lt : (s + 1) * (s - 1) < s ^ 2 := succ_mul_pred_lt_sq hs1
              omega
          · have hmq_le : m ≤ s * s := by
              rw [← hdc]
              exact Nat.mul_le_mul (by omega) hq_le_s
            nlinarith
      obtain ⟨t, ht⟩ := hqd
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at ht
        omega
      have ht_lt2 : t < 2 := by
        by_contra ht2
        push Not at ht2
        have h2q_le_d : 2 * q ≤ d := by rw [ht]; nlinarith
        have h2q_le_s1 : 2 * q ≤ s + 1 := le_trans h2q_le_d hd_le
        have h4q_le : 4 * q ^ 2 ≤ (s + 1) ^ 2 := by nlinarith
        nlinarith
      have ht1 : t = 1 := by omega
      rw [ht, ht1, mul_one]
    · intro hdq
      rw [← hdq]
      exact hd_dvd
  refine ⟨hq_dvd_iff, ?_⟩
  intro hqm
  set r := m / q
  have hqr : q * r = m := Nat.mul_div_cancel' hqm
  by_contra hlt
  push Not at hlt
  have hr_le : r ≤ s + 1 := by omega
  by_cases hqs1 : q = s + 1
  · by_cases hrs1 : r = s + 1
    · exact hne2 (by rw [← hqr, hqs1, hrs1]; ring)
    · by_cases hrs : r = s
      · exact hne1 (by rw [← hqr, hqs1, hrs, mul_comm])
      · have hr_lt_s : r + 1 ≤ s := by omega
        have hm_le : m ≤ (s + 1) * (s - 1) := by
          rw [← hqr, hqs1]
          exact Nat.mul_le_mul_left _ (by omega)
        have hss_lt : (s + 1) * (s - 1) < s ^ 2 := succ_mul_pred_lt_sq hs1
        omega
  · have hqs : q ≤ s := by omega
    by_cases hrs1 : r = s + 1
    · by_cases hqs' : q = s
      · exact hne1 (by rw [← hqr, hqs', hrs1])
      · have hm_le : m ≤ (s - 1) * (s + 1) := by
          rw [← hqr, hrs1]
          exact Nat.mul_le_mul_right _ (by omega)
        have hss_lt : (s - 1) * (s + 1) < s ^ 2 := by
          rw [mul_comm]
          exact succ_mul_pred_lt_sq hs1
        omega
    · have hm_le : m ≤ s * s := by
        rw [← hqr]
        exact Nat.mul_le_mul hqs (by omega)
      nlinarith

private lemma prod_Ioc_add_eq_ascFactorial (a k : ℕ) :
    ∏ m ∈ Finset.Ioc a (a + k), m = (a + 1).ascFactorial k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega,
      Finset.prod_Ioc_succ_top (by omega : a ≤ a + k), ih, Nat.ascFactorial_succ, mul_comm]
    ring

open Classical in
/-- **T60.2 (Exact Smooth-Set Factorial + Binomial Valuation Upper Bound Under `¬ AndricaAt n`)**:
If `¬ AndricaAt n`, then every `m ∈ counterexampleInterval n` is composite (`2 ≤ maxSmoothDiv n m`), and
`∏_{m ∈ Smooth} m * ∏_{m ∈ I_n \ Smooth} maxSmoothDiv n m` divides the `(s + 1)`-smooth part of
`H! * andricaBinom n`, yielding a sharp `< 0.45 H` upper bound on `(andricaSmoothSet n).card`! -/
theorem smooth_card_log_add_span_log_two_le_factorial_binom {n : ℕ} (hnot : ¬ AndricaAt n) :
    ((andricaSmoothSet n).card : ℝ) * Real.log (((nthPrime n + 1 : ℕ) : ℝ) / 2) +
        (andricaSpan n : ℝ) * Real.log 2 ≤
      ∑ q ∈ Nat.primesLE (Nat.sqrt (nthPrime n) + 1),
        ((((andricaSpan n).factorial).factorization q +
            (andricaBinom n).factorization q : ℕ) : ℝ) * Real.log (q : ℝ) := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set H := andricaSpan n
  set I := counterexampleInterval n
  set S := andricaSmoothSet n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + H := by
    change counterexampleUpper n = nthPrime n + andricaSpan n
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hI_card : I.card = H := by
    change (counterexampleInterval n).card = andricaSpan n
    rw [card_counterexampleInterval]
    unfold andricaSpan
    omega
  have hprod_I : ∏ m ∈ I, m = H.factorial * andricaBinom n := by
    change ∏ m ∈ counterexampleInterval n, m = H.factorial * andricaBinom n
    rw [counterexampleInterval, show counterexampleUpper n = p + H from hU_eq,
      prod_Ioc_add_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
      andricaBinom, show counterexampleUpper n = p + H from hU_eq]
  have hprod_I_ne : H.factorial * andricaBinom n ≠ 0 := by
    rw [← hprod_I]
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    have hm' := Finset.mem_Ioc.mp hm
    omega
  let g : ℕ → ℕ := fun m ↦ if m ∈ S then m else maxSmoothDiv n m
  have hg_dvd : ∀ m ∈ I, g m ∣ m := by
    intro m hm
    dsimp only [g]
    split_ifs with hms
    · exact dvd_rfl
    · have hmI := Finset.mem_Ioc.mp hm
      exact (maxSmoothDiv_dvd_and_le (n := n) (by omega)).1
  have hg_ge2 : ∀ m ∈ I, 2 ≤ g m := by
    intro m hm
    have hmI := Finset.mem_Ioc.mp hm
    dsimp only [g]
    split_ifs with hms
    · omega
    · have h1 : 1 ≤ maxSmoothDiv n m := (maxSmoothDiv_dvd_and_le (n := n) (by omega)).2.1
      have hne1 : maxSmoothDiv n m ≠ 1 := by
        intro hmax1
        exact hnot ((andricaAt_iff_exists_maxSmoothDiv_eq_one n).mpr ⟨m, hm, hmax1⟩)
      omega
  have hg_smooth : ∀ m ∈ I, ∀ q : ℕ, q.Prime → q ∣ g m → q ≤ s + 1 := by
    intro m hm q hq hqg
    have hmI := Finset.mem_Ioc.mp hm
    dsimp only [g] at hqg ⊢
    split_ifs at hqg with hms
    · exact (Finset.mem_filter.mp hms).2 q hq hqg
    · have hd1 : 1 ≤ maxSmoothDiv n m := (maxSmoothDiv_dvd_and_le (n := n) (by omega)).2.1
      have hd_le : maxSmoothDiv n m ≤ s + 1 := (maxSmoothDiv_dvd_and_le (n := n) (by omega)).2.2.1
      have hq_le_d : q ≤ maxSmoothDiv n m := Nat.le_of_dvd (by omega) hqg
      exact le_trans hq_le_d hd_le
  set P := ∏ m ∈ I, g m
  have hP_ne : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    have := hg_ge2 m hm
    omega
  have hP_dvd : P ∣ H.factorial * andricaBinom n := by
    rw [← hprod_I]
    exact Finset.prod_dvd_prod_of_dvd g id hg_dvd
  have hP_primeFactors : P.primeFactors ⊆ Nat.primesLE (s + 1) := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_P : q ∣ P := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hqP) g).mp hq_dvd_P
    exact Nat.mem_primesLE.mpr ⟨hg_smooth m hm q hqP hqm, hqP⟩
  have hP_eq_prod : (P : ℝ) = ∏ q ∈ P.primeFactors, (q : ℝ) ^ (P.factorization q) := by
    have hnat : P = ∏ q ∈ P.primeFactors, q ^ (P.factorization q) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hP_ne]
      exact Nat.prod_factorization_eq_prod_primeFactors (fun q k ↦ q ^ k)
    conv_lhs => rw [hnat]
    push_cast
    rfl
  have hlogP_eq_sum : Real.log (P : ℝ) =
      ∑ q ∈ P.primeFactors, (P.factorization q : ℝ) * Real.log (q : ℝ) := by
    rw [hP_eq_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Real.log_pow]
    · intro q hq
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hqP.ne_zero)
  have hlogP_le_rhs : Real.log (P : ℝ) ≤
      ∑ q ∈ Nat.primesLE (s + 1),
        (((H.factorial).factorization q + (andricaBinom n).factorization q : ℕ) : ℝ) *
          Real.log (q : ℝ) := by
    rw [hlogP_eq_sum]
    have h1 :
        ∑ q ∈ P.primeFactors, (P.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Nat.primesLE (s + 1), (P.factorization q : ℝ) * Real.log (q : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hP_primeFactors ?_
      intro q hq _
      have hqP : q.Prime := (Nat.mem_primesLE.mp hq).2
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqP.one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1)
    refine le_trans h1 (Finset.sum_le_sum fun q hq ↦ ?_)
    have hqP : q.Prime := (Nat.mem_primesLE.mp hq).2
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqP.one_lt.le
    have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have hfac_le : P.factorization q ≤
        (H.factorial).factorization q + (andricaBinom n).factorization q := by
      have hle := Nat.factorization_le_factorization_of_dvd_right (a := q) hP_dvd hP_ne hprod_I_ne
      have hH_ne : H.factorial ≠ 0 := Nat.factorial_ne_zero H
      have hB_ne : andricaBinom n ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprod_I_ne
        exact hprod_I_ne rfl
      rw [Nat.factorization_mul hH_ne hB_ne, Finsupp.coe_add, Pi.add_apply] at hle
      exact hle
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfac_le) hlogq_nonneg
  have hlogP_eq_I : Real.log (P : ℝ) = ∑ m ∈ I, Real.log (g m : ℝ) := by
    have hPR : (P : ℝ) = ∏ m ∈ I, (g m : ℝ) := by
      change ((∏ m ∈ I, g m : ℕ) : ℝ) = ∏ m ∈ I, (g m : ℝ)
      push_cast
      rfl
    rw [hPR, Real.log_prod]
    intro m hm
    have := hg_ge2 m hm
    exact Nat.cast_ne_zero.mpr (by omega)
  have hS_sub : S ⊆ I := Finset.filter_subset _ _
  have hlogP_split : Real.log (P : ℝ) =
      ∑ m ∈ I \ S, Real.log (g m : ℝ) + ∑ m ∈ S, Real.log (g m : ℝ) := by
    rw [hlogP_eq_I, ← Finset.sum_sdiff hS_sub]
  have hnonS_lb : ((I \ S).card : ℝ) * Real.log 2 ≤ ∑ m ∈ I \ S, Real.log (g m : ℝ) := by
    calc
      ((I \ S).card : ℝ) * Real.log 2 = ∑ _m ∈ I \ S, Real.log 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ I \ S, Real.log (g m : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmI : m ∈ I := (Finset.mem_sdiff.mp hm).1
        have hg2 : (2 : ℝ) ≤ (g m : ℝ) := by exact_mod_cast hg_ge2 m hmI
        exact Real.log_le_log (by norm_num) hg2
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p + 1)
  have hlog_p1 : Real.log ((p + 1 : ℕ) : ℝ) = Real.log (((p + 1 : ℕ) : ℝ) / 2) + Real.log 2 := by
    have hne : (((p + 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
    rw [← Real.log_mul hne (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  have hS_lb : (S.card : ℝ) * (Real.log (((p + 1 : ℕ) : ℝ) / 2) + Real.log 2) ≤
      ∑ m ∈ S, Real.log (g m : ℝ) := by
    calc
      (S.card : ℝ) * (Real.log (((p + 1 : ℕ) : ℝ) / 2) + Real.log 2) =
          ∑ _m ∈ S, Real.log ((p + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hlog_p1]
      _ ≤ ∑ m ∈ S, Real.log (g m : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmI := Finset.mem_Ioc.mp (hS_sub hm)
        have hgm : g m = m := by simp [g, hm]
        have hle : ((p + 1 : ℕ) : ℝ) ≤ (g m : ℝ) := by
          rw [hgm]
          exact_mod_cast (by omega : p + 1 ≤ m)
        exact Real.log_le_log hp1_pos hle
  have hcard_add : ((I \ S).card : ℝ) + (S.card : ℝ) = (H : ℝ) := by
    exact_mod_cast (by rw [Finset.card_sdiff_add_card_eq_card hS_sub, hI_card] :
      (I \ S).card + S.card = H)
  have hlogP_lb :
      (S.card : ℝ) * Real.log (((p + 1 : ℕ) : ℝ) / 2) + (H : ℝ) * Real.log 2 ≤
        Real.log (P : ℝ) := by
    rw [hlogP_split, ← hcard_add, add_mul]
    linarith [hnonS_lb, hS_lb]
  exact le_trans hlogP_lb hlogP_le_rhs

end Andrica
