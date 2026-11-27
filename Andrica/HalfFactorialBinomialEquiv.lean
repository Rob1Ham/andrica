import Andrica.Counterexample
import Andrica.HyperbolicBinomialEquiv

/-!
# Task `T78` — All-`n` Half-Factorial & Wilson-Factorial Binomial Divisibility Equivalences (`Gateway 3N`)

Isolated Neon proof task (`Andrica/Tasks/T78_HalfFactorialBinomialEquiv.lean`).
Read `Andrica/Counterexample.lean` (`andricaAt_iff_exists_prime_dvd_andricaBinom`,
`factorization_andricaBinom_bounds`, `nthPrime_ge_1000000_of_not_andricaAt`) and
`Andrica/HyperbolicBinomialEquiv.lean` first!

Establishes two crisp all-`n` (`n = 0, 1, 2, ...`, zero cutoff!) factorial divisibility equivalences
(**Endgame Gateway 3N**):
1. `andricaAt_iff_not_andricaBinom_dvd_half_factorial`:
   `∀ n : ℕ, AndricaAt n ↔ ¬ (andricaBinom n ∣ (counterexampleUpper n / 2).factorial)`!
2. `andricaAt_iff_not_andricaBinom_dvd_pred_factorial`:
   `∀ n : ℕ, AndricaAt n ↔ ¬ (andricaBinom n ∣ (nthPrime n - 1).factorial)`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma counterexampleUpper_eq_natSqrt (n : ℕ) :
    counterexampleUpper n = nthPrime n + 1 + Nat.sqrt (4 * nthPrime n) := by
  rw [counterexampleUpper_eq, floor_two_mul_sqrt_eq_natSqrt_four_mul]

private lemma half_counterexampleUpper_le_pred {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    counterexampleUpper n / 2 ≤ nthPrime n - 1 := by
  rw [counterexampleUpper_eq_natSqrt]
  have hsq : 4 * nthPrime n < (nthPrime n - 1) ^ 2 := by
    zify [show 1 ≤ nthPrime n by omega]
    nlinarith
  have hsqrt : Nat.sqrt (4 * nthPrime n) < nthPrime n - 1 := Nat.sqrt_lt'.mpr hsq
  omega

private lemma div_le_factorization_factorial {q M : ℕ} (hq : q.Prime) :
    M / q ≤ (M.factorial).factorization q := by
  rw [Nat.factorization_factorial hq (lt_of_lt_of_le (Nat.lt_add_one (Nat.log q M)) (le_max_right 2 _))]
  have hmem : 1 ∈ Finset.Ico 1 (max 2 (Nat.log q M + 1)) :=
    Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le (by omega) (le_max_left 2 _)⟩
  simpa using Finset.single_le_sum (f := fun i ↦ M / q ^ i) (fun _ _ ↦ Nat.zero_le _) hmem

private lemma sq_two_mul_lt_two_pow : ∀ k : ℕ, 10 ≤ k → (2 * k) ^ 2 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : (2 * (k + 1)) ^ 2 ≤ 2 * (2 * k) ^ 2 := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma dvd_andricaBinom_imp_mem_counterexampleInterval {n q : ℕ}
    (hq : Nat.Prime q) (hdvd : q ∣ andricaBinom n) :
    ∃ m ∈ counterexampleInterval n, q ∣ m := by
  have hU : counterexampleUpper n = nthPrime n + andricaSpan n := by
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hfac : (nthPrime n + 1).ascFactorial (andricaSpan n) =
      (andricaSpan n).factorial * andricaBinom n := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, ← hU]
    rfl
  have hdvd_asc : q ∣ (nthPrime n + 1).ascFactorial (andricaSpan n) :=
    hfac ▸ dvd_mul_of_dvd_right hdvd _
  obtain ⟨i, hi, hqi⟩ := (Nat.Prime.dvd_ascFactorial_iff hq).mp hdvd_asc
  refine ⟨nthPrime n + 1 + i, ?_, hqi⟩
  rw [counterexampleInterval, Finset.mem_Ioc, hU]
  omega

private lemma natSqrt_eq {a b : ℕ} (h1 : b ^ 2 ≤ a) (h2 : a < (b + 1) ^ 2) :
    Nat.sqrt a = b := by
  have hle : b ≤ Nat.sqrt a := Nat.le_sqrt'.mpr h1
  have hlt : Nat.sqrt a < b + 1 := Nat.sqrt_lt'.mpr h2
  omega

private lemma andricaBinom_dvd_half_factorial_of_not_andricaAt {n : ℕ} (hnot : ¬ AndricaAt n) :
    andricaBinom n ∣ (counterexampleUpper n / 2).factorial := by
  set U := counterexampleUpper n
  set p := nthPrime n
  have hp_ge : 1000000 ≤ p := nthPrime_ge_1000000_of_not_andricaAt hnot
  have hU_eq : U = p + andricaSpan n := by
    change counterexampleUpper n = nthPrime n + andricaSpan n
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_le_U : andricaSpan n ≤ U := by omega
  have hBinom_ne : andricaBinom n ≠ 0 := (Nat.choose_pos hH_le_U).ne'
  have hp_le_U : p ≤ U := by omega
  have hU_ge : 1000000 ≤ U := le_trans hp_ge hp_le_U
  set S := Nat.sqrt U
  have hS_ge : 1000 ≤ S := Nat.le_sqrt'.mpr (by omega)
  have hS_sq : S ^ 2 ≤ U := Nat.sqrt_le' U
  have hU_lt : U < (S + 1) ^ 2 := Nat.lt_succ_sqrt' U
  refine (Nat.factorization_le_iff_dvd hBinom_ne (Nat.factorial_ne_zero _)).mp fun q ↦ ?_
  set v := (andricaBinom n).factorization q
  by_cases hv0 : v = 0
  · simp [hv0]
  have hq : q.Prime := by
    by_contra hnq
    exact hv0 (Nat.factorization_eq_zero_of_not_prime _ hnq)
  have hq_dvd : q ∣ andricaBinom n := by
    by_contra hndvd
    exact hv0 (Nat.factorization_eq_zero_of_not_dvd hndvd)
  by_cases hqS : q ≤ S
  · refine le_trans ?_ (div_le_factorization_factorial hq)
    by_contra hlt
    push Not at hlt
    have hlt_mul : U / 2 < q * v := by
      have h1 : U / 2 < q * (U / 2 / q + 1) := Nat.lt_mul_div_succ _ hq.pos
      have h2 : q * (U / 2 / q + 1) ≤ q * v := Nat.mul_le_mul_left q hlt
      omega
    have hU_lt_2qv : U < 2 * (q * v) := by omega
    have hS_lt_2v : S < 2 * v := by nlinarith
    have hv10 : 10 ≤ v := by omega
    have h2v_sq : (2 * v) ^ 2 < 2 ^ v := sq_two_mul_lt_two_pow v hv10
    have hS1_le : (S + 1) ^ 2 ≤ (2 * v) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2_le_q : 2 ^ v ≤ q ^ v := Nat.pow_le_pow_left hq.two_le v
    have hqv_le : q ^ v ≤ U := (factorization_andricaBinom_bounds n q).1
    omega
  · have hS_lt_q : Nat.sqrt (counterexampleUpper n) < q := Nat.lt_of_not_le hqS
    have hv1 : v ≤ 1 := (factorization_andricaBinom_bounds n q).2.1 hS_lt_q
    obtain ⟨m, hm, hqm⟩ := dvd_andricaBinom_imp_mem_counterexampleInterval hq hq_dvd
    have hm_np : ¬ Nat.Prime m := not_prime_of_mem_counterexampleInterval hnot hm
    have hm_mem := Finset.mem_Ioc.mp hm
    obtain ⟨k, hk⟩ := hqm
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hk
      exact hm_np (hk ▸ hq)
    have hk2 : 2 ≤ k := by omega
    have h2q_le : 2 * q ≤ m := by
      rw [hk]
      nlinarith
    have hq_le_half : q ≤ U / 2 := by omega
    have hq_dvd_fac : q ∣ (U / 2).factorial := hq.dvd_factorial.mpr hq_le_half
    have hpos : 0 < ((U / 2).factorial).factorization q :=
      hq.factorization_pos_of_dvd (Nat.factorial_ne_zero _) hq_dvd_fac
    omega

private lemma seven_le_nthPrime_add_three (n : ℕ) : 7 ≤ nthPrime (n + 3) := by
  have h5_lt : 5 < nthPrime (n + 3) := by
    rw [← Nat.nth_prime_two_eq_five]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hne6 : nthPrime (n + 3) ≠ 6 := by
    intro h6
    have : Nat.Prime 6 := h6 ▸ nthPrime_prime (n + 3)
    norm_num at this
  omega

private lemma not_andricaBinom_dvd_pred_factorial_of_andricaAt {n : ℕ}
    (hp7 : 7 ≤ nthPrime n) (hA : AndricaAt n) :
    ¬ (andricaBinom n ∣ (nthPrime n - 1).factorial) := by
  obtain ⟨q, hq, hgt, hdvd⟩ := (andricaAt_iff_exists_prime_dvd_andricaBinom (by omega)).mp hA
  intro hfac
  have hq_le : q ≤ nthPrime n - 1 := hq.dvd_factorial.mp (dvd_trans hdvd hfac)
  omega

private lemma small_cases_summary (n : ℕ) (hn : n < 3) :
    AndricaAt n ∧
      ¬ (andricaBinom n ∣ (counterexampleUpper n / 2).factorial) ∧
      ¬ (andricaBinom n ∣ (nthPrime n - 1).factorial) := by
  rcases n with _ | _ | _ | n
  · have hp0 : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two
    have hA0 : AndricaAt 0 := andricaAt_of_nthPrime_lt_1000000 (by omega)
    have hsq8 : Nat.sqrt (4 * 2) = 2 := natSqrt_eq (by norm_num) (by norm_num)
    have hU0 : counterexampleUpper 0 = 5 := by
      rw [counterexampleUpper_eq_natSqrt, hp0, hsq8]
    have hB0 : andricaBinom 0 = 10 := by
      unfold andricaBinom
      rw [hU0, andricaSpan_eq_one_add_natSqrt, hp0, hsq8]
      decide
    rw [hU0, hB0, hp0]
    exact ⟨hA0, by decide, by decide⟩
  · have hp1 : nthPrime 1 = 3 := Nat.nth_prime_one_eq_three
    have hA1 : AndricaAt 1 := andricaAt_of_nthPrime_lt_1000000 (by omega)
    have hsq12 : Nat.sqrt (4 * 3) = 3 := natSqrt_eq (by norm_num) (by norm_num)
    have hU1 : counterexampleUpper 1 = 7 := by
      rw [counterexampleUpper_eq_natSqrt, hp1, hsq12]
    have hB1 : andricaBinom 1 = 35 := by
      unfold andricaBinom
      rw [hU1, andricaSpan_eq_one_add_natSqrt, hp1, hsq12]
      decide
    rw [hU1, hB1, hp1]
    exact ⟨hA1, by decide, by decide⟩
  · have hp2 : nthPrime 2 = 5 := Nat.nth_prime_two_eq_five
    have hA2 : AndricaAt 2 := andricaAt_of_nthPrime_lt_1000000 (by omega)
    have hsq20 : Nat.sqrt (4 * 5) = 4 := natSqrt_eq (by norm_num) (by norm_num)
    have hU2 : counterexampleUpper 2 = 10 := by
      rw [counterexampleUpper_eq_natSqrt, hp2, hsq20]
    have hB2 : andricaBinom 2 = 252 := by
      unfold andricaBinom
      rw [hU2, andricaSpan_eq_one_add_natSqrt, hp2, hsq20]
      decide
    rw [hU2, hB2, hp2]
    exact ⟨hA2, by decide, by decide⟩
  · omega

/-- **T78.1 (Endgame Gateway 3N — All-`n` Half-Scale Factorial Divisibility Equivalence)**:
For every `n : ℕ`, `AndricaAt n` holds if and only if `andricaBinom n` does NOT divide
`(counterexampleUpper n / 2).factorial`! -/
theorem andricaAt_iff_not_andricaBinom_dvd_half_factorial (n : ℕ) :
    AndricaAt n ↔ ¬ (andricaBinom n ∣ (counterexampleUpper n / 2).factorial) := by
  by_cases hn : n < 3
  · obtain ⟨hA, hndvd, _⟩ := small_cases_summary n hn
    exact ⟨fun _ ↦ hndvd, fun _ ↦ hA⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    subst hm
    have hp7 : 7 ≤ nthPrime (m + 3) := seven_le_nthPrime_add_three m
    have hfac_dvd : (counterexampleUpper (m + 3) / 2).factorial ∣ (nthPrime (m + 3) - 1).factorial :=
      Nat.factorial_dvd_factorial (half_counterexampleUpper_le_pred hp7)
    constructor
    · intro hA hhalf
      exact not_andricaBinom_dvd_pred_factorial_of_andricaAt hp7 hA (dvd_trans hhalf hfac_dvd)
    · intro hndvd
      by_contra hnot
      exact hndvd (andricaBinom_dvd_half_factorial_of_not_andricaAt hnot)

/-- **T78.2 (All-`n` Wilson-Factorial Divisibility Equivalence)**:
For every `n : ℕ`, `AndricaAt n` holds if and only if `andricaBinom n` does NOT divide
`(nthPrime n - 1).factorial`! -/
theorem andricaAt_iff_not_andricaBinom_dvd_pred_factorial (n : ℕ) :
    AndricaAt n ↔ ¬ (andricaBinom n ∣ (nthPrime n - 1).factorial) := by
  by_cases hn : n < 3
  · obtain ⟨hA, _, hndvd⟩ := small_cases_summary n hn
    exact ⟨fun _ ↦ hndvd, fun _ ↦ hA⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    subst hm
    have hp7 : 7 ≤ nthPrime (m + 3) := seven_le_nthPrime_add_three m
    have hfac_dvd : (counterexampleUpper (m + 3) / 2).factorial ∣ (nthPrime (m + 3) - 1).factorial :=
      Nat.factorial_dvd_factorial (half_counterexampleUpper_le_pred hp7)
    constructor
    · exact not_andricaBinom_dvd_pred_factorial_of_andricaAt hp7
    · intro hndvd
      by_contra hnot
      exact hndvd (dvd_trans (andricaBinom_dvd_half_factorial_of_not_andricaAt hnot) hfac_dvd)

end Andrica
