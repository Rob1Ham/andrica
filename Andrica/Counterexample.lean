import Andrica.Conditional
import Andrica.ZeroCancellation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Track A / E — Counterexample Anatomy, Smoothness, Divisor Injection & Legendre Hierarchy (`T31`)

Establishes the discrete multiplicative anatomy of the critical Andrica interval
`counterexampleInterval n = Finset.Ioc p_n ⌊(√p_n + 1)^2⌋₊` (**Endgame Gateway 3**):
1. `counterexampleUpper_eq` & `card_counterexampleInterval`: Exact length `⌊2 * √p_n⌋₊ + 1`.
2. `nthPrime_ge_1000000_of_not_andricaAt`, `not_prime_of_mem_counterexampleInterval`, and
   `prime_dvd_lt_nthPrime_of_not_andricaAt`: Any violation `¬ AndricaAt n` forces `p_n ≥ 10^6` and
   makes all `⌊2 * √p_n⌋₊ + 1` consecutive integers in `(p_n, ⌊(√p_n + 1)^2⌋₊]` composite and
   strictly `p_n`-smooth (`q < p_n` for every prime `q ∣ m`).
3. `minFac_le_sqrt_succ_of_not_andricaAt` & `minFac_le_sqrt_of_not_andricaAt`: Every
   `m ∈ counterexampleInterval n` has `m.minFac ≤ Nat.sqrt p_n + 1`, and every
   `m ≠ (Nat.sqrt p_n + 1)^2` satisfies `(m.minFac : ℝ) ≤ √p_n`.
4. `eq_of_dvd_mem_counterexampleInterval`: Every integer `q > 2 * √p_n` divides at most one element
   of `counterexampleInterval n` (injectivity of large prime divisors).
5. `legendre_of_oppermann` & `andricaDiff_lt_two_of_legendre`: Completes the
   `OppermannConjecture → LegendreConjecture → ∀ n, andricaDiff n < 2` hierarchy.
-/

namespace Andrica

/-- Right endpoint `⌊(√p_n + 1)^2⌋₊` of the critical Andrica interval `(p_n, (√p_n + 1)^2)`. -/
noncomputable def counterexampleUpper (n : ℕ) : ℕ :=
  ⌊(Real.sqrt (nthPrime n : ℝ) + 1) ^ 2⌋₊

/-- The discrete critical interval `Finset.Ioc p_n ⌊(√p_n + 1)^2⌋₊`. -/
noncomputable def counterexampleInterval (n : ℕ) : Finset ℕ :=
  Finset.Ioc (nthPrime n) (counterexampleUpper n)

/-- **Legendre's Conjecture** (1798): For every integer `m ≥ 1`, there is a prime strictly between
`m^2` and `(m + 1)^2`. -/
def LegendreConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ p : ℕ, Nat.Prime p ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- **T31a**: Exact integer decomposition `⌊(√p_n + 1)^2⌋₊ = p_n + 1 + ⌊2 * √p_n⌋₊`. -/
theorem counterexampleUpper_eq (n : ℕ) :
    counterexampleUpper n = nthPrime n + 1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ := by
  unfold counterexampleUpper
  have hsq :
      (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 =
        2 * Real.sqrt (nthPrime n : ℝ) + ((nthPrime n + 1 : ℕ) : ℝ) := by
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  rw [hsq, Nat.floor_add_natCast (by positivity)]
  omega

/-- **T31b**: Exact cardinality `#(p_n, ⌊(√p_n + 1)^2⌋₊] = ⌊2 * √p_n⌋₊ + 1`. -/
theorem card_counterexampleInterval (n : ℕ) :
    (counterexampleInterval n).card = ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ + 1 := by
  unfold counterexampleInterval
  rw [Nat.card_Ioc, counterexampleUpper_eq]
  omega

/-- **T31c**: Any hypothetical Andrica violation `¬ AndricaAt n` forces `1,000,000 ≤ nthPrime n`. -/
theorem nthPrime_ge_1000000_of_not_andricaAt {n : ℕ} (hnot : ¬ AndricaAt n) :
    1000000 ≤ nthPrime n := by
  by_contra hlt
  exact hnot (andricaAt_of_nthPrime_lt_1000000 (Nat.lt_of_not_le hlt))

/-- **T31d**: If `¬ AndricaAt n`, every integer `m ∈ counterexampleInterval n` is composite. -/
theorem not_prime_of_mem_counterexampleInterval {n m : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n) :
    ¬ Nat.Prime m := by
  intro hm_prime
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper] at hm
  have hle : (m : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
    (Nat.le_floor_iff (by positivity)).mp hm.2
  have hne : (m : ℝ) ≠ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
    natCast_ne_sqrt_prime_add_one_sq (nthPrime_prime n) m
  exact hnot ((andricaAt_iff_exists_prime_lt_sq n).mpr ⟨m, hm_prime, hm.1, hle.lt_of_ne hne⟩)

/-- **T31e (Counterexample `p_n`-Smoothness)**: If `¬ AndricaAt n`, every prime factor `q` of every
`m ∈ counterexampleInterval n` satisfies `q < nthPrime n` (strictly `p_n`-smooth). -/
theorem prime_dvd_lt_nthPrime_of_not_andricaAt {n m q : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n)
    (hq : Nat.Prime q) (hdvd : q ∣ m) :
    q < nthPrime n := by
  have hm_not_prime : ¬ Nat.Prime m := not_prime_of_mem_counterexampleInterval hnot hm
  have hge : 1000000 ≤ nthPrime n := nthPrime_ge_1000000_of_not_andricaAt hnot
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq] at hm
  have hm_pos : 0 < m := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hk_ne_zero : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hk_ne_one : k ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hk
    exact hm_not_prime (hk ▸ hq)
  have hk_ge_two : 2 ≤ k := by omega
  have h2q_le_m : 2 * q ≤ m := by
    rw [hk]
    nlinarith
  have hp_real : (1000000 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast hge
  have hsqrt_lt : 2 * Real.sqrt (nthPrime n : ℝ) < (nthPrime n : ℝ) - 1 := by
    have h1 : Real.sqrt (nthPrime n : ℝ) < ((nthPrime n : ℝ) - 1) / 2 :=
      Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)
    linarith
  have hfloor_lt : 1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ < nthPrime n := by
    have hfl : (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (nthPrime n : ℝ) :=
      Nat.floor_le (by positivity)
    have hcast : ((1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℕ) : ℝ) < (nthPrime n : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hcast
  omega

/-- Every `m ∈ counterexampleInterval n` under `¬ AndricaAt n` satisfies
`m.minFac ≤ Nat.sqrt (nthPrime n) + 1`. -/
theorem minFac_le_sqrt_succ_of_not_andricaAt {n m : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n) :
    m.minFac ≤ Nat.sqrt (nthPrime n) + 1 := by
  have hm_not_prime : ¬ Nat.Prime m := not_prime_of_mem_counterexampleInterval hnot hm
  set s := Nat.sqrt (nthPrime n)
  have hps : nthPrime n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' (nthPrime n)
  have hps_le : nthPrime n ≤ s ^ 2 + 2 * s := by nlinarith
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper] at hm
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm.1
  have hm_lt_sq : m < (s + 2) ^ 2 := by
    have hm_real : (m : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp hm.2
    have hsqrt_lt : Real.sqrt (nthPrime n : ℝ) < (s : ℝ) + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hps)
    have hsq_eq : (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 =
        (nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hp_real : (nthPrime n : ℝ) ≤ (s : ℝ) ^ 2 + 2 * (s : ℝ) := by exact_mod_cast hps_le
    have hlt_real : (m : ℝ) < (((s + 2) ^ 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact Nat.cast_lt.mp hlt_real
  have hmf_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm_pos hm_not_prime
  nlinarith

/-- **T31f (Counterexample `minFac ≤ √p_n` Theorem)**: If `¬ AndricaAt n`, every
`m ∈ counterexampleInterval n` with `m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2` satisfies
`(m.minFac : ℝ) ≤ Real.sqrt (nthPrime n : ℝ)`. -/
theorem minFac_le_sqrt_of_not_andricaAt {n m : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n)
    (hne : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    (m.minFac : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) := by
  have hmf_le_succ : m.minFac ≤ Nat.sqrt (nthPrime n) + 1 :=
    minFac_le_sqrt_succ_of_not_andricaAt hnot hm
  have hge : 1000000 ≤ nthPrime n := nthPrime_ge_1000000_of_not_andricaAt hnot
  set s := Nat.sqrt (nthPrime n)
  have hs_ge : 1000 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hps : nthPrime n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' (nthPrime n)
  have hps_le : nthPrime n ≤ s ^ 2 + 2 * s := by nlinarith
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper] at hm
  have hm_ne_one : m ≠ 1 := by omega
  have hm_lt_prod : m < (s + 1) * (s + 3) := by
    have hm_real : (m : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp hm.2
    have hsqrt_lt : Real.sqrt (nthPrime n : ℝ) < (s : ℝ) + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hps)
    have hsq_eq : (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 =
        (nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hp_real : (nthPrime n : ℝ) ≤ (s : ℝ) ^ 2 + 2 * (s : ℝ) := by exact_mod_cast hps_le
    have hlt_real : (m : ℝ) < (((s + 1) * (s + 3) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hlt_real
  have hmf_le_s : m.minFac ≤ s := by
    by_contra hgt
    have hmf_eq : m.minFac = s + 1 := by omega
    have hs1_prime : Nat.Prime (s + 1) := hmf_eq ▸ Nat.minFac_prime hm_ne_one
    have h2_not_dvd : ¬ 2 ∣ s + 1 := by
      intro hd2
      have := (Nat.dvd_prime hs1_prime).mp hd2
      omega
    have h2_dvd : 2 ∣ s + 2 := by omega
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    rw [hmf_eq] at hk
    have hk_ne_zero : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk_ne_one : k ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hk
      have hs_sq : s ^ 2 ≤ nthPrime n := Nat.sqrt_le' (nthPrime n)
      nlinarith
    have hk_ge_two : 2 ≤ k := by omega
    have hkdvd : k ∣ m := ⟨s + 1, by rw [hk]; ring⟩
    have hmf_le_k : s + 1 ≤ k := by
      rw [← hmf_eq]
      exact Nat.minFac_le_of_dvd hk_ge_two hkdvd
    have hk_lt : k < s + 3 := by nlinarith
    have hk_eq : k = s + 2 := by
      rcases (by omega : k = s + 1 ∨ k = s + 2) with rfl | rfl
      · exfalso
        apply hne
        rw [hk]
        ring
      · rfl
    have h2_dvd_m : 2 ∣ m := dvd_trans h2_dvd (hk_eq ▸ hkdvd)
    have hmf_le_two : m.minFac ≤ 2 := Nat.minFac_le_of_dvd (le_refl 2) h2_dvd_m
    omega
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' (nthPrime n))
  exact le_trans (Nat.cast_le.mpr hmf_le_s) hs_le_sqrt

/-- **T31g (Unique Large-Divisor Injection)**: Any integer `q` with `2 * √p_n < q` (in particular
any prime `q > 2 * √p_n + 1`) divides at most one element of `counterexampleInterval n`. -/
theorem eq_of_dvd_mem_counterexampleInterval {n m₁ m₂ q : ℕ}
    (hm₁ : m₁ ∈ counterexampleInterval n) (hm₂ : m₂ ∈ counterexampleInterval n)
    (hq : 2 * Real.sqrt (nthPrime n : ℝ) < (q : ℝ))
    (hd₁ : q ∣ m₁) (hd₂ : q ∣ m₂) :
    m₁ = m₂ := by
  have aux : ∀ a b : ℕ, a ∈ counterexampleInterval n → b ∈ counterexampleInterval n →
      a ≤ b → q ∣ a → q ∣ b → a = b := by
    intro a b ha hb hle hda hdb
    rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq] at ha hb
    have hdvd_sub : q ∣ b - a := Nat.dvd_sub hdb hda
    have hsub_le : b - a ≤ ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ := by omega
    have hfloor_lt : ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ < q := by
      have hfl : (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (nthPrime n : ℝ) :=
        Nat.floor_le (by positivity)
      exact Nat.cast_lt.mp (lt_of_le_of_lt hfl hq)
    have hsub_lt : b - a < q := lt_of_le_of_lt hsub_le hfloor_lt
    by_contra hne
    have hsub_pos : 0 < b - a := by omega
    have hq_le : q ≤ b - a := Nat.le_of_dvd hsub_pos hdvd_sub
    omega
  rcases le_total m₁ m₂ with hle | hle
  · exact aux m₁ m₂ hm₁ hm₂ hle hd₁ hd₂
  · exact (aux m₂ m₁ hm₂ hm₁ hle hd₂ hd₁).symm

/-- **T31h**: Oppermann's conjecture implies Legendre's conjecture. -/
theorem legendre_of_oppermann (hOpp : OppermannConjecture) : LegendreConjecture := by
  intro m hm
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩
  · obtain ⟨p, hp, hp1, hp2⟩ := (hOpp m hm2).1
    exact ⟨p, hp, hp1, lt_trans hp2 (by nlinarith)⟩

/-- **T31i (Legendre → Weak Andrica `< 2`)**: Legendre's conjecture implies `andricaDiff n < 2`
for every `n : ℕ`. -/
theorem andricaDiff_lt_two_of_legendre (hLeg : LegendreConjecture) (n : ℕ) :
    andricaDiff n < 2 := by
  set m := Nat.sqrt (nthPrime n)
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm_pos : 1 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have hmsq_le : m ^ 2 ≤ nthPrime n := Nat.sqrt_le' (nthPrime n)
  have hmsucc : nthPrime n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' (nthPrime n)
  obtain ⟨q, hq, hq1, hq2⟩ := hLeg (m + 1) (by omega)
  have hlt_q : nthPrime n < q := lt_trans hmsucc hq1
  have hsucc_le_q : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).mpr hlt_q
  have hsucc_lt : nthPrime (n + 1) < (m + 2) ^ 2 := lt_of_le_of_lt hsucc_le_q hq2
  have hsqrt_succ : Real.sqrt (nthPrime (n + 1) : ℝ) < (m : ℝ) + 2 :=
    (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hsucc_lt)
  have hsqrt_le : (m : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hmsq_le)
  unfold andricaDiff
  linarith

/-! ### Stage II Prong 3 (`T38`) — Sylvester–Schur Binomial Smoothness `↔` & Kummer Valuation Deficit -/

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
and the multiplicity-1 prime divisors in `(andricaSpan n, nthPrime n)`. -/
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
