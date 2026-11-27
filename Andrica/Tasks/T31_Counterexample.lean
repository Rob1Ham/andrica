import Andrica.Conditional
import Andrica.ZeroCancellation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Task T31 — Counterexample Smoothness, Divisor Injection & Legendre Hierarchy

Isolated Neon proof task for `Andrica/Counterexample.lean` (Stage I, Wave 8).
Keep all public `def` and `theorem` names and signatures below byte-for-byte unchanged.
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

/-- **T31f (Counterexample `minFac ≤ √p_n` Theorem)**: If `¬ AndricaAt n`, every
`m ∈ counterexampleInterval n` has `m.minFac ≤ Nat.sqrt (nthPrime n) + 1`, and every
`m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2` satisfies `(m.minFac : ℝ) ≤ Real.sqrt (nthPrime n : ℝ)`. -/
theorem minFac_le_sqrt_of_not_andricaAt {n m : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n)
    (hne : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    (m.minFac : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) := by
  have hm_not_prime : ¬ Nat.Prime m := not_prime_of_mem_counterexampleInterval hnot hm
  have hge : 1000000 ≤ nthPrime n := nthPrime_ge_1000000_of_not_andricaAt hnot
  set s := Nat.sqrt (nthPrime n)
  have hs_ge : 1000 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hps : nthPrime n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' (nthPrime n)
  have hps_le : nthPrime n ≤ s ^ 2 + 2 * s := by nlinarith
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper] at hm
  have hm_pos : 0 < m := by omega
  have hm_ne_one : m ≠ 1 := by omega
  have hm_lt_prod : m < (s + 1) * (s + 3) := by
    have hm_real : (m : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp hm.2
    have hsqrt_lt : Real.sqrt (nthPrime n : ℝ) < (s : ℝ) + 1 := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      exact_mod_cast hps
    have hsq_eq : (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 =
        (nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hp_real : (nthPrime n : ℝ) ≤ (s : ℝ) ^ 2 + 2 * (s : ℝ) := by exact_mod_cast hps_le
    have hlt_real : (m : ℝ) < (((s + 1) * (s + 3) : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hlt_real
  have hprod_lt_sq : (s + 1) * (s + 3) < (s + 2) ^ 2 := by nlinarith
  have hmf_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm_pos hm_not_prime
  have hmf_lt : m.minFac < s + 2 := by nlinarith
  have hmf_le_s : m.minFac ≤ s := by
    by_contra hgt
    have hmf_eq : m.minFac = s + 1 := by omega
    have hmf_prime : Nat.Prime m.minFac := Nat.minFac_prime hm_ne_one
    have hs1_prime : Nat.Prime (s + 1) := hmf_eq ▸ hmf_prime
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
  have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast Nat.sqrt_le' (nthPrime n)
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
  have hsqrt_succ : Real.sqrt (nthPrime (n + 1) : ℝ) < (m : ℝ) + 2 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    exact_mod_cast hsucc_lt
  have hsqrt_le : (m : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast hmsq_le
  unfold andricaDiff
  linarith

end Andrica
