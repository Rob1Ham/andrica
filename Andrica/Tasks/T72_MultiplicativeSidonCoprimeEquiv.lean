import Andrica.QuarterRoughnessTrichotomy
import Andrica.UpperOctaveMultiplicity

/-!
# Task `T72` — Multiplicative Sidon (`B₂^×`) Rigidity, Pronic Dichotomy & Coprime-Graph Equivalence

Isolated Neon proof task (`Andrica/Tasks/T72_MultiplicativeSidonCoprimeEquiv.lean`).
Read `Andrica/ExactBuchstabEquiv.lean`, `Andrica/HyperbolicBinomialEquiv.lean`
(`andricaSpan_eq_one_add_natSqrt`, `counterexampleUpper_eq`), and `Andrica/QuarterRoughnessTrichotomy.lean` first!

Establishes **five** scale-critical (`H = 1 + ⌊2√p_n⌋`) multi-element theorems (`0` violations across all primes):
1. `mul_eq_mul_iff_of_mem_counterexampleInterval`: `counterexampleInterval n` is strictly
   **multiplicative Sidon (`B₂^×`)** for every `n : ℕ` (`m₁ * m₂ = m₃ * m₄ ↔ {m₁, m₂} = {m₃, m₄}`).
2. `not_isSquare_mul_of_mem_counterexampleInterval`: For all `n : ℕ` and distinct `m₁ ≠ m₂` in
   `counterexampleInterval n`, `m₁ * m₂` is **never** a square (every `m ∈ I_n` has a unique squarefree core!).
3. `pronic_mem_counterexampleInterval_iff`: For every `n ≥ 1`, **exclusively one** of the adjacent pronic
   numbers `s * (s + 1)` and `(s + 1) * (s + 2)` belongs to `counterexampleInterval n`.
4. `prime_iff_forall_coprime_of_mem_counterexampleInterval`: For every `n ≥ 1` and `m ∈ counterexampleInterval n`,
   `m` is **prime if and only if** `m` is coprime to every other `m' ∈ counterexampleInterval n`!
5. `andricaAt_iff_exists_coprime_all` (**Endgame Gateway 3L — Pillai–Brauer Coprime-Apex Equivalence**):
   For every `n ≥ 1`, `AndricaAt n` holds **if and only if** `counterexampleInterval n` contains an element
   coprime to all other elements of `counterexampleInterval n`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma mul_eq_mul_aux_pos {p H x₁ x₂ x₃ x₄ : ℤ}
    (hp : 0 ≤ p) (hH : (H - 1) ^ 2 ≤ 4 * p)
    (hx₁ : 1 ≤ x₁) (hx₁H : x₁ ≤ H) (hx₂ : 1 ≤ x₂) (hx₂H : x₂ ≤ H)
    (hx₃ : 1 ≤ x₃) (hx₄ : 1 ≤ x₄)
    (hk : 1 ≤ x₁ + x₂ - x₃ - x₄)
    (hmul : (p + x₁) * (p + x₂) = (p + x₃) * (p + x₄)) :
    False := by
  set k : ℤ := x₁ + x₂ - x₃ - x₄
  have hkp : k * p = x₃ * x₄ - x₁ * x₂ := by nlinarith
  have hsum34 : 4 * (x₃ * x₄) ≤ (x₃ + x₄) ^ 2 := by nlinarith [sq_nonneg (x₃ - x₄)]
  have hx34 : x₃ + x₄ = x₁ + x₂ - k := by omega
  have hdiff_sq : (x₁ - x₂) ^ 2 ≤ (H - 1) ^ 2 := by nlinarith
  have hk_sum : k + 2 ≤ x₁ + x₂ := by omega
  have h12k : 2 * k * (k + 2) ≤ 2 * k * (x₁ + x₂) := by nlinarith
  have hkp_ge : 4 * p ≤ 4 * k * p := by nlinarith
  have hk5 : 5 ≤ k ^ 2 + 4 * k := by nlinarith
  have hid : (x₁ + x₂ - k) ^ 2 - 4 * (x₁ * x₂) = (x₁ - x₂) ^ 2 - 2 * k * (x₁ + x₂) + k ^ 2 := by ring
  nlinarith

/-- **T72.1 (Multiplicative Sidon `B₂^×` Rigidity of `counterexampleInterval n`)**:
For every `n : ℕ`, all unordered pairwise products in `counterexampleInterval n` are distinct. -/
theorem mul_eq_mul_iff_of_mem_counterexampleInterval {n m₁ m₂ m₃ m₄ : ℕ}
    (hm₁ : m₁ ∈ counterexampleInterval n) (hm₂ : m₂ ∈ counterexampleInterval n)
    (hm₃ : m₃ ∈ counterexampleInterval n) (hm₄ : m₄ ∈ counterexampleInterval n) :
    m₁ * m₂ = m₃ * m₄ ↔ (m₁ = m₃ ∧ m₂ = m₄) ∨ (m₁ = m₄ ∧ m₂ = m₃) := by
  constructor
  · intro hmul
    rw [counterexampleInterval, Finset.mem_Ioc] at hm₁ hm₂ hm₃ hm₄
    have hU : counterexampleUpper n = nthPrime n + 1 + Nat.sqrt (4 * nthPrime n) := by
      rw [counterexampleUpper_eq, floor_two_mul_sqrt_eq_natSqrt_four_mul]
    have hsq : (Nat.sqrt (4 * nthPrime n)) ^ 2 ≤ 4 * nthPrime n := Nat.sqrt_le' (4 * nthPrime n)
    set p : ℤ := (nthPrime n : ℤ)
    set H : ℤ := 1 + (Nat.sqrt (4 * nthPrime n) : ℤ)
    have hp : 0 ≤ p := Int.natCast_nonneg _
    have hH : (H - 1) ^ 2 ≤ 4 * p := by
      have hsqZ : ((Nat.sqrt (4 * nthPrime n) : ℤ)) ^ 2 ≤ ((4 * nthPrime n : ℕ) : ℤ) := by
        exact_mod_cast hsq
      have hH1 : H - 1 = (Nat.sqrt (4 * nthPrime n) : ℤ) := by ring
      rw [hH1]
      simpa [p] using hsqZ
    set x₁ : ℤ := (m₁ : ℤ) - p
    set x₂ : ℤ := (m₂ : ℤ) - p
    set x₃ : ℤ := (m₃ : ℤ) - p
    set x₄ : ℤ := (m₄ : ℤ) - p
    have hx₁ : 1 ≤ x₁ := by omega
    have hx₁H : x₁ ≤ H := by omega
    have hx₂ : 1 ≤ x₂ := by omega
    have hx₂H : x₂ ≤ H := by omega
    have hx₃ : 1 ≤ x₃ := by omega
    have hx₃H : x₃ ≤ H := by omega
    have hx₄ : 1 ≤ x₄ := by omega
    have hx₄H : x₄ ≤ H := by omega
    have hmulZ : (p + x₁) * (p + x₂) = (p + x₃) * (p + x₄) := by
      have hmZ : (m₁ : ℤ) * (m₂ : ℤ) = (m₃ : ℤ) * (m₄ : ℤ) := by exact_mod_cast hmul
      have h1 : p + x₁ = m₁ := by ring
      have h2 : p + x₂ = m₂ := by ring
      have h3 : p + x₃ = m₃ := by ring
      have h4 : p + x₄ = m₄ := by ring
      rw [h1, h2, h3, h4]
      exact hmZ
    set k : ℤ := x₁ + x₂ - x₃ - x₄
    rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
    · exact absurd (mul_eq_mul_aux_pos hp hH hx₃ hx₃H hx₄ hx₄H hx₁ hx₂
        (by omega) hmulZ.symm) id
    · have hsum_eq : x₁ + x₂ = x₃ + x₄ := by omega
      have hprod_eq : x₁ * x₂ = x₃ * x₄ := by nlinarith
      have hfac : (x₁ - x₃) * (x₁ - x₄) = 0 := by
        calc
          (x₁ - x₃) * (x₁ - x₄) = x₁ ^ 2 - x₁ * (x₃ + x₄) + x₃ * x₄ := by ring
          _ = x₁ ^ 2 - x₁ * (x₁ + x₂) + x₁ * x₂ := by rw [hsum_eq, hprod_eq]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h13 | h14
      · left; constructor <;> omega
      · right; constructor <;> omega
    · exact absurd (mul_eq_mul_aux_pos hp hH hx₁ hx₁H hx₂ hx₂H hx₃ hx₄
        (by omega) hmulZ) id
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ring

/-- **T72.2 (Distinct Elements in `counterexampleInterval n` Never Multiply to a Square)**:
For every `n : ℕ` and `m₁ ≠ m₂` in `counterexampleInterval n`, `¬ IsSquare (m₁ * m₂)`. -/
theorem not_isSquare_mul_of_mem_counterexampleInterval {n m₁ m₂ : ℕ}
    (hm₁ : m₁ ∈ counterexampleInterval n) (hm₂ : m₂ ∈ counterexampleInterval n)
    (hne : m₁ ≠ m₂) :
    ¬ IsSquare (m₁ * m₂) := by
  intro hsq
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_mul_self (m₁ * m₂)).mp hsq
  have hm₁I := Finset.mem_Ioc.mp hm₁
  have hm₂I := Finset.mem_Ioc.mp hm₂
  have hrI : r ∈ counterexampleInterval n := by
    rw [counterexampleInterval, Finset.mem_Ioc]
    constructor
    · nlinarith
    · nlinarith
  have hiff := (mul_eq_mul_iff_of_mem_counterexampleInterval hm₁ hm₂ hrI hrI).mp hr
  rcases hiff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne rfl
  · exact hne rfl

/-- **T72.3 (Exact Pronic XOR Dichotomy on `counterexampleInterval n` for `n ≥ 1`)**:
For every `n ≥ 1`, `s * (s + 1) ∈ counterexampleInterval n ↔ p_n < s * (s + 1)` and
`(s + 1) * (s + 2) ∈ counterexampleInterval n ↔ s * (s + 1) < p_n`. -/
theorem pronic_mem_counterexampleInterval_iff {n : ℕ} (hn : 1 ≤ n) :
    (Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) ∈ counterexampleInterval n ↔
        nthPrime n < Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1)) ∧
      ((Nat.sqrt (nthPrime n) + 1) * (Nat.sqrt (nthPrime n) + 2) ∈ counterexampleInterval n ↔
        Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) < nthPrime n) := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  have hp_prime : p.Prime := nthPrime_prime n
  have hp0_lt : nthPrime 0 < p :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp3 : 3 ≤ p := by omega
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt_sq : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hU_eq : U = p + 1 + Nat.sqrt (4 * p) := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq,
      floor_two_mul_sqrt_eq_natSqrt_four_mul]
  have hp_ne_sq : p ≠ s ^ 2 := by
    intro heq
    rcases eq_or_lt_of_le hs1 with hs_eq1 | hs2
    · rw [← hs_eq1] at heq; omega
    · have hnp : ¬ (s * s).Prime := Nat.not_prime_mul (by omega) (by omega)
      rw [sq] at heq
      exact hnp (heq ▸ hp_prime)
  have hp_ne_pronic : p ≠ s * (s + 1) := by
    intro heq
    rcases eq_or_lt_of_le hs1 with hs_eq1 | hs2
    · rw [← hs_eq1] at heq; omega
    · have hnp : ¬ (s * (s + 1)).Prime := Nat.not_prime_mul (by omega) (by omega)
      exact hnp (heq ▸ hp_prime)
  have h2s_le : 2 * s ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by nlinarith)
  constructor
  · constructor
    · intro hmem
      exact (Finset.mem_Ioc.mp hmem).1
    · intro hlt
      rw [counterexampleInterval, Finset.mem_Ioc]
      refine ⟨hlt, ?_⟩
      nlinarith
  · constructor
    · intro hmem
      have hmem' := Finset.mem_Ioc.mp hmem
      by_contra hle
      have hlt : p < s * (s + 1) := lt_of_le_of_ne (not_lt.mp hle) hp_ne_pronic
      have hsqrt_lt : Nat.sqrt (4 * p) < 2 * s + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
      nlinarith
    · intro hlt
      rw [counterexampleInterval, Finset.mem_Ioc]
      have h2s1_le : 2 * s + 1 ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by nlinarith)
      refine ⟨by nlinarith, by nlinarith⟩

/-- **T72.4 (Scale-Critical Coprime-Isolation Characterization of Primes in `counterexampleInterval n`)**:
For every `n ≥ 1` (`nthPrime n ≥ 3`) and `m ∈ counterexampleInterval n`, `m` is prime if and only if
`m` is coprime to every other element `m' ∈ counterexampleInterval n`. -/
theorem prime_iff_forall_coprime_of_mem_counterexampleInterval {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ∈ counterexampleInterval n) :
    m.Prime ↔ ∀ m' ∈ counterexampleInterval n, m' ≠ m → Nat.Coprime m m' := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  have hp0_lt : nthPrime 0 < p :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp3 : 3 ≤ p := by omega
  have hU_eq : U = p + 1 + Nat.sqrt (4 * p) := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq,
      floor_two_mul_sqrt_eq_natSqrt_four_mul]
  have hsqrt_lt : Nat.sqrt (4 * p) < p + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
  have hU_le : U ≤ 2 * p + 1 := by omega
  have hmI := Finset.mem_Ioc.mp hm
  constructor
  · intro hmP m' hm' hne
    have hm'I := Finset.mem_Ioc.mp hm'
    refine hmP.coprime_iff_not_dvd.mpr ?_
    rintro ⟨k, hk⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · omega
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact hne (by omega)
      · have hk2 : 2 ≤ k := by omega
        have h2m : 2 * m ≤ m' := by nlinarith
        omega
  · intro hcop
    by_contra hm_np
    have hm1 : m ≠ 1 := by omega
    set q := m.minFac
    have hqP : q.Prime := Nat.minFac_prime hm1
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hq1 : 1 ≤ q := hqP.pos
    have hq2 : 2 ≤ q := hqP.two_le
    set c := m / q
    have hmul : q * c = m := Nat.mul_div_cancel' hqm
    have hc_ne0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hc_ne1 : c ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hmul
      exact hm_np (hmul ▸ hqP)
    have hc2 : 2 ≤ c := by
      rcases hc_eq : c with _ | _ | k
      · exact absurd hc_eq hc_ne0
      · exact absurd hc_eq hc_ne1
      · exact Nat.le_add_left 2 k
    have hqc : q ≤ c := Nat.minFac_le_of_dvd hc2 (hmul ▸ dvd_mul_left c q)
    have hqq : q ^ 2 ≤ m := by nlinarith
    have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
    have hq_le : q ≤ s + 1 := by nlinarith
    have hdiv2 : 2 ≤ U / q - p / q := two_le_div_sub_div_of_le_sqrt_succ hn hq1 hq_le
    set m₁ := q * (p / q + 1)
    set m₂ := q * (p / q + 2)
    have hdiv_mod : q * (p / q) + p % q = p := Nat.div_add_mod p q
    have hmod_lt : p % q < q := Nat.mod_lt p hq1
    have hm₁_gt : p < m₁ := by
      dsimp [m₁]
      rw [Nat.mul_add, mul_one]
      omega
    have hm₂_gt : p < m₂ := by
      dsimp [m₂]
      rw [Nat.mul_add]
      omega
    have hk₂_le : p / q + 2 ≤ U / q := by omega
    have hqU : q * (U / q) ≤ U := Nat.mul_div_le U q
    have hm₂_le : m₂ ≤ U := le_trans (Nat.mul_le_mul_left q hk₂_le) hqU
    have hm₁_le : m₁ ≤ U := le_trans (Nat.mul_le_mul_left q (by omega)) hm₂_le
    have hm₁_mem : m₁ ∈ counterexampleInterval n := Finset.mem_Ioc.mpr ⟨hm₁_gt, hm₁_le⟩
    have hm₂_mem : m₂ ∈ counterexampleInterval n := Finset.mem_Ioc.mpr ⟨hm₂_gt, hm₂_le⟩
    have hm₁_ne_m₂ : m₁ ≠ m₂ := by
      dsimp [m₁, m₂]
      intro h
      have := Nat.mul_left_cancel hq1 h
      omega
    have hcontra : ∀ m' ∈ counterexampleInterval n, q ∣ m' → m' ≠ m → False := by
      intro m' hm' hqm' hne
      have hcop' : Nat.Coprime m m' := hcop m' hm' hne
      have hqdvd1 : q ∣ 1 := hcop'.symm ▸ Nat.dvd_gcd hqm' hqm
      have hq_le1 : q ≤ 1 := Nat.le_of_dvd (by decide) hqdvd1
      omega
    by_cases h1 : m₁ = m
    · exact hcontra m₂ hm₂_mem (dvd_mul_right q _) (fun h2 ↦ hm₁_ne_m₂ (h1.trans h2.symm))
    · exact hcontra m₁ hm₁_mem (dvd_mul_right q _) h1

/-- **T72.5 (Endgame Gateway 3L — Pillai–Brauer Coprime-Isolation Equivalence for `AndricaAt n`)**:
For every `n ≥ 1`, `AndricaAt n` holds if and only if some element of `counterexampleInterval n` is
coprime to every other element of `counterexampleInterval n`. -/
theorem andricaAt_iff_exists_coprime_all {n : ℕ} (hn : 1 ≤ n) :
    AndricaAt n ↔ ∃ m ∈ counterexampleInterval n,
      ∀ m' ∈ counterexampleInterval n, m' ≠ m → Nat.Coprime m m' := by
  rw [andricaAt_iff_exists_maxSmoothDiv_eq_one]
  constructor
  · rintro ⟨m, hm, hm1⟩
    exact ⟨m, hm, (prime_iff_forall_coprime_of_mem_counterexampleInterval hn hm).mp
      ((maxSmoothDiv_eq_one_iff_prime hm).mp hm1)⟩
  · rintro ⟨m, hm, hcop⟩
    exact ⟨m, hm, (maxSmoothDiv_eq_one_iff_prime hm).mpr
      ((prime_iff_forall_coprime_of_mem_counterexampleInterval hn hm).mpr hcop)⟩

end Andrica
