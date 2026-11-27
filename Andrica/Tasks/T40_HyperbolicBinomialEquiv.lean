import Andrica.Counterexample
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev

/-!
# Task `T40` — Discrete `Nat.sqrt (4 * p)` Span, Disjoint Cofactor Intervals & Exact Hyperbolic Binomial `↔`

Isolated Neon proof task (`Andrica/Tasks/T40_HyperbolicBinomialEquiv.lean`).
Upgrades `T38` (`Andrica/Counterexample.lean`) from an inequality to an **exact (`=`) algebraic identity**
and **Endgame Gateway 3C (`↔`)** for every prime `nthPrime n ≥ 7`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T40a (Exact Discrete Floor-Sqrt Identity)**: For every `m : ℕ`,
`⌊2 * Real.sqrt (m : ℝ)⌋₊ = Nat.sqrt (4 * m)`. -/
theorem floor_two_mul_sqrt_eq_natSqrt_four_mul (m : ℕ) :
    ⌊2 * Real.sqrt (m : ℝ)⌋₊ = Nat.sqrt (4 * m) := by
  have hleR : (Nat.sqrt (4 * m) : ℝ) ^ 2 ≤ ((4 * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (4 * m)
  have hltR : ((4 * m : ℕ) : ℝ) < ((Nat.sqrt (4 * m) : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (4 * m)
  have hsq : (2 * Real.sqrt (m : ℝ)) ^ 2 = ((4 * m : ℕ) : ℝ) := by
    push_cast
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h1 : 0 ≤ (Nat.sqrt (4 * m) : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ 2 * Real.sqrt (m : ℝ) := by positivity
    nlinarith
  · by_contra h
    push Not at h
    have h1 : 0 ≤ (Nat.sqrt (4 * m) : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ 2 * Real.sqrt (m : ℝ) := by positivity
    nlinarith

/-- **T40b (Pure `ℕ` Formula for `andricaSpan`)**: `andricaSpan n = 1 + Nat.sqrt (4 * nthPrime n)`. -/
theorem andricaSpan_eq_one_add_natSqrt (n : ℕ) :
    andricaSpan n = 1 + Nat.sqrt (4 * nthPrime n) := by
  unfold andricaSpan
  rw [floor_two_mul_sqrt_eq_natSqrt_four_mul]

private lemma counterexampleUpper_eq_add_andricaSpan (n : ℕ) :
    counterexampleUpper n = nthPrime n + andricaSpan n := by
  rw [counterexampleUpper_eq]
  unfold andricaSpan
  omega

private lemma andricaSpan_lt_nthPrime {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    andricaSpan n < nthPrime n := by
  rw [andricaSpan_eq_one_add_natSqrt]
  have hsq : 4 * nthPrime n < (nthPrime n - 1) ^ 2 := by
    zify [show 1 ≤ nthPrime n by omega]
    nlinarith
  have hsqrt : Nat.sqrt (4 * nthPrime n) < nthPrime n - 1 := Nat.sqrt_lt'.mpr hsq
  omega

private lemma counterexampleUpper_lt_two_mul {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    counterexampleUpper n < 2 * nthPrime n := by
  have hN := counterexampleUpper_eq_add_andricaSpan n
  have hH := andricaSpan_lt_nthPrime hp7
  omega

private lemma counterexampleUpper_lt_andricaSpan_sq {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    counterexampleUpper n < (andricaSpan n) ^ 2 := by
  have hH := andricaSpan_eq_one_add_natSqrt n
  have h4p : 4 * nthPrime n < (Nat.sqrt (4 * nthPrime n) + 1) ^ 2 :=
    Nat.lt_succ_sqrt' (4 * nthPrime n)
  have h4p' : 4 * nthPrime n < (andricaSpan n) ^ 2 := by
    rw [hH, add_comm]
    exact h4p
  have hN := counterexampleUpper_lt_two_mul hp7
  omega

/-- **T40c (Pairwise Disjointness of Hyperbolic Cofactor Intervals)**: For `7 ≤ nthPrime n` and
`2 ≤ d₁ < d₂ ≤ counterexampleUpper n / (andricaSpan n + 1)`, the upper endpoint of the `d₂`-interval
lies at or below the lower endpoint of the `d₁`-interval:
`counterexampleUpper n / d₂ ≤ max (andricaSpan n) (nthPrime n / d₁)`. -/
theorem cofactorUpper_le_cofactorLower {n d₁ d₂ : ℕ} (hp7 : 7 ≤ nthPrime n)
    (hd₁ : 2 ≤ d₁) (hlt : d₁ < d₂)
    (hd₂ : d₂ ≤ counterexampleUpper n / (andricaSpan n + 1)) :
    counterexampleUpper n / d₂ ≤ max (andricaSpan n) (nthPrime n / d₁) := by
  set N := counterexampleUpper n
  set H := andricaSpan n
  set p := nthPrime n
  have _ := hp7
  have _ := hd₂
  have hN : N = p + H := counterexampleUpper_eq_add_andricaSpan n
  by_cases hq : N / d₂ ≤ H
  · exact le_trans hq (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    by_contra hlt_div
    push Not at hlt_div
    set q := N / d₂
    have hHq : H + 1 ≤ q := by omega
    have hpq : p / d₁ + 1 ≤ q := by omega
    have hd1_pos : 0 < d₁ := by omega
    have hdiv_mod : d₁ * (p / d₁) + p % d₁ = p := Nat.div_add_mod p d₁
    have hmod_lt : p % d₁ < d₁ := Nat.mod_lt p hd1_pos
    have hp_lt_mul : p < d₁ * q := by
      have h1 : p < d₁ * (p / d₁ + 1) := by nlinarith
      have h2 : d₁ * (p / d₁ + 1) ≤ d₁ * q := Nat.mul_le_mul_left d₁ hpq
      omega
    have hd2q_le_N : d₂ * q ≤ N := Nat.mul_div_le N d₂
    have hd1_succ_le : (d₁ + 1) * q ≤ d₂ * q := Nat.mul_le_mul_right q hlt
    nlinarith

/-- **T40d (Exact Hyperbolic Binomial–Chebyshev Decomposition Identity Above `p_n ≥ 7`)**:
For every `n : ℕ` with `7 ≤ nthPrime n`, `Real.log (andricaBinom n : ℝ)` equals the sum of:
1. the short-interval Chebyshev jump `θ(p_n + H) - θ(p_n)` (`q > p_n`),
2. the small-prime Kummer carry sum `∑_{q ≤ H} v_q(andricaBinom n) * log q`, and
3. the pairwise-disjoint hyperbolic cofactor Chebyshev jumps `∑_{d = 2}^{⌊(p_n + H)/(H + 1)⌋} (θ(⌊(p_n + H)/d⌋) - θ(max H ⌊p_n / d⌋))`! -/
theorem theta_jump_add_carry_add_cofactor_eq_log_andricaBinom {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    (Chebyshev.theta (counterexampleUpper n : ℝ) - Chebyshev.theta (nthPrime n : ℝ)) +
      (∑ q ∈ Nat.primesLE (andricaSpan n),
        ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ d ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
        (Chebyshev.theta ((counterexampleUpper n / d : ℕ) : ℝ) -
          Chebyshev.theta ((max (andricaSpan n) (nthPrime n / d) : ℕ) : ℝ))) =
      Real.log (andricaBinom n : ℝ) := by
  set N := counterexampleUpper n
  set H := andricaSpan n
  set p := nthPrime n
  set v : ℕ → ℕ := fun q ↦ (andricaBinom n).factorization q
  have hN_eq : N = p + H := counterexampleUpper_eq_add_andricaSpan n
  have hH_lt_p : H < p := andricaSpan_lt_nthPrime hp7
  have hN_lt_2p : N < 2 * p := counterexampleUpper_lt_two_mul hp7
  have hN_lt_H2 : N < H ^ 2 := counterexampleUpper_lt_andricaSpan_sq hp7
  have hH_le_N : H ≤ N := by omega
  have hp_le_N : p ≤ N := by omega
  have hH_pos : 0 < H := by
    change 0 < andricaSpan n
    rw [andricaSpan_eq_one_add_natSqrt]
    omega
  have hbinom_pos : 0 < andricaBinom n := Nat.choose_pos hH_le_N
  have hbinom_ne : andricaBinom n ≠ 0 := hbinom_pos.ne'
  have hfac_eq : (p + 1).ascFactorial H = Nat.factorial H * andricaBinom n := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    rw [← hN_eq]
    rfl
  -- Step 1: log (andricaBinom n) = ∑ q ∈ primesLE N, v q * log q
  have hprod : (∏ q ∈ Finset.range (N + 1), q ^ v q) = andricaBinom n :=
    Nat.prod_pow_factorization_choose N H hH_le_N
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
    rw [hlog_range, Nat.primesLE_eq_filter_range]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro q hq hq_not
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hq_not
    have hqp : ¬ Nat.Prime q := hq_not (Finset.mem_range.mp hq)
    have hv0 : v q = 0 := Nat.factorization_eq_zero_of_not_prime _ hqp
    simp [hv0]
  -- Step 2: Partition primesLE N into primesLE H, primesLE p \ primesLE H, and primesLE N \ primesLE p
  have hsub_Hp : Nat.primesLE H ⊆ Nat.primesLE p := by
    intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨le_trans hq.1 hH_lt_p.le, hq.2⟩
  have hsub_pN : Nat.primesLE p ⊆ Nat.primesLE N := by
    intro q hq
    rw [Nat.mem_primesLE] at hq ⊢
    exact ⟨le_trans hq.1 hp_le_N, hq.2⟩
  have hpart : ∑ q ∈ Nat.primesLE N, (v q : ℝ) * Real.log (q : ℝ) =
      (∑ q ∈ Nat.primesLE N \ Nat.primesLE p, (v q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Nat.primesLE p \ Nat.primesLE H, (v q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Nat.primesLE H, (v q : ℝ) * Real.log (q : ℝ)) := by
    have h1 := Finset.sum_sdiff hsub_pN (f := fun q ↦ (v q : ℝ) * Real.log (q : ℝ))
    have h2 := Finset.sum_sdiff hsub_Hp (f := fun q ↦ (v q : ℝ) * Real.log (q : ℝ))
    linarith
  -- Helper: for any prime q > H, v q ≤ 1
  have hv_le_one : ∀ q, Nat.Prime q → H < q → v q ≤ 1 := by
    intro q _ hHq
    have hlt_sq : N < q ^ 2 := lt_of_lt_of_le hN_lt_H2 (Nat.pow_le_pow_left hHq.le 2)
    exact Nat.factorization_choose_le_one hlt_sq
  -- Step 3: Short-interval jump (p < q ≤ N)
  have hjump : ∑ q ∈ Nat.primesLE N \ Nat.primesLE p, (v q : ℝ) * Real.log (q : ℝ) =
      Chebyshev.theta (N : ℝ) - Chebyshev.theta (p : ℝ) := by
    have hsum_eq : ∑ q ∈ Nat.primesLE N \ Nat.primesLE p, (v q : ℝ) * Real.log (q : ℝ) =
        ∑ q ∈ Nat.primesLE N \ Nat.primesLE p, Real.log (q : ℝ) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hq
      have hqp : Nat.Prime q := hq.1.2
      have hq_le_N : q ≤ N := hq.1.1
      have hp_lt_q : p < q := by
        by_contra hle
        exact hq.2 ⟨by omega, hqp⟩
      have hH_lt_q : H < q := lt_trans hH_lt_p hp_lt_q
      have hv1 : v q ≤ 1 := hv_le_one q hqp hH_lt_q
      have hdvd_asc : q ∣ (p + 1).ascFactorial H :=
        (Nat.Prime.dvd_ascFactorial_iff hqp).mpr ⟨q - (p + 1), by omega, by
          convert dvd_refl q using 1
          omega⟩
      rw [hfac_eq] at hdvd_asc
      have hndvd_fac : ¬ q ∣ Nat.factorial H := by
        rw [hqp.dvd_factorial]
        omega
      have hdvd_binom : q ∣ andricaBinom n :=
        (hqp.dvd_mul.mp hdvd_asc).resolve_left hndvd_fac
      have hv_pos : 0 < v q := hqp.factorization_pos_of_dvd hbinom_ne hdvd_binom
      have hv_eq : v q = 1 := by omega
      simp [hv_eq]
    rw [hsum_eq]
    have hs := Finset.sum_sdiff hsub_pN (f := fun q : ℕ ↦ Real.log (q : ℝ))
    rw [Chebyshev.theta_eq_sum_primesLE_log N, Chebyshev.theta_eq_sum_primesLE_log p]
    linarith
  -- Step 4: Medium-prime cofactor bijection (H < q ≤ p)
  set D : Finset ℕ := Finset.Icc 2 (N / (H + 1))
  set F : ℕ → Finset ℕ := fun d ↦ Nat.primesLE (N / d) \ Nat.primesLE (max H (p / d))
  have hdisj : (D : Set ℕ).PairwiseDisjoint F := by
    intro d₁ hd₁ d₂ hd₂ hne
    simp only [Finset.mem_coe, D, Finset.mem_Icc] at hd₁ hd₂
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [F, Finset.mem_sdiff, Nat.mem_primesLE, not_and] at hq₁ hq₂
    have hq_prime : Nat.Prime q := hq₁.1.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcut : N / d₂ ≤ max H (p / d₁) :=
        cofactorUpper_le_cofactorLower hp7 hd₁.1 hlt hd₂.2
      have hq_gt : max H (p / d₁) < q := by
        by_contra hle
        exact hq₁.2 (by omega) hq_prime
      have hq_le : q ≤ N / d₂ := hq₂.1.1
      omega
    · have hcut : N / d₁ ≤ max H (p / d₂) :=
        cofactorUpper_le_cofactorLower hp7 hd₂.1 hgt hd₁.2
      have hq_gt : max H (p / d₂) < q := by
        by_contra hle
        exact hq₂.2 (by omega) hq_prime
      have hq_le : q ≤ N / d₁ := hq₁.1.1
      omega
  have hbiUnion_eq :
      (Nat.primesLE p \ Nat.primesLE H).filter (fun q ↦ q ∣ andricaBinom n) = D.biUnion F := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_biUnion,
      D, F, Finset.mem_Icc, not_and]
    constructor
    · rintro ⟨⟨⟨hq_le_p, hqp⟩, hnot_H⟩, hdvd⟩
      have hHq : H < q := by
        by_contra hle
        exact hnot_H (by omega) hqp
      have hdvd_asc : q ∣ (p + 1).ascFactorial H := by
        rw [hfac_eq]
        exact dvd_mul_of_dvd_right hdvd _
      obtain ⟨i, hi, hqi⟩ := (Nat.Prime.dvd_ascFactorial_iff hqp).mp hdvd_asc
      set m := p + 1 + i
      have hm_gt : p < m := by omega
      have hm_le : m ≤ N := by omega
      set d := m / q
      have hmul : d * q = m := Nat.div_mul_cancel hqi
      have hd_ne0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        omega
      have hd_ne1 : d ≠ 1 := by
        intro h1
        rw [h1, one_mul] at hmul
        omega
      have hd_ge2 : 2 ≤ d :=
        Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hd_ne0) hd_ne1.symm)
      have hd_le_ub : d ≤ N / (H + 1) := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < H + 1)).mpr ?_
        calc
          d * (H + 1) ≤ d * q := Nat.mul_le_mul_left d hHq
          _ = m := hmul
          _ ≤ N := hm_le
      have hp_div_lt : p / d < q := by
        by_contra hle
        have h1 : d * q ≤ d * (p / d) := Nat.mul_le_mul_left d (by omega)
        have h2 : d * (p / d) ≤ p := Nat.mul_div_le p d
        omega
      have hq_le_div : q ≤ N / d := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_
        rw [Nat.mul_comm, hmul]
        exact hm_le
      refine ⟨d, ⟨hd_ge2, hd_le_ub⟩, ⟨hq_le_div, hqp⟩, ?_⟩
      intro hle _
      omega
    · rintro ⟨d, ⟨hd_ge2, _⟩, ⟨hq_le_div, hqp⟩, hnot_max⟩
      have hq_gt_max : max H (p / d) < q := by
        by_contra hle
        exact hnot_max (by omega) hqp
      have hHq : H < q := by omega
      have hp_div_lt : p / d < q := by omega
      have hq_le_p : q ≤ p := by
        have hdiv2 : N / d ≤ N / 2 := Nat.div_le_div_left hd_ge2 (by omega)
        have hdiv_lt : N / 2 < p := Nat.div_lt_of_lt_mul (by omega)
        omega
      refine ⟨⟨⟨hq_le_p, hqp⟩, fun hle _ ↦ by omega⟩, ?_⟩
      set m := d * q
      have hp_lt_m : p < m := by
        have hdm : d * (p / d) + p % d = p := Nat.div_add_mod p d
        have hmod : p % d < d := Nat.mod_lt p (by omega)
        have h1 : p < d * (p / d + 1) := by nlinarith
        have h2 : d * (p / d + 1) ≤ d * q := Nat.mul_le_mul_left d hp_div_lt
        omega
      have hm_le_N : m ≤ N := by
        calc
          d * q ≤ d * (N / d) := Nat.mul_le_mul_left d hq_le_div
          _ ≤ N := Nat.mul_div_le N d
      have hdvd_asc : q ∣ (p + 1).ascFactorial H := by
        refine (Nat.Prime.dvd_ascFactorial_iff hqp).mpr ⟨m - (p + 1), by omega, ?_⟩
        have hm_eq : p + 1 + (m - (p + 1)) = d * q := by omega
        rw [hm_eq]
        exact dvd_mul_left q d
      rw [hfac_eq] at hdvd_asc
      have hndvd_fac : ¬ q ∣ Nat.factorial H := by
        rw [hqp.dvd_factorial]
        omega
      exact (hqp.dvd_mul.mp hdvd_asc).resolve_left hndvd_fac
  have hcofactor :
      ∑ q ∈ Nat.primesLE p \ Nat.primesLE H, (v q : ℝ) * Real.log (q : ℝ) =
        ∑ d ∈ D, (Chebyshev.theta ((N / d : ℕ) : ℝ) -
          Chebyshev.theta ((max H (p / d) : ℕ) : ℝ)) := by
    have h1 :
        ∑ q ∈ Nat.primesLE p \ Nat.primesLE H, (v q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ (Nat.primesLE p \ Nat.primesLE H).filter (fun q ↦ q ∣ andricaBinom n),
            Real.log (q : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE p \ Nat.primesLE H)
        (fun q ↦ q ∣ andricaBinom n) (fun q ↦ (v q : ℝ) * Real.log (q : ℝ))]
      have hzero :
          ∑ q ∈ (Nat.primesLE p \ Nat.primesLE H).filter (fun q ↦ ¬ q ∣ andricaBinom n),
            (v q : ℝ) * Real.log (q : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        rw [Finset.mem_filter] at hq
        have hv0 : v q = 0 := Nat.factorization_eq_zero_of_not_dvd hq.2
        simp [hv0]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE, not_and] at hq
      have hqp : Nat.Prime q := hq.1.1.2
      have hHq : H < q := by
        by_contra hle
        exact hq.1.2 (by omega) hqp
      have hv1 : v q ≤ 1 := hv_le_one q hqp hHq
      have hv_pos : 0 < v q := hqp.factorization_pos_of_dvd hbinom_ne hq.2
      have hv_eq : v q = 1 := by omega
      simp [hv_eq]
    rw [h1, hbiUnion_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [D, Finset.mem_Icc] at hd
    have hsub_d : Nat.primesLE (max H (p / d)) ⊆ Nat.primesLE (N / d) := by
      intro q hq
      rw [Nat.mem_primesLE] at hq ⊢
      have hH_le_div : H ≤ N / d := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_
        have h1 : d * (H + 1) ≤ (N / (H + 1)) * (H + 1) := Nat.mul_le_mul_right (H + 1) hd.2
        have h2 : (N / (H + 1)) * (H + 1) ≤ N := Nat.div_mul_le_self N (H + 1)
        nlinarith
      have hp_le_div : p / d ≤ N / d := Nat.div_le_div_right hp_le_N
      exact ⟨le_trans hq.1 (max_le hH_le_div hp_le_div), hq.2⟩
    have hs := Finset.sum_sdiff hsub_d (f := fun q : ℕ ↦ Real.log (q : ℝ))
    rw [Chebyshev.theta_eq_sum_primesLE_log (N / d),
      Chebyshev.theta_eq_sum_primesLE_log (max H (p / d))]
    linarith
  rw [hlog_primes, hpart, hjump, hcofactor]
  ring

/-- **T40e (Endgame Gateway 3C — Exact Hyperbolic Carry + Cofactor Equivalence `↔`)**:
For every `n : ℕ` with `7 ≤ nthPrime n`, `AndricaAt n` holds **if and only if** the small-prime
Kummer carry sum plus the hyperbolic cofactor Chebyshev sum is strictly less than `log (andricaBinom n)`. -/
theorem andricaAt_iff_carry_add_cofactor_lt_log_andricaBinom {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    AndricaAt n ↔
      (∑ q ∈ Nat.primesLE (andricaSpan n),
        ((andricaBinom n).factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ d ∈ Finset.Icc 2 (counterexampleUpper n / (andricaSpan n + 1)),
        (Chebyshev.theta ((counterexampleUpper n / d : ℕ) : ℝ) -
          Chebyshev.theta ((max (andricaSpan n) (nthPrime n / d) : ℕ) : ℝ))) <
      Real.log (andricaBinom n : ℝ) := by
  have htheta_eq : Chebyshev.theta ((Real.sqrt (nthPrime n : ℝ) + 1) ^ 2) =
      Chebyshev.theta (counterexampleUpper n : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE_log]
    rfl
  rw [andricaAt_iff_theta_lt_sq, htheta_eq]
  have hid := theta_jump_add_carry_add_cofactor_eq_log_andricaBinom hp7
  constructor
  · intro hlt
    linarith
  · intro hlt
    linarith

end Andrica
