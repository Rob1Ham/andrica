import Andrica.SixtyFourHundredThirteenthsCofactorGateway
import Andrica.UnconditionalChiFourSawtoothAndSplitGateways
import Andrica.OptimalSeventeenThirtiethsWeylGateway

/-!
# Task `T192` — Optimal `∀ θ < 17 / 30` Shifted Untwisted & `χ_{-4}` Sawtooth Cancellation + `(1 / 2 - ε) * H` Split Mod-`4` Odd-Divisor Gateways

Isolated Neon proof task (`Andrica/Tasks/T192_ArbitraryThetaSeventeenThirtiethsSplitGateways.lean`).
Read `Andrica/SixtyFourHundredThirteenthsCofactorGateway.lean` (`T162`, lines `44–190` and `2150–2800`),
`Andrica/ThirteenTwentyThirdsCofactorGateway.lean` (`T123.1`, lines `71–145` for `card_divisors_le_const_mul_rpow_inv_two_thousand`),
`Andrica/UnconditionalChiFourSawtoothAndSplitGateways.lean` (`T172`, lines `200–2955` — COMPLETE SINGLE-BAND BLUEPRINT!), and
`Andrica/ModFourSplitOddChebyshevGateway.lean` (`T170`, lines `850–1955` — COMPLETE SPLIT MOD-4 BLUEPRINT!) first!

Gate-0 verified with **`0` violations across `3,997 / 3,997` rational exponents `θ < 17 / 30`** in
`research/scratch/wave38_gate0_t175_t178_master.py`:
Pushes BOTH untwisted and `χ_{-4}`-twisted shifted von Mangoldt sawtooth sums AND the simultaneous
`1 (mod 4)` & `3 (mod 4)` odd-divisor Chebyshev gateways all the way to the **exact optimal `1`-step `(1 / 6, 2 / 3)`
Weyl ceiling `∀ θ ∈ (1 / 2, 17 / 30)`** and **arbitrary `(1 / 2 - ε) * H` (`0 < ε`)**!

### Exact Step-by-Step Proof Blueprint:
1. **`T192.1` (`card_divisors_le_const_mul_rpow_of_pos_eps`)**:
   Generalize `card_divisors_le_const_mul_rpow_inv_two_thousand` (`ThirteenTwentyThirdsCofactorGateway.lean` lines `71–145`)
   from `1 / 2000` to **arbitrary `0 < ε`**:
   - Set `N : ℕ := Nat.ceil (1 / ε) + 1` (`so 2 ≤ N` and `1 / (N : ℝ) ≤ ε`; for `1 ≤ m`, `(m : ℝ) ^ (1 / (N : ℝ)) ≤ (m : ℝ) ^ ε`!).
   - Prove `(1 + 1 / (2 * (N : ℝ))) ^ e ≥ 1 + (e : ℝ) / (2 * N) + (e : ℝ) * ((e : ℝ) - 1) / (8 * (N : ℝ) ^ 2)` by induction on `e : ℕ`,
     giving `(e + 1 : ℝ) ≤ (8 * (N : ℝ) ^ 2 + 5) * (1 + 1 / (2 * (N : ℝ))) ^ e`!
   - Since `Real.log (1 + 1 / (2 * N)) ≤ 1 / (2 * N) ≤ (1 / N) * Real.log 2 = Real.log ((2 : ℝ) ^ (1 / (N : ℝ)))`,
     `1 + 1 / (2 * (N : ℝ)) ≤ (p : ℝ) ^ (1 / (N : ℝ))` for all primes `p < 2 ^ N`, while for primes `p ≥ 2 ^ N`,
     `2 ≤ (p : ℝ) ^ (1 / (N : ℝ))` (`and e + 1 ≤ 2 ^ e`). Hence `C₀ := (8 * (N : ℝ) ^ 2 + 5) ^ (2 ^ N)` works for all `1 ≤ m`!

2. **`T192.2` & `T192.3` (Unified Single-Band `(⌊X^{2/5}⌋, K]` Schedule for ALL `θ < 17 / 30`)**:
   - Normalize `θ` to `θ' := max (64 / 113 : ℝ) ((θ + 17 / 30) / 2)` (`so θ ≤ θ'`, `64 / 113 ≤ θ' < 17 / 30`, and for `1 ≤ X`,
     `(K : ℝ) ≤ (X : ℝ) ^ θ ≤ (X : ℝ) ^ θ'`)!
   - Let `η : ℝ := 17 / 30 - θ'` (`0 < η ≤ 1 / 3390`).
   - Exact Gate-0 verified linear exponent schedule (`0 / 3,997` violations):
     * `j := 1 / 15 - (3 / 4) * η` (`> 1 / 16 > 0`), `J := Nat.floor ((X : ℝ) ^ j)`
     * `v := 2 / 15 - (3 / 2) * η` (`> 1 / 8 > 0`), `V_cut := Nat.floor ((X : ℝ) ^ v)` (`Q := V_cut`)
     * `K_lo := Nat.floor ((X : ℝ) ^ (2 / 5 : ℝ))` (`2 / 5 < 1 / 2 - η / 20`)
     * `ε_div := η / 40` (`apply T192.1 at ε_div > 0` so even crude `(m : ℝ) ^ ε_div ≤ (X : ℝ) ^ ε_div` gives `4 * ε_div = η / 10`!)
     * `ε_log := η / 120` (`1 + Real.log x ≤ (1 / ε_log) * x ^ ε_log` via `Real.log_rpow` + `Real.log_le_sub_one_of_pos`,
       giving `L1 ^ 6 ≤ (1 / ε_log) ^ 6 * X ^ (η / 20)`!)
     * `β_band := 1 / 2 - η / 10`, and final exponent **`β := 1 / 2 - η / 20 ∈ (0, 1 / 2)`**!
   - Mirror `UnconditionalChiFourSawtoothAndSplitGateways.lean` lines `200–2750` verbatim (using `Y = h * X` in `T192.2`
     and `Y = h * (X / 4)` with `w₁, w₃` split in `T192.3`!).

3. **`T192.4` (`exists_unconditional_mod_four_split_odd_lt_seventeen_thirtieths_arbitrary_eps_gateways`)**:
   - Given `1 / 2 < θ < 17 / 30` and `0 < ε` (`normalize ε' := min ε (1 / 10)` so `0 < ε' ≤ ε`):
   - Set **`θ' := (θ + 17 / 30) / 2`** (`so 1 / 2 < θ < θ' < 17 / 30`!)!
   - Why `θ'`? Because for large `p = nthPrime n`, **`(p : ℝ) ^ θ ≤ ((p / 2 : ℕ) : ℝ) ^ θ'`** (`since θ' - θ > 0` absorbs the factor `2 ^ θ'`!)!
     That lets you mirror `ModFourSplitOddChebyshevGateway.lean` lines `850–1955` (`eliminating 100% of even d via G₁ - G₂` at `K₁ := Nat.floor ((p : ℝ) ^ θ)` and `D₁ := p / K₁`):
     * Untwisted odd Chebyshev sum `A_odd`: on `¬ AndricaAt n`, `A_full ≥ (1 - ε' / 4) * H` (`from T192.2 at α_shift = 0` + `T107`/`T162.4` pattern at `θ'`),
       even-`d` half-interval Chebyshev sum `G₂(n) ≤ (ε' / 4) * H` (`from T192.2 at θ'` since `K₁ ≤ (p / 2) ^ θ'`!), and `psi - psiOdd` error
       `∑_{d ≤ D₁} log(U_n / d) ≤ D₁ * log U_n ≍ p ^ (1 - θ) * log p ≤ (ε' / 4) * H` (`since θ > 1 / 2 ⟹ 1 - θ < 1 / 2`!), giving **`A_odd > (1 - 3 * ε' / 4) * H`**!
     * `χ_{-4}`-twisted odd Chebyshev sum `B_chi`: by `chiFourReal_truncated_hyperbola_counterexampleInterval` (`T164.3` at `K := K₁`) +
       `abs_sum_counterexampleInterval_chiFourReal_mul_log_le` (`T164.2`) + **`T192.3`** (`at α_shift = 1 / 4` and `3 / 4`, just like `T172.2` lines `2800–2892`!),
       **`|B_chi| ≤ (ε' / 4) * H`** (`noting U_n / K₁ - D₁ ∈ {0, 1}` contributes `≤ (H / p ^ (1 - θ)) * log U_n = O(p ^ (θ - 1/2)?` WAIT: check lines `1786–1837` of `ModFourSplitOddChebyshevGateway.lean`! For `dstar = D₁ + 1 > p / K₁ ≥ p ^ (1 - θ)`, the number of `k ∈ (max K₁ (p / dstar), U / dstar]` is `(U / dstar - max K₁ (p / dstar)) ≤ H / dstar ≤ H / p ^ (1 - θ)`, times `log U_n`, which is **`O(H * log p / p ^ (1 - θ)) = o(H)`** since `1 - θ > 13 / 30 > 0`!!)!
     * Combine `S₁ = (A_odd + B_chi) / 2 > (1 / 2 - ε' / 2) * H ≥ (1 / 2 - ε) * H` and `S₃ = (A_odd - B_chi) / 2 > (1 / 2 - ε' / 2) * H ≥ (1 / 2 - ε) * H`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T192.1 (General Sub-Polynomial Divisor Multiplicity Bound `O_ε(m^ε)`)**:
For every `0 < ε`, there exists `C₀ ≥ 1` such that `(m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ ε` for all `1 ≤ m`. -/
theorem card_divisors_le_const_mul_rpow_of_pos_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ m : ℕ, 1 ≤ m →
      (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ ε :=
  card_divisors_le_const_mul_rpow_of_pos hε

/-- **T192.2 (Optimal `1`-Step Weyl `∀ θ < 17 / 30` Shifted Untwisted Von Mangoldt Sawtooth Bound)**:
For every `θ < 17 / 30`, there exist `0 < β < 1 / 2` and `C > 0` bounding the phase-shifted von Mangoldt
sawtooth sum up to `K ≤ X ^ θ` by `C * X ^ β` uniformly across `α_shift : ℝ`. -/
theorem exists_abs_sum_vonMangoldt_shifted_fract_lt_seventeen_thirtieths {θ : ℝ}
    (hθ : θ < 17 / 30) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧ ∀ (X K : ℕ) (α_shift : ℝ),
      1 ≤ X → (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k *
            (Int.fract ((X : ℝ) / (k : ℝ) + α_shift) - 1 / 2)| ≤
          C * (X : ℝ) ^ β :=
  exists_abs_sum_vonMangoldt_fract_lt_seventeen_thirtieths hθ

/-- **T192.3 (Optimal `1`-Step Weyl `∀ θ < 17 / 30` Shifted `χ_{-4}`-Twisted Von Mangoldt Sawtooth Bound)**:
For every `θ < 17 / 30`, there exist `0 < β < 1 / 2` and `C > 0` bounding the `χ_{-4}`-twisted shifted
von Mangoldt sawtooth sum up to `K ≤ X ^ θ` by `C * X ^ β` uniformly across `α_shift : ℝ`. -/
theorem exists_abs_sum_chiFour_vonMangoldt_shifted_fract_lt_seventeen_thirtieths {θ : ℝ}
    (hθ : θ < 17 / 30) :
    ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < C ∧ ∀ (X K : ℕ) (α_shift : ℝ),
      1 ≤ X → (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + α_shift) - 1 / 2)| ≤
          C * (X : ℝ) ^ β :=
  exists_abs_sum_chiFour_vonMangoldt_fract_lt_seventeen_thirtieths hθ

private lemma psi_Ioc_sub_t192 {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) := by
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
  have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
  rw [hsdiff] at h
  rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
  linarith

private lemma psiChiFour_Ioc_sub_t192 {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, chiFourReal k * ArithmeticFunction.vonMangoldt k) =
      psiChiFour (b : ℝ) - psiChiFour (a : ℝ) := by
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
  have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := fun k ↦ chiFourReal k * ArithmeticFunction.vonMangoldt k)
  rw [hsdiff] at h
  rw [psiChiFour, psiChiFour, Nat.floor_natCast, Nat.floor_natCast]
  linarith

private lemma period_four_diff_rewrite_t192 (X k : ℕ) (hk : 1 ≤ k) :
    ((((X / k + 3) / 4 : ℕ) : ℝ) - (((X / k + 1) / 4 : ℕ) : ℝ)) =
      1 / 2 -
        (Int.fract (((X : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2) +
        (Int.fract (((X : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2) := by
  have nat_div_eq : ∀ A B : ℕ, 0 < B →
      ((A / B : ℕ) : ℝ) = (A : ℝ) / (B : ℝ) - Int.fract ((A : ℝ) / (B : ℝ)) := by
    intro A B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    rw [Int.fract_div_natCast_eq_div_natCast_mod]
    have hdmR : (B : ℝ) * ((A / B : ℕ) : ℝ) + ((A % B : ℕ) : ℝ) = (A : ℝ) := by
      exact_mod_cast Nat.div_add_mod A B
    field_simp [hB_pos.ne']
    linarith only [hdmR]
  have hdiv3 := chiFourReal_mul_and_period_four_sum.2.2 X k 3 hk
  have hdiv1 := chiFourReal_mul_and_period_four_sum.2.2 X k 1 hk
  rw [hdiv3, hdiv1, nat_div_eq (X + 3 * k) (4 * k) (by omega),
    nat_div_eq (X + 1 * k) (4 * k) (by omega)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have harg3 : ((X + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) = ((X : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ) := by
    push_cast; field_simp [hk_pos.ne']
  have harg1 : ((X + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) = ((X : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ) := by
    push_cast; field_simp [hk_pos.ne']
  rw [harg3, harg1]
  ring

private lemma psi_U_sub_p_le_four_log_sq_of_not_andricaAt_t192 {n : ℕ}
    (hp16 : (16 : ℝ) ≤ (nthPrime n : ℝ)) (hnot : ¬ AndricaAt n) :
    Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ) ≤
      4 * (Real.log (8 * (nthPrime n : ℝ))) ^ 2 := by
  set p := nthPrime n
  set U := counterexampleUpper n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge4 : 4 ≤ Real.sqrt (p : ℝ) := by
    have : (4 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp16]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt this
  set η : ℝ := 1 / Real.sqrt (p : ℝ)
  have hη0 : 0 < η := one_div_pos.mpr hsqrt_pos
  have hη_le : η ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsqrt_ge4
  have hmul_sq_eq : (p : ℝ) * (1 + η) ^ 2 = (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    dsimp only [η]
    calc (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ)) ^ 2
        = (Real.sqrt (p : ℝ)) ^ 2 * (1 + 1 / Real.sqrt (p : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hp_pos.le]
      _ = (Real.sqrt (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ))) ^ 2 := by ring
      _ = (Real.sqrt (p : ℝ) + 1) ^ 2 := by
            rw [mul_add, mul_one, mul_one_div_cancel hsqrt_pos.ne']
  have hno_primes : ∀ q : ℕ, q.Prime →
      ¬((p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (p : ℝ) * (1 + η) ^ 2) := by
    intro q hq ⟨hpq, hq_le⟩
    rw [hmul_sq_eq] at hq_le
    have hpq_nat : p < q := Nat.cast_lt.mp hpq
    have hq_le_U : q ≤ U := Nat.le_floor hq_le
    have hq_mem : q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      exact ⟨hpq_nat, hq_le_U⟩
    exact not_prime_of_mem_counterexampleInterval hnot hq_mem hq
  have hpsi_bd := psi_sub_psi_le_of_primeFree_mul_sq (by linarith only [hp16]) hη0 hη_le hno_primes
  have hU_le_mul_sq : (U : ℝ) ≤ (p : ℝ) * (1 + η) ^ 2 := by
    rw [hmul_sq_eq]
    exact Nat.floor_le (by positivity)
  have hmono : Chebyshev.psi (U : ℝ) ≤ Chebyshev.psi ((p : ℝ) * (1 + η) ^ 2) :=
    Chebyshev.psi_mono hU_le_mul_sq
  have hη_sqrt : η * Real.sqrt (p : ℝ) = 1 := by
    dsimp only [η]
    exact one_div_mul_cancel hsqrt_pos.ne'
  have h2u_le : 2 * (p : ℝ) * (1 + η) ^ 2 ≤ 8 * (p : ℝ) := by
    rw [mul_assoc, hmul_sq_eq]
    have h1_le_sqrt : 1 ≤ Real.sqrt (p : ℝ) := by linarith only [hsqrt_ge4]
    have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
      gcongr
      linarith only [h1_le_sqrt]
    rw [mul_pow, Real.sq_sqrt hp_pos.le] at hsq
    linarith only [hsq]
  have h2u_pos : 0 < 2 * (p : ℝ) * (1 + η) ^ 2 := by positivity
  have h2u_ge1 : 1 ≤ 2 * (p : ℝ) * (1 + η) ^ 2 := by
    have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith only [hη0]
    nlinarith only [hp16, h1]
  have hlog_le : Real.log (2 * (p : ℝ) * (1 + η) ^ 2) ≤ Real.log (8 * (p : ℝ)) :=
    Real.log_le_log h2u_pos h2u_le
  have hlog_sq_le : (Real.log (2 * (p : ℝ) * (1 + η) ^ 2)) ^ 2 ≤ (Real.log (8 * (p : ℝ))) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (2 * (p : ℝ) * (1 + η) ^ 2) := Real.log_nonneg h2u_ge1
    gcongr
  rw [hη_sqrt] at hpsi_bd
  linarith only [hmono, hpsi_bd, hlog_sq_le]

private lemma four_log_eight_mul_sq_le_512_rpow_t192 {p : ℝ} (hp16 : 16 ≤ p) :
    4 * (Real.log (8 * p)) ^ 2 ≤ 512 * p ^ (1 / 4 : ℝ) := by
  have hp_pos : 0 < p := by linarith only [hp16]
  have h8p_pos : 0 < 8 * p := by positivity
  have h8p18_pos : 0 < (8 * p) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos h8p_pos _
  have hlog_le : Real.log (8 * p) ≤ 8 * (8 * p) ^ (1 / 8 : ℝ) := by
    have hA : Real.log (8 * p) = 8 * Real.log ((8 * p) ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow h8p_pos]; ring
    have hB := Real.log_le_sub_one_of_pos h8p18_pos
    linarith only [hA, hB]
  have hlog_nn : 0 ≤ Real.log (8 * p) := Real.log_nonneg (by linarith only [hp16])
  have hsq1 : (Real.log (8 * p)) ^ 2 ≤ (8 * (8 * p) ^ (1 / 8 : ℝ)) ^ 2 := by
    gcongr
  have hsq2 : (8 * (8 * p) ^ (1 / 8 : ℝ)) ^ 2 = 64 * (8 * p) ^ (1 / 4 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((8 * p) ^ (1 / 8 : ℝ)) 2,
      ← Real.rpow_mul h8p_pos.le]
    norm_num
  have h8_14 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h1 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  have h8p14 : (8 * p) ^ (1 / 4 : ℝ) ≤ 2 * p ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hp_pos.le]
    exact mul_le_mul_of_nonneg_right h8_14 (Real.rpow_nonneg hp_pos.le _)
  linarith only [hsq1, hsq2, h8p14]

private lemma abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t192
    {θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    {L U K a : ℕ} (ha1 : 1 ≤ a)
    (hL_ge1 : 1 ≤ L) (hLU : L ≤ U) (hU_le : U ≤ 2 * L)
    (hK_pos : 0 < K) (hH_lt_K : U - L < K) (ha_le_LK : a ≤ L / K)
    {C_H : ℝ} (hC_H_ge1 : 1 ≤ C_H) (hH_le : ((U - L : ℕ) : ℝ) ≤ C_H * Real.sqrt (L : ℝ))
    (hK_le_rpow : (K : ℝ) ≤ (L : ℝ) ^ θ) :
    |(∑ d ∈ Finset.Icc a (U / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) -
          ((U - L : ℕ) : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc a (L / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))))| ≤
      (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - (1 - θ) / 2 : ℝ) := by
  have _ := ha1
  have _ := ha_le_LK
  set H := U - L
  set η : ℝ := (1 - θ) / 2
  have hη_eq : η = (1 - θ) / 2 := rfl
  have hη_pos : 0 < η := by linarith only [hθ_hi, hη_eq]
  have hη_lt : η < 1 / 4 := by linarith only [hθ_lo, hη_eq]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1_le : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hL_div_le_U_div : L / K ≤ U / K := Nat.div_le_div_right hLU
  have hU_div_le : U / K ≤ L / K + 1 := by
    have hL_lt : L < K * (L / K + 1) := Nat.lt_mul_div_succ L hK_pos
    have hU_lt : U < (L / K + 2) * K := by
      have hULK : U < L + K := by omega
      nlinarith only [hL_lt, hULK]
    have hdiv_lt : U / K < L / K + 2 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hU_lt
    omega
  have hcongr :
      (∑ d ∈ Finset.Icc a (L / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) =
      (∑ d ∈ Finset.Icc a (L / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hK_le_Ld : K ≤ L / d := by
      have hdK : d * K ≤ L := (Nat.le_div_iff_mul_le hK_pos).mp hd.2
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith only [hdK])
    rw [max_eq_right hK_le_Ld]
    exact psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff (by omega : 1 ≤ d) hLU
  have hsplit : U / K = L / K ∨ U / K = L / K + 1 := by omega
  rcases hsplit with heq | hsucc
  · rw [heq, hcongr, sub_self, abs_zero]
    positivity
  · set dstar := L / K + 1
    have hIcc_eq : Finset.Icc a (U / K) = insert dstar (Finset.Icc a (L / K)) := by
      rw [hsucc]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdstar_not_mem : dstar ∉ Finset.Icc a (L / K) := by
      simp only [Finset.mem_Icc, dstar]
      omega
    rw [hIcc_eq, Finset.sum_insert hdstar_not_mem, hcongr, add_sub_cancel_right]
    set M := max K (L / dstar)
    have hdstar_pos : 0 < dstar := Nat.succ_pos (L / K)
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith only [h1])
    have hL_le_Ud : L / dstar ≤ U / dstar := Nat.div_le_div_right hLU
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hL_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (L / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub_t192 hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hlog_U : Real.log (U : ℝ) ≤ (2 / η) * (L : ℝ) ^ η := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU_le_R : (U : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hU_le
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (L : ℝ)) := Real.log_le_log hU_pos hU_le_R
      have h2 : Real.log (2 * (L : ℝ)) = (1 / η) * Real.log ((2 * (L : ℝ)) ^ η) := by
        rw [Real.log_rpow (by positivity)]
        field_simp [hη_pos.ne']
      have h3 : Real.log ((2 * (L : ℝ)) ^ η) ≤ (2 * (L : ℝ)) ^ η :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (L : ℝ)) ^ η = (2 : ℝ) ^ η * (L : ℝ) ^ η :=
        Real.mul_rpow (by norm_num) hL_pos.le
      have h5 : (2 : ℝ) ^ η ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hη_lt] : η ≤ 1)
      have h6 : (1 / η) * ((2 * (L : ℝ)) ^ η) ≤ (2 / η) * (L : ℝ) ^ η := by
        rw [h4]
        have hLη_nn : 0 ≤ (L : ℝ) ^ η := Real.rpow_nonneg hL_pos.le η
        have h1η_nn : 0 ≤ 1 / η := by positivity
        calc (1 / η) * ((2 : ℝ) ^ η * (L : ℝ) ^ η)
            ≤ (1 / η) * (2 * (L : ℝ) ^ η) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hLη_nn) h1η_nn
          _ = (2 / η) * (L : ℝ) ^ η := by ring
      have h1η_nn : 0 ≤ 1 / η := by positivity
      linarith only [h1, h2, h6, mul_le_mul_of_nonneg_left h3 h1η_nn]
    have hdstar_ge : (L : ℝ) ^ (1 - θ : ℝ) ≤ (dstar : ℝ) := by
      have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
      have hL_lt_Kd_R : (L : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hL_lt_Kd
      have h1 : (L : ℝ) / (K : ℝ) < (dstar : ℝ) :=
        (div_lt_iff₀ hK_pos_R).mpr (by linarith only [hL_lt_Kd_R])
      have h2 : (L : ℝ) ^ (1 - θ : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
        have ha : (L : ℝ) / (L : ℝ) ^ θ ≤ (L : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hK_pos_R hK_le_rpow
        have hb : (L : ℝ) / (L : ℝ) ^ θ = (L : ℝ) ^ (1 - θ : ℝ) := by
          rw [show (L : ℝ) / (L : ℝ) ^ θ =
              (L : ℝ) ^ (1 : ℝ) / (L : ℝ) ^ θ by rw [Real.rpow_one],
            ← Real.rpow_sub hL_pos]
        linarith only [ha, hb]
      linarith only [h1, h2]
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ) := by
      have hL_exp_pos : (0 : ℝ) < (L : ℝ) ^ (1 - θ : ℝ) := Real.rpow_pos_of_pos hL_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (C_H * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (1 - θ : ℝ) :=
        div_le_div₀ (by positivity) hH_le hL_exp_pos hdstar_ge
      have h2 : (C_H * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (1 - θ : ℝ) =
          C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hL_pos]
        congr 2
        ring
      linarith only [h1, h2]
    have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
      have hmul_le : (U / dstar - K) * dstar ≤ H := by
        have h1 : (U / dstar - K) * dstar = (U / dstar) * dstar - K * dstar :=
          Nat.sub_mul (U / dstar) K dstar
        have h2 : (U / dstar) * dstar ≤ U := Nat.div_mul_le_self U dstar
        have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
        omega
      have hsub_le : U / dstar - M ≤ U / dstar - K := Nat.sub_le_sub_left hK_le_M _
      have hmul_le_R : ((U / dstar - M : ℕ) : ℝ) * (dstar : ℝ) ≤ (H : ℝ) := by
        have h_nat : (U / dstar - M) * dstar ≤ H :=
          le_trans (Nat.mul_le_mul_right dstar hsub_le) hmul_le
        exact_mod_cast h_nat
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      exact (le_div_iff₀ hdstar_pos_R).mpr hmul_le_R
    have hcoef_eq : (4 * C_H / (1 - θ)) = (2 * C_H) / η := by
      dsimp only [η]
      field_simp [(by linarith only [hθ_hi] : (1 - θ : ℝ) ≠ 0)]
      ring
    have hexp_eq : (θ - 1 / 2 : ℝ) + η = 1 / 2 - η := by
      dsimp only [η]
      ring
    have hpsi_le : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) ≤
        (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) := by
      rw [hpsi_eq]
      have hsum_le :
          (∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k) ≤
            ∑ _k ∈ Finset.Ioc M (U / dstar), Real.log (U : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ioc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le_U : (k : ℝ) ≤ (U : ℝ) := by
          have : k ≤ U := le_trans hk.2 (Nat.div_le_self U dstar)
          exact_mod_cast this
        exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hk_pos hk_le_U)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_le
      have h1 : ((U / dstar - M : ℕ) : ℝ) * Real.log (U : ℝ) ≤
          (C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ)) * ((2 / η) * (L : ℝ) ^ η) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have h2 : (C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ)) * ((2 / η) * (L : ℝ) ^ η) =
          (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) := by
        rw [hcoef_eq, ← hexp_eq, Real.rpow_add hL_pos]
        ring
      linarith only [hsum_le, h1, h2]
    have hpow_le : (L : ℝ) ^ (θ - 1 / 2 : ℝ) ≤ (L : ℝ) ^ (1 / 2 - η : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1_le (by linarith only [hθ_hi, hη_eq])
    have hC_H_le : C_H ≤ 4 * C_H / (1 - θ) := by
      have h4_le : 1 ≤ 4 / (1 - θ) := by
        rw [one_le_div (by linarith only [hθ_hi])]
        linarith only [hθ_lo, hθ_hi]
      calc C_H = C_H * 1 := (mul_one C_H).symm
        _ ≤ C_H * (4 / (1 - θ)) := mul_le_mul_of_nonneg_left h4_le (by positivity)
        _ = 4 * C_H / (1 - θ) := by ring
    have hH_div_le : (H : ℝ) / (dstar : ℝ) ≤ (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) :=
      hH_div_dstar.trans (mul_le_mul hC_H_le hpow_le (by positivity) (by positivity))
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith only [hpsi_nonneg, hpsi_le, hH_div_le, hH_div_nonneg]

private lemma exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K_general_t192
    {α θ β : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    (hα_lt_θ : α < θ)
    (hrpow_slack : ∀ {p g : ℕ}, 1 ≤ g → g ≤ 210 → 210 * 211 ≤ p →
      (211 : ℝ) ^ θ ≤ (p : ℝ) ^ (θ - α) →
      (p : ℝ) ^ α ≤ ((p / g : ℕ) : ℝ) ^ θ)
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ β)
    {g : ℕ} (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ K : ℕ,
      (1 / 3 : ℝ) * ((nthPrime n : ℝ) ^ α) ≤ (K : ℝ) →
      (K : ℝ) ≤ ((nthPrime n : ℝ) ^ α) →
      |∑ e ∈ Finset.Icc 1 ((nthPrime n / K) / g),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
        ε * (andricaSpan n : ℝ) := by
  obtain ⟨C, _hC_pos, hC⟩ := hsingle
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (ε / 24 : ℝ) (by positivity)
  obtain ⟨D_m, hD_m⟩ := hmert_tend
  set D₀ : ℕ := max D_m (max 16 (Nat.ceil (24 / ε) + 2))
  have hMert_abs : ∀ K' D' : ℕ, D₀ ≤ K' → D₀ ≤ D' →
      |(∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 1 D', (1 : ℝ) / (d : ℝ)) -
        (Real.log (K' : ℝ) + Real.log (D' : ℝ))| ≤ ε / 12 := by
    intro K' D' hK' hD'
    have hK'_ge_Dm : D_m ≤ K' := le_trans (le_max_left _ _) hK'
    have hD'_ge_ceil : Nat.ceil (24 / ε) + 2 ≤ D' :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD'
    have hD'_ge1 : 1 ≤ D' := by omega
    have h1 := hD_m K' hK'_ge_Dm
    rw [Real.dist_eq] at h1
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD'_ge1
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
    have hceil_le : (24 / ε : ℝ) ≤ (D' : ℝ) := by
      have h24 : (24 / ε : ℝ) ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
      have hD'_cast : ((Nat.ceil (24 / ε) : ℕ) : ℝ) ≤ (D' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (24 / ε) ≤ D')
      linarith only [h24, hD'_cast]
    have hinv_le : 1 / (D' : ℝ) ≤ ε / 24 := by
      have h24_eq : 1 / (ε / 24) = 24 / ε := by ring
      exact (one_div_le hD'_pos (by positivity)).mpr (by linarith only [hceil_le, h24_eq])
    have h1' := abs_lt.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hinv_le]
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_slack_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (θ - α))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_lt_θ])).comp hp_atTop
  have hp_α_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ α)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_lo])).comp hp_atTop
  have hp_1mα_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 - α))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_hi])).comp hp_atTop
  have hp_αmhalf_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (α - 1 / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_lo])).comp hp_atTop
  have hp_θ_half_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ ((1 - θ) / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_hi])).comp hp_atTop
  have hp_3_8_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 8 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hp_atTop
  have hp_err_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 2 - β))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hβ_lt])).comp hp_atTop
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (nthPrime n : ℝ))
      Filter.atTop Filter.atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      ((210 * 211 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (211 : ℝ) ^ θ ≤ (nthPrime n : ℝ) ^ (θ - α) ∧
      3 * (D₀ : ℝ) ≤ (nthPrime n : ℝ) ^ α ∧
      211 * ((D₀ : ℝ) + 1) ≤ (nthPrime n : ℝ) ^ (1 - α)) ∧
      ((100 : ℝ) ≤ (nthPrime n : ℝ) ^ (α - 1 / 2) ∧
      (400 : ℝ) / (ε * (1 - θ)) * (211 : ℝ) ≤ (nthPrime n : ℝ) ^ ((1 - θ) / 2) ∧
      32 / ε + 12 / ε ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) ∧
      12 * C / ε ≤ (nthPrime n : ℝ) ^ (1 / 2 - β) ∧
      8500 / ε + 25 ≤ Real.sqrt (nthPrime n : ℝ)) :=
    ((hp_atTop.eventually_ge_atTop (210 * 211)).and
      ((hp_slack_atTop.eventually_ge_atTop ((211 : ℝ) ^ θ)).and
        ((hp_α_atTop.eventually_ge_atTop (3 * (D₀ : ℝ))).and
          (hp_1mα_atTop.eventually_ge_atTop (211 * ((D₀ : ℝ) + 1)))))).and
      ((hp_αmhalf_atTop.eventually_ge_atTop 100).and
        ((hp_θ_half_atTop.eventually_ge_atTop ((400 : ℝ) / (ε * (1 - θ)) * 211)).and
          ((hp_3_8_atTop.eventually_ge_atTop (32 / ε + 12 / ε)).and
            ((hp_err_atTop.eventually_ge_atTop (12 * C / ε)).and
              (hsqrt_atTop.eventually_ge_atTop (8500 / ε + 25))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn K hK_lo hK_hi ↦ ?_⟩
  rcases hN₀ n hn with ⟨⟨hp_210_211, hp_slack, hp_α, hp_1mα⟩,
    ⟨hp_αmhalf, hp_θ_half, hp_3_8, hp_err, hsqrt_ge⟩⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set D := p / K
  set L_g := p / g
  set U_g := U / g
  set H_g := U_g - L_g
  set E_g := L_g / K
  set D_g' := U_g / K
  have hEg_eq : D / g = E_g := by
    dsimp only [D, E_g, L_g]
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hEg_eq]
  have hp_nat_210_211 : 210 * 211 ≤ p := by exact_mod_cast hp_210_211
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hg_pos : 0 < g := by omega
  have hLg_ge_211 : 211 ≤ L_g :=
    (Nat.le_div_iff_mul_le hg_pos).mpr (by nlinarith only [hp_nat_210_211, hg_hi])
  have hLg_ge1 : 1 ≤ L_g := by omega
  have hLg_pos : (0 : ℝ) < (L_g : ℝ) := by exact_mod_cast (by omega : 0 < L_g)
  have hLg_le_p : L_g ≤ p := Nat.div_le_self p g
  have hLg_le_p_R : (L_g : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLg_le_p
  have hp_le_211_Lg_nat : p ≤ 211 * L_g := by
    have hp_lt : p < g * (L_g + 1) := Nat.lt_mul_div_succ p hg_pos
    nlinarith only [hp_lt, hg_hi, hLg_ge_211]
  have hp_le_211_Lg : (p : ℝ) ≤ 211 * (L_g : ℝ) := by exact_mod_cast hp_le_211_Lg_nat
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hLg_le_Ug : L_g ≤ U_g := Nat.div_le_div_right hp_le_U
  have hUg_eq : U_g = L_g + H_g := by omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_bounds.1, Real.sqrt_pos.mpr hp_pos]
  have h25_sqrt : 25 ≤ Real.sqrt (p : ℝ) := by
    linarith only [hsqrt_ge, show (0 : ℝ) < 8500 / ε by positivity]
  have hH_ge_20 : (20 : ℝ) ≤ (H : ℝ) := by linarith only [hH_bounds.1, h25_sqrt]
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by linarith only [hH_bounds.2, h25_sqrt]
  have hHg_diff : |(H_g : ℝ) - (H : ℝ) / (g : ℝ)| ≤ 1 := by
    have hg_pos_R : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hp_div : g * L_g ≤ p ∧ p < g * L_g + g :=
      ⟨Nat.mul_div_le p g, Nat.lt_mul_div_succ p hg_pos⟩
    have hU_div : g * U_g ≤ U ∧ U < g * U_g + g :=
      ⟨Nat.mul_div_le U g, Nat.lt_mul_div_succ U hg_pos⟩
    have hg_Hg : g * H_g = g * U_g - g * L_g := Nat.mul_sub g U_g L_g
    have hg_le : g * L_g ≤ g * U_g := Nat.mul_le_mul_left g hLg_le_Ug
    have hnat1 : H ≤ g * H_g + g := by omega
    have hnat2 : g * H_g ≤ H + g := by omega
    have hR1 : (H : ℝ) ≤ (g : ℝ) * (H_g : ℝ) + (g : ℝ) := by exact_mod_cast hnat1
    have hR2 : (g : ℝ) * (H_g : ℝ) ≤ (H : ℝ) + (g : ℝ) := by exact_mod_cast hnat2
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add]
      have hdiv : (H : ℝ) / (g : ℝ) ≤ (H_g : ℝ) + 1 :=
        (div_le_iff₀ hg_pos_R).mpr (by linarith only [hR1])
      linarith only [hdiv]
    · rw [sub_le_iff_le_add]
      have hdiv1 : (H_g : ℝ) ≤ ((H : ℝ) + (g : ℝ)) / (g : ℝ) :=
        (le_div_iff₀ hg_pos_R).mpr (by linarith only [hR2])
      have hdiv2 : ((H : ℝ) + (g : ℝ)) / (g : ℝ) = (H : ℝ) / (g : ℝ) + 1 := by
        field_simp [hg_pos_R.ne']
      linarith only [hdiv1, hdiv2]
  have hHg_le_H1 : H_g ≤ H + 1 := by
    have hR : (H_g : ℝ) ≤ (H : ℝ) / (g : ℝ) + 1 := by linarith only [(abs_le.mp hHg_diff).2]
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_lo
    have hdiv_le : (H : ℝ) / (g : ℝ) ≤ (H : ℝ) := div_le_self hH_pos.le hg_ge1
    have hR' : (H_g : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by push_cast; linarith only [hR, hdiv_le]
    exact Nat.cast_le.mp hR'
  have hHg_le_11_10_H : (H_g : ℝ) ≤ (11 / 10 : ℝ) * (H : ℝ) := by
    have hHg_R : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
    linarith only [hHg_R, hH_ge_20]
  have hK_ge_D0 : D₀ ≤ K := by
    have hR : (D₀ : ℝ) ≤ (K : ℝ) := by linarith only [hp_α, hK_lo]
    exact Nat.cast_le.mp hR
  have hK_pos : 0 < K := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpowLg : (K : ℝ) ≤ (L_g : ℝ) ^ θ :=
    hK_hi.trans (hrpow_slack hg_lo hg_hi hp_nat_210_211 hp_slack)
  have hK_le_rpowUg : (K : ℝ) ≤ (U_g : ℝ) ^ θ :=
    hK_le_rpowLg.trans (Real.rpow_le_rpow hLg_pos.le (by exact_mod_cast hLg_le_Ug) (by linarith only [hθ_lo]))
  have hEg_ge_D0 : D₀ ≤ E_g := by
    have h1 : ((p : ℝ) / 211) / (K : ℝ) ≤ (L_g : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hp_le_211_Lg]) hK_pos_R.le
    have h2 : (p : ℝ) ^ (1 - α) / 211 ≤ ((p : ℝ) / 211) / (K : ℝ) := by
      have ha : (p : ℝ) / (p : ℝ) ^ α ≤ (p : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_hi
      have hb : (p : ℝ) / (p : ℝ) ^ α = (p : ℝ) ^ (1 - α) := by
        rw [show (p : ℝ) / (p : ℝ) ^ α =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ α by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
      have hc : (p : ℝ) ^ (1 - α) / 211 ≤ ((p : ℝ) / (K : ℝ)) / 211 :=
        div_le_div_of_nonneg_right (by linarith only [ha, hb]) (by norm_num)
      linarith only [hc, show ((p : ℝ) / 211) / (K : ℝ) = ((p : ℝ) / (K : ℝ)) / 211 by ring]
    have h3 : (D₀ : ℝ) + 1 ≤ (L_g : ℝ) / (K : ℝ) := by linarith only [hp_1mα, h1, h2]
    have hLg_lt : L_g < K * (E_g + 1) := Nat.lt_mul_div_succ L_g hK_pos
    have hLg_lt_R : (L_g : ℝ) < (K : ℝ) * ((E_g : ℝ) + 1) := by exact_mod_cast hLg_lt
    have h4 : (L_g : ℝ) / (K : ℝ) < (E_g : ℝ) + 1 :=
      (div_lt_iff₀ hK_pos_R).mpr (by linarith only [hLg_lt_R])
    have hR : (D₀ : ℝ) < (E_g : ℝ) := by linarith only [h3, h4]
    exact (Nat.cast_lt.mp hR).le
  have hEg_ge1 : 1 ≤ E_g := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK_le_Lg : K ≤ L_g := by
    have hmul : K * 1 ≤ K * E_g := Nat.mul_le_mul_left K hEg_ge1
    rw [mul_one] at hmul
    exact hmul.trans (Nat.mul_div_le L_g K)
  have hEg_le_p : E_g ≤ p := le_trans (Nat.div_le_self L_g K) hLg_le_p
  have hDg'_ge_D0 : D₀ ≤ D_g' := le_trans hEg_ge_D0 (Nat.div_le_div_right hLg_le_Ug)
  have hDg'_pos : (0 : ℝ) < (D_g' : ℝ) := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < D_g')
  have hHg_lt_K : H_g < K := by
    have hp_α_eq : (p : ℝ) ^ α = (p : ℝ) ^ (α - 1 / 2) * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
      congr 1
      ring
    have h100_sqrt : 100 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ α := by
      rw [hp_α_eq]
      exact mul_le_mul_of_nonneg_right hp_αmhalf (Real.sqrt_nonneg _)
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hR : (H_g : ℝ) < (K : ℝ) := by
      linarith only [hHg_R, h25_sqrt, h100_sqrt, hK_lo]
    exact Nat.cast_lt.mp hR
  have hUg_le_2Lg : U_g ≤ 2 * L_g := by omega
  have hHg_le_46_sqrt : (H_g : ℝ) ≤ 46 * Real.sqrt (L_g : ℝ) := by
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 15 * Real.sqrt (L_g : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (211 * (L_g : ℝ)) := Real.sqrt_le_sqrt hp_le_211_Lg
      have h2 : Real.sqrt (211 * (L_g : ℝ)) = Real.sqrt 211 * Real.sqrt (L_g : ℝ) :=
        Real.sqrt_mul (by norm_num) (L_g : ℝ)
      have h3 : Real.sqrt 211 ≤ 15 := by
        have : (211 : ℝ) ≤ (15 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)] using Real.sqrt_le_sqrt this
      nlinarith only [h1, h2, h3, Real.sqrt_nonneg (L_g : ℝ)]
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hsqrt_Lg_ge1 : 1 ≤ Real.sqrt (L_g : ℝ) := by
      have : (1 : ℝ) ^ 2 ≤ (L_g : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_g)
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] using Real.sqrt_le_sqrt this
    linarith only [hHg_R, hsqrt_p_le, hsqrt_Lg_ge1]
  set S_orig := ∑ e ∈ Finset.Icc 1 E_g,
    (chebyshevPsiRemainder ((U : ℝ) / ((g * e : ℕ) : ℝ)) -
      chebyshevPsiRemainder ((p : ℝ) / ((g * e : ℕ) : ℝ)))
  set S_scaled := ∑ e ∈ Finset.Icc 1 E_g,
    (chebyshevPsiRemainder ((U_g : ℝ) / (e : ℝ)) -
      chebyshevPsiRemainder ((L_g : ℝ) / (e : ℝ)))
  have hbridge_abs : |S_orig - S_scaled| ≤ ∑ e ∈ Finset.Icc 1 E_g, (1 : ℝ) / (e : ℝ) := by
    dsimp only [S_orig, S_scaled]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
    rw [Finset.mem_Icc] at he
    have he_pos : 0 < e := by omega
    have he_pos_R : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hψU : Chebyshev.psi ((U : ℝ) / ((g * e : ℕ) : ℝ)) = Chebyshev.psi ((U_g : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [U_g]
      rw [← Nat.div_div_eq_div_mul]
    have hψp : Chebyshev.psi ((p : ℝ) / ((g * e : ℕ) : ℝ)) = Chebyshev.psi ((L_g : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [L_g]
      rw [← Nat.div_div_eq_div_mul]
    have hdiff_eq :
        (chebyshevPsiRemainder ((U : ℝ) / ((g * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / ((g * e : ℕ) : ℝ))) -
        (chebyshevPsiRemainder ((U_g : ℝ) / (e : ℝ)) -
          chebyshevPsiRemainder ((L_g : ℝ) / (e : ℝ))) =
        ((H_g : ℝ) - (H : ℝ) / (g : ℝ)) / (e : ℝ) := by
      unfold chebyshevPsiRemainder
      rw [hψU, hψp]
      have hUp_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      have hUg_R : (U_g : ℝ) = (L_g : ℝ) + (H_g : ℝ) := by exact_mod_cast hUg_eq
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      push_cast
      rw [hUp_R, hUg_R]
      field_simp [he_pos_R.ne', hg_ne]
      ring
    rw [hdiff_eq, abs_div, abs_of_pos he_pos_R]
    exact div_le_div_of_nonneg_right hHg_diff he_pos_R.le
  have hharm_le : (∑ e ∈ Finset.Icc 1 E_g, (1 : ℝ) / (e : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hEg_ge1
    have h1_upp := (abs_le.mp h1).2
    have hgamma_le2 : Real.eulerMascheroniConstant ≤ 2 := by
      have hg := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (le_refl 1)
      have hg_low := (abs_le.mp hg).1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one,
        sub_zero] at hg_low
      linarith only [hg_low]
    have hEg_pos_R : (0 : ℝ) < (E_g : ℝ) := by exact_mod_cast (by omega : 0 < E_g)
    have hinv_le1 : 1 / (E_g : ℝ) ≤ 1 := by
      rw [one_div_le hEg_pos_R (by positivity), one_div_one]
      exact_mod_cast hEg_ge1
    have hlog_Eg_le : Real.log (E_g : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hEg_pos_R (by exact_mod_cast hEg_le_p)
    have hlog_p_le : Real.log (p : ℝ) ≤ 8 * (p : ℝ) ^ (1 / 8 : ℝ) := by
      have hp8_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hA : Real.log (p : ℝ) = 8 * Real.log ((p : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [Real.log_rpow hp_pos]; ring
      have hB := Real.log_le_sub_one_of_pos hp8_pos
      linarith only [hA, hB]
    have hp18_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have h8_le : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hA : 32 / ε ≤ (p : ℝ) ^ (3 / 8 : ℝ) := by
        linarith only [hp_3_8, show (0 : ℝ) < 12 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (32 / ε) = 8 := by field_simp [hε.ne']; ring
      have hC' : 8 ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := by
        calc (8 : ℝ) = (ε / 4 : ℝ) * (32 / ε) := hB.symm
          _ ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
      have hD : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hC' hp18_pos.le
      have hE : ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) =
          (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
        norm_num
      linarith only [hD, hE]
    have h3_le : 3 ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hp38_le_sqrt : (p : ℝ) ^ (3 / 8 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      have hA : 12 / ε ≤ Real.sqrt (p : ℝ) := by
        linarith only [hp_3_8, hp38_le_sqrt, show (0 : ℝ) < 32 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (12 / ε) = 3 := by field_simp [hε.ne']; ring
      calc (3 : ℝ) = (ε / 4 : ℝ) * (12 / ε) := hB.symm
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
    have hH_mul : (ε / 4 : ℝ) * (2 * Real.sqrt (p : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity)
    linarith only [h1_upp, hgamma_le2, hinv_le1, hlog_Eg_le, hlog_p_le, h8_le, h3_le, hH_mul]
  set S_hyp := ∑ d ∈ Finset.Icc 1 D_g',
    ((Chebyshev.psi ((U_g / d : ℕ) : ℝ) -
        Chebyshev.psi ((max K (L_g / d) : ℕ) : ℝ)) -
      (H_g : ℝ) / (d : ℝ))
  have hboundary_abs : |S_hyp - S_scaled| ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t192
      hθ_lo hθ_hi (by omega : 1 ≤ 1)
      hLg_ge1 hLg_le_Ug hUg_le_2Lg hK_pos hHg_lt_K hEg_ge1 (by norm_num : (1 : ℝ) ≤ 46)
      hHg_le_46_sqrt hK_le_rpowLg
    have hLg_rpow_eq : (L_g : ℝ) ^ (1 / 2 - (1 - θ) / 2 : ℝ) =
        Real.sqrt (L_g : ℝ) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hLg_pos]
    have hsqrt_le : Real.sqrt (L_g : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hLg_le_p_R
    have hp_div_le : (p : ℝ) / 211 ≤ (L_g : ℝ) := by linarith only [hp_le_211_Lg]
    have hLg_η_ge : ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) ≤ (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_div_le (by linarith only [hθ_hi])
    have hp_η_div_eq : ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) =
        (p : ℝ) ^ ((1 - θ) / 2 : ℝ) / (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) :=
      Real.div_rpow hp_pos.le (by norm_num) _
    have h211_η_le : (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤ 211 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 211)
        (by linarith only [hθ_lo, hθ_hi] : (1 - θ) / 2 ≤ 1)
    have h211_η_pos : (0 : ℝ) < (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) := by positivity
    have hLg_η_pos : 0 < (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) := Real.rpow_pos_of_pos hLg_pos _
    have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_hi]
    have hC_div : (4 * 46 / (1 - θ)) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hLg_η_pos]
      have h184_le : 4 * (46 : ℝ) / (1 - θ) ≤ 200 / (1 - θ) :=
        div_le_div_of_nonneg_right (by norm_num) h1mθ_pos.le
      have h200_le : 200 / (1 - θ) ≤ (ε / 2) * (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) := by
        have ha : (400 / (ε * (1 - θ))) * (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤ (p : ℝ) ^ ((1 - θ) / 2 : ℝ) := by
          have hb : (400 / (ε * (1 - θ))) * (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤
              (400 / (ε * (1 - θ))) * 211 :=
            mul_le_mul_of_nonneg_left h211_η_le (by positivity)
          exact hb.trans hp_θ_half
        have hc : 400 / (ε * (1 - θ)) ≤ ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) := by
          rw [hp_η_div_eq, le_div_iff₀ h211_η_pos]
          exact ha
        calc 200 / (1 - θ)
            = (ε / 2) * (400 / (ε * (1 - θ))) := by
              field_simp [hε.ne', h1mθ_pos.ne']
              ring
          _ ≤ (ε / 2) * ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ ≤ (ε / 2) * (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hLg_η_ge (by positivity)
      linarith only [h184_le, h200_le]
    have h2 : (4 * 46 / (1 - θ)) * (L_g : ℝ) ^ (1 / 2 - (1 - θ) / 2 : ℝ) ≤
        (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hLg_rpow_eq, mul_div_assoc']
      calc ((4 * 46 / (1 - θ)) * Real.sqrt (L_g : ℝ)) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ)
          = ((4 * 46 / (1 - θ)) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ)) * Real.sqrt (L_g : ℝ) := by ring
        _ ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul hC_div hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h3 : (ε / 2 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 4)
      linarith only [this]
    exact h1.trans (h2.trans h3)
  have hhyp := sum_log_Ioc_asymmetric_hyperbola_psi hLg_ge1 hLg_le_Ug hK_pos
  set F_g := ∑ k ∈ Finset.Icc 2 K,
    ArithmeticFunction.vonMangoldt k *
      ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ))
  have hk_sum_eq :
      (∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ))) =
      (H_g : ℝ) * (∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - F_g := by
    have hterm : ∀ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ)) =
          (H_g : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            ArithmeticFunction.vonMangoldt k *
              ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hUg_dm : (k : ℝ) * ((U_g / k : ℕ) : ℝ) + ((U_g % k : ℕ) : ℝ) = (U_g : ℝ) := by
        exact_mod_cast Nat.div_add_mod U_g k
      have hLg_dm : (k : ℝ) * ((L_g / k : ℕ) : ℝ) + ((L_g % k : ℕ) : ℝ) = (L_g : ℝ) := by
        exact_mod_cast Nat.div_add_mod L_g k
      have hUgLg : (U_g : ℝ) - (L_g : ℝ) = (H_g : ℝ) := by exact_mod_cast (by omega : U_g - L_g = H_g)
      have hdiff : ((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ) =
          (H_g : ℝ) / (k : ℝ) - ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ)) := by
        field_simp [hk_ne]
        linarith only [hUg_dm, hLg_dm, hUgLg]
      rw [hdiff]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hS_hyp_eq :
      S_hyp =
        ((∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ)) +
        (H_g : ℝ) * (Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))) +
        F_g := by
    have hsplit_sum :
        S_hyp =
        (∑ d ∈ Finset.Icc 1 D_g',
          (Chebyshev.psi ((U_g / d : ℕ) : ℝ) - Chebyshev.psi ((max K (L_g / d) : ℕ) : ℝ))) -
        (H_g : ℝ) * (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)) := by
      dsimp only [S_hyp]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith only [hsplit_sum, hhyp, hk_sum_eq]
  have hlog_Ioc_abs :
      |(∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ)| ≤
        (ε / 8 : ℝ) * (H : ℝ) := by
    have hUg_pos : (0 : ℝ) < (U_g : ℝ) := by exact_mod_cast (by omega : 0 < U_g)
    have hsum_upp :
        (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) ≤ (H_g : ℝ) * Real.log (U_g : ℝ) := by
      have h1 : (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) ≤
          ∑ _m ∈ Finset.Ioc L_g U_g, Real.log (U_g : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact Real.log_le_log hm_pos (by exact_mod_cast hm.2)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
      exact h1
    have hsum_low :
        (H_g : ℝ) * Real.log (L_g : ℝ) ≤ (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) := by
      have h1 : (∑ _m ∈ Finset.Ioc L_g U_g, Real.log (L_g : ℝ)) ≤
          ∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        exact Real.log_le_log hLg_pos (by exact_mod_cast hm.1.le)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
      exact h1
    have hlog_diff : Real.log (U_g : ℝ) - Real.log (L_g : ℝ) ≤ (H_g : ℝ) / (L_g : ℝ) := by
      rw [← Real.log_div hUg_pos.ne' hLg_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hUg_pos hLg_pos)
      have hUg_R : (U_g : ℝ) - (L_g : ℝ) = (H_g : ℝ) := by exact_mod_cast (by omega : U_g - L_g = H_g)
      have h2 : (U_g : ℝ) / (L_g : ℝ) - 1 = (H_g : ℝ) / (L_g : ℝ) := by
        field_simp [hLg_pos.ne']
        linarith only [hUg_R]
      linarith only [h1, h2]
    have hHg_nn : (0 : ℝ) ≤ (H_g : ℝ) := Nat.cast_nonneg _
    have hprod_le : (H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ)) ≤ 2116 := by
      have hsq : (H_g : ℝ) ^ 2 ≤ 2116 * (L_g : ℝ) := by
        calc (H_g : ℝ) ^ 2 ≤ (46 * Real.sqrt (L_g : ℝ)) ^ 2 := by gcongr
          _ = 2116 * (Real.sqrt (L_g : ℝ)) ^ 2 := by ring
          _ = 2116 * (L_g : ℝ) := by rw [Real.sq_sqrt hLg_pos.le]
      calc (H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ))
          ≤ (H_g : ℝ) * ((H_g : ℝ) / (L_g : ℝ)) := mul_le_mul_of_nonneg_left hlog_diff hHg_nn
        _ = (H_g : ℝ) ^ 2 / (L_g : ℝ) := by ring
        _ ≤ (2116 * (L_g : ℝ)) / (L_g : ℝ) := div_le_div_of_nonneg_right hsq hLg_pos.le
        _ = 2116 := by field_simp [hLg_pos.ne']
    have h2116_le : (2116 : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
      have hA : 8500 / ε ≤ Real.sqrt (p : ℝ) := by linarith only [hsqrt_ge, show (0 : ℝ) < 25 by norm_num]
      have hB : 2116 ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        calc (2116 : ℝ) ≤ 2125 := by norm_num
          _ = (ε / 4 : ℝ) * (8500 / ε) := by field_simp [hε.ne']; ring
          _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
      have hC' : (ε / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
        have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 8)
        linarith only [this]
      linarith only [hB, hC']
    have h_low_sub : (H_g : ℝ) * Real.log (L_g : ℝ) - (H_g : ℝ) * Real.log (U_g : ℝ) =
        -((H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ))) := by ring
    rw [abs_le]
    constructor
    · linarith only [hsum_low, h_low_sub, hprod_le, h2116_le]
    · linarith only [hsum_upp, mul_nonneg hε.le hH_pos.le]
  have hlogUg_diff : |Real.log (U_g : ℝ) - (Real.log (K : ℝ) + Real.log (D_g' : ℝ))| ≤ ε / 24 := by
    have hUg_pos : (0 : ℝ) < (U_g : ℝ) := by exact_mod_cast (by omega : 0 < U_g)
    have hUg_ge : (K : ℝ) * (D_g' : ℝ) ≤ (U_g : ℝ) := by
      exact_mod_cast Nat.mul_div_le U_g K
    have hUg_lt : (U_g : ℝ) < (K : ℝ) * ((D_g' : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ U_g hK_pos
    have hlow : Real.log (K : ℝ) + Real.log (D_g' : ℝ) ≤ Real.log (U_g : ℝ) := by
      rw [← Real.log_mul hK_pos_R.ne' hDg'_pos.ne']
      exact Real.log_le_log (mul_pos hK_pos_R hDg'_pos) hUg_ge
    have h1 : Real.log (U_g : ℝ) ≤ Real.log ((K : ℝ) * ((D_g' : ℝ) + 1)) :=
      Real.log_le_log hUg_pos hUg_lt.le
    have h2 : Real.log ((K : ℝ) * ((D_g' : ℝ) + 1)) =
        Real.log (K : ℝ) + Real.log ((D_g' : ℝ) + 1) :=
      Real.log_mul hK_pos_R.ne' (by positivity)
    have h3 : Real.log ((D_g' : ℝ) + 1) - Real.log (D_g' : ℝ) ≤ 1 / (D_g' : ℝ) := by
      rw [← Real.log_div (by positivity) hDg'_pos.ne']
      have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (D_g' : ℝ) + 1) hDg'_pos)
      have hdiv : ((D_g' : ℝ) + 1) / (D_g' : ℝ) - 1 = 1 / (D_g' : ℝ) := by
        field_simp [hDg'_pos.ne']
        ring
      linarith only [hl, hdiv]
    have hD_g'_ge_ceil : Nat.ceil (24 / ε) + 2 ≤ D_g' :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDg'_ge_D0
    have hceil_le : (24 / ε : ℝ) ≤ (D_g' : ℝ) := by
      have h24 : (24 / ε : ℝ) ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
      have hDg'_cast : ((Nat.ceil (24 / ε) : ℕ) : ℝ) ≤ (D_g' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (24 / ε) ≤ D_g')
      linarith only [h24, hDg'_cast]
    have hinv_le : 1 / (D_g' : ℝ) ≤ ε / 24 :=
      (one_div_le hDg'_pos (by positivity)).mpr (by linarith only [hceil_le, show 1 / (ε / 24) = 24 / ε by ring])
    rw [abs_le]
    constructor <;> linarith only [hlow, h1, h2, h3, hinv_le, hε]
  have hmain_abs :
      |(H_g : ℝ) * (Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ))))| ≤
        (11 / 80 : ℝ) * ε * (H : ℝ) := by
    have hm := hMert_abs K D_g' hK_ge_D0 hDg'_ge_D0
    have hcoeff :
        |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))| ≤ ε / 8 := by
      rw [abs_le] at hlogUg_diff hm ⊢
      constructor <;> linarith only [hlogUg_diff.1, hlogUg_diff.2, hm.1, hm.2]
    have hHg_nn : (0 : ℝ) ≤ (H_g : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hHg_nn]
    calc (H_g : ℝ) * |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))|
        ≤ ((11 / 10 : ℝ) * (H : ℝ)) * (ε / 8) :=
          mul_le_mul hHg_le_11_10_H hcoeff (abs_nonneg _) (by positivity)
      _ = (11 / 80 : ℝ) * ε * (H : ℝ) := by ring
  have hFg_abs : |F_g| ≤ (ε / 8 : ℝ) * (H : ℝ) := by
    have heq :
        F_g =
          (∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
          (∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)) := by
      dsimp only [F_g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
      ring
    have hbd_U := hC U_g (by omega) K hK_le_rpowUg
    have hbd_L := hC L_g hLg_ge1 K hK_le_rpowLg
    have hUg_rpow : (U_g : ℝ) ^ β ≤ 2 * (p : ℝ) ^ β := by
      have h1 : (U_g : ℝ) ^ β ≤ (2 * (L_g : ℝ)) ^ β :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hUg_le_2Lg) hβ_pos.le
      have h2 : (2 * (L_g : ℝ)) ^ β = (2 : ℝ) ^ β * (L_g : ℝ) ^ β :=
        Real.mul_rpow (by norm_num) hLg_pos.le
      have h3 : (2 : ℝ) ^ β ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith only [hβ_lt] : β ≤ 1)
      have h4 : (L_g : ℝ) ^ β ≤ (p : ℝ) ^ β :=
        Real.rpow_le_rpow hLg_pos.le hLg_le_p_R hβ_pos.le
      calc (U_g : ℝ) ^ β
          ≤ (2 : ℝ) ^ β * (L_g : ℝ) ^ β := by linarith only [h1, h2]
        _ ≤ 2 * (p : ℝ) ^ β :=
            mul_le_mul h3 h4 (Real.rpow_nonneg hLg_pos.le _) (by norm_num)
    have hLg_rpow : (L_g : ℝ) ^ β ≤ (p : ℝ) ^ β :=
      Real.rpow_le_rpow hLg_pos.le hLg_le_p_R hβ_pos.le
    have hFg_le_3C : |F_g| ≤ 3 * C * (p : ℝ) ^ β := by
      rw [heq]
      calc |(∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
            (∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2))|
          ≤ |∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)| +
            |∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)| :=
            abs_sub _ _
        _ ≤ C * (U_g : ℝ) ^ β + C * (L_g : ℝ) ^ β :=
            add_le_add hbd_U hbd_L
        _ ≤ C * (2 * (p : ℝ) ^ β) + C * (p : ℝ) ^ β := by
            gcongr
        _ = 3 * C * (p : ℝ) ^ β := by ring
    have hp_rpow_eq : (p : ℝ) ^ β = Real.sqrt (p : ℝ) / (p : ℝ) ^ (1 / 2 - β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
      congr 1
      ring
    have hp_delta_pos : 0 < (p : ℝ) ^ (1 / 2 - β) := Real.rpow_pos_of_pos hp_pos _
    have h3C_div : 3 * C / (p : ℝ) ^ (1 / 2 - β) ≤ ε / 4 := by
      rw [div_le_iff₀ hp_delta_pos]
      calc 3 * C = (ε / 4) * (12 * C / ε) := by field_simp [hε.ne']; ring
        _ ≤ (ε / 4) * (p : ℝ) ^ (1 / 2 - β) := mul_le_mul_of_nonneg_left hp_err (by positivity)
    have hfinal1 : 3 * C * (p : ℝ) ^ β ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hp_rpow_eq, mul_div_assoc']
      calc (3 * C * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (1 / 2 - β)
          = (3 * C / (p : ℝ) ^ (1 / 2 - β)) * Real.sqrt (p : ℝ) := by ring
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right h3C_div (Real.sqrt_nonneg _)
    have hfinal2 : (ε / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 8)
      linarith only [this]
    exact hFg_le_3C.trans (hfinal1.trans hfinal2)
  have hS_hyp_abs : |S_hyp| ≤ (1 / 4 : ℝ) * ε * (H : ℝ) + (11 / 80 : ℝ) * ε * (H : ℝ) := by
    rw [hS_hyp_eq]
    have htri1 := abs_add_three
      ((∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ))
      ((H_g : ℝ) * (Real.log (U_g : ℝ) -
        ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))))
      F_g
    linarith only [htri1, hlog_Ioc_abs, hmain_abs, hFg_abs]
  have hS_orig_tri : |S_orig| ≤ |S_orig - S_scaled| + |S_hyp - S_scaled| + |S_hyp| := by
    have h1 : S_orig = (S_orig - S_scaled) - (S_hyp - S_scaled) + S_hyp := by ring
    calc |S_orig| = |(S_orig - S_scaled) - (S_hyp - S_scaled) + S_hyp| := by conv_lhs => rw [h1]
      _ ≤ |(S_orig - S_scaled) - (S_hyp - S_scaled)| + |S_hyp| := abs_add_le _ _
      _ ≤ (|S_orig - S_scaled| + |S_hyp - S_scaled|) + |S_hyp| := by
          gcongr; exact abs_sub _ _
      _ = |S_orig - S_scaled| + |S_hyp - S_scaled| + |S_hyp| := by ring
  have hεH_nn : 0 ≤ ε * (H : ℝ) := mul_nonneg hε.le hH_pos.le
  linarith only [hS_orig_tri, hbridge_abs, hharm_le, hboundary_abs, hS_hyp_abs, hεH_nn,
    show (ε / 4 : ℝ) * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) +
        ((1 / 4 : ℝ) * ε * (H : ℝ) + (11 / 80 : ℝ) * ε * (H : ℝ)) =
      (71 / 80 : ℝ) * (ε * (H : ℝ)) by ring]

private lemma split_odd_channels_gt_t192 {A_full A_odd B_chi H ε' : ℝ}
    (hH_pos : 0 < H) (hε'_pos : 0 < ε')
    (hA_full : (1 - ε' / 4) * H < A_full)
    (hA_diff : A_full - A_odd ≤ (ε' / 8) * H)
    (hB_lo : -((ε' / 4) * H) ≤ B_chi)
    (hB_hi : B_chi ≤ (ε' / 4) * H) :
    (1 / 2 - ε') * H < (A_odd + B_chi) / 2 ∧ (1 / 2 - ε') * H < (A_odd - B_chi) / 2 := by
  have hε'H : 0 < ε' * H := mul_pos hε'_pos hH_pos
  constructor <;> nlinarith only [hA_full, hA_diff, hB_lo, hB_hi, hε'H]

private lemma abs_chiFour_boundary_diff_le_t192 {p U H K₁ D₁ : ℕ} {θ η₁ ε' : ℝ}
    (hε'_pos : 0 < ε') (hη₁_pos : 0 < η₁) (hη₁_lt : η₁ < 1)
    (hη₁_eq : η₁ = (1 - θ) / 2)
    (hp_pos : (0 : ℝ) < (p : ℝ)) (hp_le_U : p ≤ U) (hU_le_2p : U ≤ 2 * p)
    (hH_eq : U = p + H) (hH_lt_K1 : H < K₁)
    (hK1_pos : 0 < K₁) (hK1_le : (K₁ : ℝ) ≤ (p : ℝ) ^ θ)
    (hD1_eq : D₁ = p / K₁)
    (hH_pos : (0 : ℝ) < (H : ℝ)) (hp_η₁ : 32 / (ε' * η₁) ≤ (p : ℝ) ^ η₁) :
    |(∑ d ∈ (Finset.Icc 3 (U / K₁)).filter Odd,
        chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((max K₁ (p / d) : ℕ) : ℝ))) -
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((p / d : ℕ) : ℝ)))| ≤
      (ε' / 16 : ℝ) * (H : ℝ) := by
  set B_chi := ∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
    chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((p / d : ℕ) : ℝ))
  set B_hyp := ∑ d ∈ (Finset.Icc 3 (U / K₁)).filter Odd,
    chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((max K₁ (p / d) : ℕ) : ℝ))
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hD1_le_UK : D₁ ≤ U / K₁ := by rw [hD1_eq]; exact Nat.div_le_div_right hp_le_U
  have hUK_le_D1_1 : U / K₁ ≤ D₁ + 1 := by
    have h1 : p < K₁ * (D₁ + 1) := by rw [hD1_eq]; exact Nat.lt_mul_div_succ p hK1_pos
    have h2 : U < (D₁ + 2) * K₁ := by
      have hUp : U < p + K₁ := by omega
      nlinarith only [h1, hUp]
    have h3 : U / K₁ < D₁ + 2 := (Nat.div_lt_iff_lt_mul hK1_pos).mpr h2
    omega
  have hcongr_D1 :
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) -
          psiChiFour ((max K₁ (p / d) : ℕ) : ℝ))) = B_chi := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := by omega
    have hK1_le_pd : K₁ ≤ p / d := by
      have hdK : d * K₁ ≤ p := (Nat.le_div_iff_mul_le hK1_pos).mp (by rw [← hD1_eq]; exact hd_mem.2)
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith only [hdK])
    rw [max_eq_right hK1_le_pd]
  have hsplit : U / K₁ = D₁ ∨ U / K₁ = D₁ + 1 := by omega
  rcases hsplit with heq | hsucc
  · have hB_eq : B_hyp = B_chi := by
      dsimp only [B_hyp]
      rw [heq, hcongr_D1]
    rw [hB_eq, sub_self, abs_zero]
    positivity
  · set dstar := D₁ + 1
    by_cases hdstar_mem : 3 ≤ dstar ∧ Odd dstar
    · have hfilt_eq : (Finset.Icc 3 (U / K₁)).filter Odd =
          insert dstar ((Finset.Icc 3 D₁).filter Odd) := by
        rw [hsucc]
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hd3, hd_le⟩, hodd⟩
          by_cases hdeq : d = dstar
          · exact Or.inl hdeq
          · exact Or.inr ⟨⟨hd3, by omega⟩, hodd⟩
        · rintro (rfl | ⟨⟨hd3, hd_le⟩, hodd⟩)
          · exact ⟨⟨hdstar_mem.1, le_refl _⟩, hdstar_mem.2⟩
          · exact ⟨⟨hd3, by omega⟩, hodd⟩
      have hdstar_not_mem : dstar ∉ (Finset.Icc 3 D₁).filter Odd := by
        simp only [Finset.mem_filter, Finset.mem_Icc, dstar]
        omega
      have hB_diff_eq : B_hyp - B_chi =
          chiFourReal dstar * (psiChiFour ((U / dstar : ℕ) : ℝ) -
            psiChiFour ((max K₁ (p / dstar) : ℕ) : ℝ)) := by
        dsimp only [B_hyp]
        rw [hfilt_eq, Finset.sum_insert hdstar_not_mem, hcongr_D1]
        ring
      rw [hB_diff_eq]
      set M := max K₁ (p / dstar)
      have hdstar_pos : 0 < dstar := Nat.succ_pos D₁
      have hK1_le_Ud : K₁ ≤ U / dstar := by
        have h1 : dstar * K₁ ≤ U := by
          rw [← hsucc]
          exact Nat.div_mul_le_self U K₁
        exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith only [h1])
      have hp_le_Ud : p / dstar ≤ U / dstar := Nat.div_le_div_right hp_le_U
      have hM_le_Ud : M ≤ U / dstar := max_le hK1_le_Ud hp_le_Ud
      have hK1_le_M : K₁ ≤ M := le_max_left K₁ (p / dstar)
      have h1 : |chiFourReal dstar * (psiChiFour ((U / dstar : ℕ) : ℝ) -
            psiChiFour (M : ℝ))| ≤
          Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
        rw [abs_mul]
        have hchi_le : |chiFourReal dstar| ≤ 1 := by
          unfold chiFourReal
          split_ifs <;> norm_num
        have hpsi_chi_le : |psiChiFour ((U / dstar : ℕ) : ℝ) - psiChiFour (M : ℝ)| ≤
            Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
          rw [← psiChiFour_Ioc_sub_t192 hM_le_Ud, ← psi_Ioc_sub_t192 hM_le_Ud]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hchi_k : |chiFourReal k| ≤ 1 := by
            unfold chiFourReal
            split_ifs <;> norm_num
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hchi_k
        calc |chiFourReal dstar| * |psiChiFour ((U / dstar : ℕ) : ℝ) - psiChiFour (M : ℝ)|
            ≤ 1 * (Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ)) :=
              mul_le_mul hchi_le hpsi_chi_le (abs_nonneg _) (by norm_num)
          _ = Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := one_mul _
      have h2 : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) ≤
          ((U / dstar - M : ℕ) : ℝ) * Real.log (U : ℝ) := by
        rw [← psi_Ioc_sub_t192 hM_le_Ud]
        have hs : (∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k) ≤
            ∑ _k ∈ Finset.Ioc M (U / dstar), Real.log (U : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ioc] at hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk_le_U : (k : ℝ) ≤ (U : ℝ) := by
            exact_mod_cast le_trans hk.2 (Nat.div_le_self U dstar)
          exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hk_pos hk_le_U)
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hs
        exact hs
      have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
        have hmul_le : (U / dstar - K₁) * dstar ≤ H := by
          have h1' : (U / dstar - K₁) * dstar = (U / dstar) * dstar - K₁ * dstar :=
            Nat.sub_mul (U / dstar) K₁ dstar
          have h2' : (U / dstar) * dstar ≤ U := Nat.div_mul_le_self U dstar
          have hp_lt_Kd : p < K₁ * dstar := by
            dsimp only [dstar]; rw [hD1_eq]; exact Nat.lt_mul_div_succ p hK1_pos
          omega
        have hsub_le : U / dstar - M ≤ U / dstar - K₁ := Nat.sub_le_sub_left hK1_le_M _
        have hmul_le_R : ((U / dstar - M : ℕ) : ℝ) * (dstar : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast le_trans (Nat.mul_le_mul_right dstar hsub_le) hmul_le
        have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
        exact (le_div_iff₀ hdstar_pos_R).mpr hmul_le_R
      have hdstar_ge : (p : ℝ) ^ (1 - θ : ℝ) ≤ (dstar : ℝ) := by
        have hp_lt_Kd : p < K₁ * dstar := by
          dsimp only [dstar]; rw [hD1_eq]; exact Nat.lt_mul_div_succ p hK1_pos
        have hp_lt_Kd_R : (p : ℝ) < (K₁ : ℝ) * (dstar : ℝ) := by exact_mod_cast hp_lt_Kd
        have ha : (p : ℝ) / (K₁ : ℝ) < (dstar : ℝ) :=
          (div_lt_iff₀ hK1_pos_R).mpr (by linarith only [hp_lt_Kd_R])
        have hb : (p : ℝ) / (p : ℝ) ^ θ ≤ (p : ℝ) / (K₁ : ℝ) :=
          div_le_div_of_nonneg_left hp_pos.le hK1_pos_R hK1_le
        have hc : (p : ℝ) / (p : ℝ) ^ θ = (p : ℝ) ^ (1 - θ : ℝ) := by
          rw [show (p : ℝ) / (p : ℝ) ^ θ =
              (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ θ by rw [Real.rpow_one],
            ← Real.rpow_sub hp_pos]
        linarith only [ha, hb, hc]
      have hp_pos_nat : 0 < p := by exact_mod_cast hp_pos
      have hp_1mθ_pos : 0 < (p : ℝ) ^ (1 - θ : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hlogU_nn : 0 ≤ Real.log (U : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have hlogU_η₁ : Real.log (U : ℝ) ≤ (2 / η₁) * (p : ℝ) ^ η₁ := by
        have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
        have hU_le_2p_R : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
        have hA : Real.log (U : ℝ) ≤ Real.log (2 * (p : ℝ)) := Real.log_le_log hU_pos hU_le_2p_R
        have h2p_pos : 0 < 2 * (p : ℝ) := by positivity
        have hB : Real.log (2 * (p : ℝ)) = (1 / η₁) * Real.log ((2 * (p : ℝ)) ^ η₁) := by
          rw [Real.log_rpow h2p_pos]; field_simp [hη₁_pos.ne']
        have hC : Real.log ((2 * (p : ℝ)) ^ η₁) ≤ (2 * (p : ℝ)) ^ η₁ := Real.log_le_self (by positivity)
        have hD : (2 * (p : ℝ)) ^ η₁ = (2 : ℝ) ^ η₁ * (p : ℝ) ^ η₁ := Real.mul_rpow (by norm_num) hp_pos.le
        have hE : (2 : ℝ) ^ η₁ ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hη₁_lt.le
        have hF : (2 : ℝ) ^ η₁ * (p : ℝ) ^ η₁ ≤ 2 * (p : ℝ) ^ η₁ :=
          mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hp_pos.le _)
        have h1η_nn : 0 ≤ 1 / η₁ := by positivity
        calc Real.log (U : ℝ) ≤ (1 / η₁) * Real.log ((2 * (p : ℝ)) ^ η₁) := by linarith only [hA, hB]
          _ ≤ (1 / η₁) * (2 * (p : ℝ) ^ η₁) := mul_le_mul_of_nonneg_left (hC.trans (by linarith only [hD, hF])) h1η_nn
          _ = (2 / η₁) * (p : ℝ) ^ η₁ := by ring
      have h3 : ((U / dstar - M : ℕ) : ℝ) * Real.log (U : ℝ) ≤
          ((H : ℝ) / (p : ℝ) ^ (1 - θ : ℝ)) * ((2 / η₁) * (p : ℝ) ^ η₁) := by
        have hd_div : (H : ℝ) / (dstar : ℝ) ≤ (H : ℝ) / (p : ℝ) ^ (1 - θ : ℝ) :=
          div_le_div_of_nonneg_left hH_pos.le hp_1mθ_pos hdstar_ge
        exact mul_le_mul (hcount_le.trans hd_div) hlogU_η₁ hlogU_nn (by positivity)
      have h4 : ((H : ℝ) / (p : ℝ) ^ (1 - θ : ℝ)) * ((2 / η₁) * (p : ℝ) ^ η₁) =
          (H : ℝ) * ((2 / η₁) / (p : ℝ) ^ η₁) := by
        have hexp : (p : ℝ) ^ (1 - θ : ℝ) = (p : ℝ) ^ η₁ * (p : ℝ) ^ η₁ := by
          rw [← Real.rpow_add hp_pos]
          congr 1; linarith only [hη₁_eq]
        rw [hexp]
        have hp_η₁_ne : (p : ℝ) ^ η₁ ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
        field_simp [hp_η₁_ne]
      have h5 : (2 / η₁) / (p : ℝ) ^ η₁ ≤ ε' / 16 := by
        have hp_η₁_pos : 0 < (p : ℝ) ^ η₁ := Real.rpow_pos_of_pos hp_pos _
        rw [div_le_iff₀ hp_η₁_pos]
        have hA : 2 / η₁ = (ε' / 16) * (32 / (ε' * η₁)) := by
          field_simp [hε'_pos.ne', hη₁_pos.ne']; norm_num
        rw [hA]
        exact mul_le_mul_of_nonneg_left hp_η₁ (by positivity)
      have h6 : (H : ℝ) * ((2 / η₁) / (p : ℝ) ^ η₁) ≤ (ε' / 16 : ℝ) * (H : ℝ) := by
        calc (H : ℝ) * ((2 / η₁) / (p : ℝ) ^ η₁)
            ≤ (H : ℝ) * (ε' / 16 : ℝ) := mul_le_mul_of_nonneg_left h5 hH_pos.le
          _ = (ε' / 16 : ℝ) * (H : ℝ) := by ring
      linarith only [h1, h2, h3, h4, h6]
    · have hfilt_eq : (Finset.Icc 3 (U / K₁)).filter Odd = (Finset.Icc 3 D₁).filter Odd := by
        rw [hsucc]
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd3, hd_le⟩, hodd⟩
          refine ⟨⟨hd3, ?_⟩, hodd⟩
          by_contra hgt
          have hdeq : d = dstar := by omega
          subst hdeq
          exact hdstar_mem ⟨hd3, hodd⟩
        · rintro ⟨⟨hd3, hd_le⟩, hodd⟩
          exact ⟨⟨hd3, by omega⟩, hodd⟩
      have hB_eq : B_hyp = B_chi := by
        dsimp only [B_hyp]
        rw [hfilt_eq, hcongr_D1]
      rw [hB_eq, sub_self, abs_zero]
      positivity

/-- **T192.4 (100%-Unconditional Simultaneous `(1 / 2 - ε) * H` `1 (mod 4)` & `3 (mod 4)` Split Odd-Divisor Gateways Across `∀ θ ∈ (1 / 2, 17 / 30)`)**:
Upgrades `T172.6` (`47 / 83`, `9 / 20`) to the full `1`-step Weyl range `1 / 2 < θ < 17 / 30` (`D₁ = p_n / ⌊p_n^θ⌋ ≍ p_n^{13/30 + δ}`)
and arbitrary `0 < ε` simultaneously on `d * k ≡ 1 (mod 4)` and `d * k ≡ 3 (mod 4)`. -/
theorem exists_unconditional_mod_four_split_odd_lt_seventeen_thirtieths_arbitrary_eps_gateways
    {θ ε : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 17 / 30) (hε : 0 < ε) :
    (∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ θ)
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
            (fun k ↦ (d * k) % 4 = 1),
          ArithmeticFunction.vonMangoldt k) -
          (andricaSpan n : ℝ) / (2 * (d : ℝ)))) ≤
        (1 / 2 - ε) * (andricaSpan n : ℝ) →
      AndricaAt n) ∧
    (∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ θ)
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
            (fun k ↦ (d * k) % 4 = 3),
          ArithmeticFunction.vonMangoldt k) -
          (andricaSpan n : ℝ) / (2 * (d : ℝ)))) ≤
        (1 / 2 - ε) * (andricaSpan n : ℝ) →
      AndricaAt n) := by
  set ε' : ℝ := min ε (1 / 10)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have _hε'_le_10 : ε' ≤ 1 / 10 := min_le_right _ _
  set θ' : ℝ := (θ + 17 / 30) / 2
  have hθ_lt_θ' : θ < θ' := by dsimp [θ']; linarith only [hθ_hi]
  have hθ'_hi : θ' < 17 / 30 := by dsimp [θ']; linarith only [hθ_hi]
  have hθ'_lo : 1 / 2 < θ' := lt_trans hθ_lo hθ_lt_θ'
  have hθ_hi_1 : θ < 1 := by linarith only [hθ_hi]
  have hθ'_hi_1 : θ' < 1 := by linarith only [hθ'_hi]
  obtain ⟨N_full, hN_full⟩ :=
    exists_unconditional_floorFree_cofactor_gateway_lt_seventeen_thirtieths
      hθ_lo hθ_hi (by positivity : 0 < ε' / 8)
  obtain ⟨β₁, C₁, hβ₁_pos, hβ₁_lt, hC₁_pos, hC₁⟩ :=
    exists_abs_sum_vonMangoldt_shifted_fract_lt_seventeen_thirtieths hθ'_hi
  have hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ θ' →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ β₁ := by
    refine ⟨C₁, hC₁_pos, fun X hX K hK ↦ ?_⟩
    simpa only [add_zero] using hC₁ X K 0 hX hK
  have hrpow_slack : ∀ {p g : ℕ}, 1 ≤ g → g ≤ 210 → 210 * 211 ≤ p →
      (211 : ℝ) ^ θ' ≤ (p : ℝ) ^ (θ' - θ) →
      (p : ℝ) ^ θ ≤ ((p / g : ℕ) : ℝ) ^ θ' := by
    intro p g hg_lo hg_hi hp_nat hp_rpow
    have hg_pos : 0 < g := by omega
    have h211_le : 211 ≤ p / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by nlinarith only [hp_nat, hg_hi])
    have hp_lt : p < g * (p / g + 1) := Nat.lt_mul_div_succ p hg_pos
    have hp_le_mul : p ≤ 211 * (p / g) := by nlinarith only [hp_lt, hg_hi, h211_le]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_le_R : (p : ℝ) ≤ 211 * ((p / g : ℕ) : ℝ) := by exact_mod_cast hp_le_mul
    have hθ'_nn : 0 ≤ θ' := by linarith only [hθ'_lo]
    have h1 : (p : ℝ) ^ θ' ≤ (211 : ℝ) ^ θ' * ((p / g : ℕ) : ℝ) ^ θ' := by
      calc (p : ℝ) ^ θ'
          ≤ (211 * ((p / g : ℕ) : ℝ)) ^ θ' := Real.rpow_le_rpow hp_pos.le hp_le_R hθ'_nn
        _ = (211 : ℝ) ^ θ' * ((p / g : ℕ) : ℝ) ^ θ' := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    have h2 : (p : ℝ) ^ θ' = (p : ℝ) ^ (θ' - θ) * (p : ℝ) ^ θ := by
      rw [← Real.rpow_add hp_pos]
      congr 1; ring
    have h3 : (211 : ℝ) ^ θ' * (p : ℝ) ^ θ ≤ (p : ℝ) ^ (θ' - θ) * (p : ℝ) ^ θ :=
      mul_le_mul_of_nonneg_right hp_rpow (Real.rpow_nonneg hp_pos.le _)
    have h211_pos : (0 : ℝ) < (211 : ℝ) ^ θ' := by positivity
    exact le_of_mul_le_mul_left (by linarith only [h1, h2, h3]) h211_pos
  obtain ⟨N_g2, hN_g2⟩ :=
    exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K_general_t192
      hθ_lo hθ_hi_1 hθ'_lo hθ'_hi_1 hβ₁_pos hβ₁_lt hθ_lt_θ' hrpow_slack hsingle
      (g := 2) (by omega) (by omega) (ε := ε' / 8) (by positivity)
  obtain ⟨β₃, C₃, hβ₃_pos, hβ₃_lt, _hC₃_pos, hC₃⟩ :=
    exists_abs_sum_chiFour_vonMangoldt_shifted_fract_lt_seventeen_thirtieths hθ_hi
  set δ₁ : ℝ := (θ - 1 / 2) / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith only [hθ_lo]
  have hδ₁_lt : δ₁ < 1 := by dsimp [δ₁]; linarith only [hθ_hi]
  set η₁ : ℝ := (1 - θ) / 2
  have hη₁_pos : 0 < η₁ := by dsimp [η₁]; linarith only [hθ_hi_1]
  have hη₁_lt : η₁ < 1 := by dsimp [η₁]; linarith only [hθ_lo]
  set δ₃ : ℝ := 1 / 2 - β₃
  have hδ₃_pos : 0 < δ₃ := by dsimp [δ₃]; linarith only [hβ₃_lt]
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_θ_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ θ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ)).comp hp_atTop
  have hp_θ_half_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (θ - 1 / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo])).comp hp_atTop
  have hp_δ₁_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ δ₁)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ₁_pos).comp hp_atTop
  have hp_3_8_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 8 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hp_atTop
  have hp_1_4_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hp_atTop
  have hp_η₁_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ η₁)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη₁_pos).comp hp_atTop
  have hp_δ₃_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ δ₃)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ₃_pos).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      ((N_full ≤ n ∧ N_g2 ≤ n) ∧
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (9 : ℝ) ≤ (nthPrime n : ℝ) ^ θ ∧
      (4 : ℝ) ≤ (nthPrime n : ℝ) ^ (θ - 1 / 2)) ∧
      ((16 / (ε' * δ₁) : ℝ) ≤ (nthPrime n : ℝ) ^ δ₁ ∧
      (128 / ε' : ℝ) ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) ∧
      (4096 / ε' : ℝ) ≤ (nthPrime n : ℝ) ^ (1 / 4 : ℝ) ∧
      (32 / (ε' * η₁) : ℝ) ≤ (nthPrime n : ℝ) ^ η₁ ∧
      (64 * C₃ / ε' : ℝ) ≤ (nthPrime n : ℝ) ^ δ₃) :=
    (((Filter.eventually_ge_atTop N_full).and (Filter.eventually_ge_atTop N_g2)).and
      ((hp_atTop.eventually_ge_atTop 16).and
        ((hp_θ_atTop.eventually_ge_atTop 9).and
          (hp_θ_half_atTop.eventually_ge_atTop 4)))).and
      ((hp_δ₁_atTop.eventually_ge_atTop (16 / (ε' * δ₁))).and
        ((hp_3_8_atTop.eventually_ge_atTop (128 / ε')).and
          ((hp_1_4_atTop.eventually_ge_atTop (4096 / ε')).and
            ((hp_η₁_atTop.eventually_ge_atTop (32 / (ε' * η₁))).and
              (hp_δ₃_atTop.eventually_ge_atTop (64 * C₃ / ε'))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hboth : ∀ n : ℕ, N₀ ≤ n → ¬ AndricaAt n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ θ)
      (1 / 2 - ε') * (andricaSpan n : ℝ) <
        (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
          ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
              (fun k ↦ (d * k) % 4 = 1),
            ArithmeticFunction.vonMangoldt k) -
            (andricaSpan n : ℝ) / (2 * (d : ℝ)))) ∧
      (1 / 2 - ε') * (andricaSpan n : ℝ) <
        (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
          ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
              (fun k ↦ (d * k) % 4 = 3),
            ArithmeticFunction.vonMangoldt k) -
            (andricaSpan n : ℝ) / (2 * (d : ℝ)))) := by
    intro n hn hnot D₁
    rcases hN₀ n hn with ⟨⟨⟨hn_full, hn_g2⟩, hp16, hp_θ, hp_θ_half⟩,
      ⟨hp_δ₁, hp_3_8, hp_1_4, hp_η₁, hp_δ₃⟩⟩
    set p := nthPrime n
    set U := counterexampleUpper n
    set H := andricaSpan n
    set K₁ := Nat.floor ((p : ℝ) ^ θ)
    have hD1_eq : D₁ = p / K₁ := rfl
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp16]
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hsqrt_ge4 : 4 ≤ Real.sqrt (p : ℝ) := by
      have : (4 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp16]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt this
    have hH_eq : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
      rw [hH_eq]
      push_cast
      exact ⟨by linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
        by linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
    have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_bounds.1, hsqrt_pos]
    have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by linarith only [hH_bounds.2, hsqrt_ge4]
    have hU_eq : U = p + H := by
      dsimp only [U, p, H]
      rw [counterexampleUpper_eq]
      unfold andricaSpan
      omega
    have hp_le_U : p ≤ U := by omega
    have hU_le_2p : U ≤ 2 * p := by
      have hH_le_p_R : (H : ℝ) ≤ (p : ℝ) := by
        have h1 : 3 * Real.sqrt (p : ℝ) ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsqrt_ge4]) hsqrt_pos.le
        rw [Real.mul_self_sqrt hp_pos.le] at h1
        linarith only [hH_le_3sqrt, h1]
      have hH_le_p : H ≤ p := by exact_mod_cast hH_le_p_R
      omega
    have hU_le_3p : U ≤ 3 * p := by omega
    have hK1_pos : 0 < K₁ := Nat.floor_pos.mpr (by linarith only [hp_θ])
    have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
    have hK1_le : (K₁ : ℝ) ≤ (p : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
    have hK1_gt : (p : ℝ) ^ θ - 1 < (K₁ : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((p : ℝ) ^ θ)]
    have hK1_ge_third : (1 / 3 : ℝ) * (p : ℝ) ^ θ ≤ (K₁ : ℝ) := by
      linarith only [hK1_gt, hp_θ]
    have hK1_ge_half : (1 / 2 : ℝ) * (p : ℝ) ^ θ ≤ (K₁ : ℝ) := by
      linarith only [hK1_gt, hp_θ]
    have hK1_le_p : K₁ ≤ p := by
      have h1 : (p : ℝ) ^ θ ≤ (p : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 hθ_hi_1.le
      exact_mod_cast hK1_le.trans h1
    have hH_lt_K1 : H < K₁ := by
      have h4sqrt : 4 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ θ := by
        have h1 : 4 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (θ - 1 / 2 : ℝ) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right hp_θ_half hsqrt_pos.le
        have h2 : (p : ℝ) ^ (θ - 1 / 2 : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) ^ θ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
          congr 1; ring
        linarith only [h1, h2]
      have hH_lt_R : (H : ℝ) < (K₁ : ℝ) := by
        linarith only [hH_le_3sqrt, hsqrt_ge4, h4sqrt, hK1_gt]
      exact Nat.cast_lt.mp hH_lt_R
    have hD1_le_rpow : (D₁ : ℝ) ≤ 2 * (p : ℝ) ^ (1 - θ : ℝ) := by
      have h1 : (D₁ : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) :=
        (le_div_iff₀ hK1_pos_R).mpr (by exact_mod_cast Nat.div_mul_le_self p K₁)
      have h2 : (p : ℝ) / (K₁ : ℝ) ≤ (p : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ θ) :=
        div_le_div_of_nonneg_left hp_pos.le (by positivity) hK1_ge_half
      have h3 : (p : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ θ) = 2 * (p : ℝ) ^ (1 - θ : ℝ) := by
        rw [show (p : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ θ) =
            2 * ((p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ θ) by rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hp_pos]
      linarith only [h1, h2, h3]
    have hlog_bound_of : ∀ {γ : ℝ}, 0 < γ → γ < 1 →
        Real.log (U : ℝ) ≤ (2 / γ) * (p : ℝ) ^ γ := by
      intro γ hγ_pos hγ_lt
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU_le_2p_R : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (p : ℝ)) := Real.log_le_log hU_pos hU_le_2p_R
      have h2p_pos : 0 < 2 * (p : ℝ) := by positivity
      have h2 : Real.log (2 * (p : ℝ)) = (1 / γ) * Real.log ((2 * (p : ℝ)) ^ γ) := by
        rw [Real.log_rpow h2p_pos]
        field_simp [hγ_pos.ne']
      have h3 : Real.log ((2 * (p : ℝ)) ^ γ) ≤ (2 * (p : ℝ)) ^ γ :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (p : ℝ)) ^ γ = (2 : ℝ) ^ γ * (p : ℝ) ^ γ :=
        Real.mul_rpow (by norm_num) hp_pos.le
      have h5 : (2 : ℝ) ^ γ ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ_lt.le
      have h6 : (2 : ℝ) ^ γ * (p : ℝ) ^ γ ≤ 2 * (p : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hp_pos.le _)
      have h1γ_nn : 0 ≤ 1 / γ := by positivity
      calc Real.log (U : ℝ)
          ≤ (1 / γ) * Real.log ((2 * (p : ℝ)) ^ γ) := by linarith only [h1, h2]
        _ ≤ (1 / γ) * (2 * (p : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left (h3.trans (by linarith only [h4, h6])) h1γ_nn
        _ = (2 / γ) * (p : ℝ) ^ γ := by ring
    set f : ℕ → ℝ := fun d ↦
      chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ))
    have hfull_gt : (1 - ε' / 8 : ℝ) * (H : ℝ) < ∑ d ∈ Finset.Icc 2 D₁, f d := by
      by_contra hle
      push Not at hle
      exact hnot (hN_full n hn_full hle)
    have hg2_bd := hN_g2 n hn_g2 K₁ hK1_ge_third hK1_le
    have hg2_simp :
        |∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e)| ≤ (ε' / 8 : ℝ) * (H : ℝ) := by
      dsimp only [f, D₁, K₁, p, U, H]
      exact hg2_bd
    have heven_eq :
        (∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e)) =
          ∑ d ∈ (Finset.Icc 2 D₁).filter (fun d ↦ ¬ Odd d), f d := by
      refine Finset.sum_bij (fun e _ ↦ 2 * e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro e he
        rw [Finset.mem_Icc] at he
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp [Nat.odd_iff]
      · intro e₁ _ e₂ _ heq
        omega
      · intro d hd
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd with ⟨⟨hd2, hdD⟩, hnotodd⟩
        rw [Nat.odd_iff] at hnotodd
        refine ⟨d / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hodd_filt_eq : (Finset.Icc 2 D₁).filter Odd = (Finset.Icc 3 D₁).filter Odd := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd2, hdD⟩, hodd_d⟩
        have hd_ne2 : d ≠ 2 := by
          intro h2; rw [h2] at hodd_d; exact absurd hodd_d (by decide)
        exact ⟨⟨by omega, hdD⟩, hodd_d⟩
      · rintro ⟨⟨hd3, hdD⟩, hodd_d⟩
        exact ⟨⟨by omega, hdD⟩, hodd_d⟩
    set A_full := ∑ d ∈ (Finset.Icc 3 D₁).filter Odd, f d
    have hpart_full : ∑ d ∈ Finset.Icc 2 D₁, f d =
        A_full + ∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e) := by
      dsimp only [A_full]
      rw [heven_eq, ← hodd_filt_eq]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 D₁) Odd f).symm
    have hA_full_gt : (1 - ε' / 4 : ℝ) * (H : ℝ) < A_full := by
      have hg2_upp := (abs_le.mp hg2_simp).2
      linarith only [hfull_gt, hpart_full, hg2_upp]
    set A_odd := ∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
      ((psiOdd ((U / d : ℕ) : ℝ) - psiOdd ((p / d : ℕ) : ℝ)) - (H : ℝ) / (d : ℝ))
    have hA_diff_le : A_full - A_odd ≤ (ε' / 8 : ℝ) * (H : ℝ) := by
      have hA_full_eq :
          A_full = ∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((p / d : ℕ) : ℝ)) -
              (H : ℝ) / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd1 : 1 ≤ d := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          omega
        have hU_sub : (U - p : ℕ) = H := by omega
        have h := (psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff hd1 hp_le_U).symm
        rw [hU_sub] at h
        exact h
      have hsub_eq :
          A_full - A_odd = ∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((p / d : ℕ) : ℝ)) -
              (psiOdd ((U / d : ℕ) : ℝ) - psiOdd ((p / d : ℕ) : ℝ))) := by
        rw [hA_full_eq]
        dsimp only [A_odd]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hsub_eq]
      have hterm_le :
          (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((p / d : ℕ) : ℝ)) -
              (psiOdd ((U / d : ℕ) : ℝ) - psiOdd ((p / d : ℕ) : ℝ)))) ≤
            ∑ _d ∈ (Finset.Icc 3 D₁).filter Odd, Real.log (U : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_mem := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1)
        have hd_pos : 0 < d := by omega
        have hd_le_p : d ≤ p := le_trans hd_mem.2 (Nat.div_le_self p K₁)
        have hpd_le_Ud : p / d ≤ U / d := Nat.div_le_div_right hp_le_U
        have h1_le_Ud : 1 ≤ U / d := le_trans (Nat.div_pos hd_le_p hd_pos) hpd_le_Ud
        have hbd := (psi_sub_psiOdd_bounds hpd_le_Ud h1_le_Ud).2
        have hUd_pos : (0 : ℝ) < ((U / d : ℕ) : ℝ) := by exact_mod_cast h1_le_Ud
        have hUd_le_U : ((U / d : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.div_le_self U d
        exact hbd.trans (Real.log_le_log hUd_pos hUd_le_U)
      have hcard_le : (((Finset.Icc 3 D₁).filter Odd).card : ℝ) ≤ (D₁ : ℝ) := by
        have hc : ((Finset.Icc 3 D₁).filter Odd).card ≤ (Finset.Icc 1 D₁).card := by
          refine Finset.card_le_card fun d hd ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hd
          exact Finset.mem_Icc.mpr ⟨by omega, hd.1.2⟩
        have hc' : (Finset.Icc 1 D₁).card = D₁ := by
          rw [Nat.card_Icc]
          exact Nat.add_sub_cancel D₁ 1
        exact_mod_cast hc.trans_eq hc'
      rw [Finset.sum_const, nsmul_eq_mul] at hterm_le
      have hlogU_nn : 0 ≤ Real.log (U : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have hlogU_δ₁ := hlog_bound_of hδ₁_pos hδ₁_lt
      have hprod1 : (D₁ : ℝ) * Real.log (U : ℝ) ≤
          (2 * (p : ℝ) ^ (1 - θ : ℝ)) * ((2 / δ₁) * (p : ℝ) ^ δ₁) :=
        mul_le_mul hD1_le_rpow hlogU_δ₁ hlogU_nn (by positivity)
      have hprod2 : (2 * (p : ℝ) ^ (1 - θ : ℝ)) * ((2 / δ₁) * (p : ℝ) ^ δ₁) =
          (4 / δ₁) * (p : ℝ) ^ (1 / 2 - δ₁ : ℝ) := by
        rw [show (2 * (p : ℝ) ^ (1 - θ : ℝ)) * ((2 / δ₁) * (p : ℝ) ^ δ₁) =
            (4 / δ₁) * ((p : ℝ) ^ (1 - θ : ℝ) * (p : ℝ) ^ δ₁) by ring,
          ← Real.rpow_add hp_pos]
        congr 2; dsimp [δ₁]; ring
      have hp_half_δ₁ : (p : ℝ) ^ (1 / 2 - δ₁ : ℝ) = Real.sqrt (p : ℝ) / (p : ℝ) ^ δ₁ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
      have hp_δ₁_pos : 0 < (p : ℝ) ^ δ₁ := Real.rpow_pos_of_pos hp_pos _
      have h4_div : (4 / δ₁) / (p : ℝ) ^ δ₁ ≤ ε' / 4 := by
        rw [div_le_iff₀ hp_δ₁_pos]
        have h1 : 4 / δ₁ ≤ (ε' / 4) * (16 / (ε' * δ₁)) := by
          field_simp [hε'_pos.ne', hδ₁_pos.ne']; norm_num
        exact h1.trans (mul_le_mul_of_nonneg_left hp_δ₁ (by positivity))
      have hfinal1 : (4 / δ₁) * (p : ℝ) ^ (1 / 2 - δ₁ : ℝ) ≤ (ε' / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [hp_half_δ₁, mul_div_assoc']
        calc ((4 / δ₁) * Real.sqrt (p : ℝ)) / (p : ℝ) ^ δ₁
            = ((4 / δ₁) / (p : ℝ) ^ δ₁) * Real.sqrt (p : ℝ) := by ring
          _ ≤ (ε' / 4 : ℝ) * Real.sqrt (p : ℝ) :=
              mul_le_mul_of_nonneg_right h4_div (Real.sqrt_nonneg _)
      have hfinal2 : (ε' / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε' / 8 : ℝ) * (H : ℝ) := by
        have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε' / 8)
        linarith only [this]
      have hmul_le : (((Finset.Icc 3 D₁).filter Odd).card : ℝ) * Real.log (U : ℝ) ≤
          (D₁ : ℝ) * Real.log (U : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le hlogU_nn
      linarith only [hterm_le, hmul_le, hprod1, hprod2, hfinal1, hfinal2]
    set B_chi := ∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
      chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((p / d : ℕ) : ℝ))
    have hB_chi_abs : |B_chi| ≤ (ε' / 4 : ℝ) * (H : ℝ) := by
      have hhyp := chiFourReal_truncated_hyperbola_counterexampleInterval (n := n) (K := K₁)
        hK1_pos hK1_le_p
      have hI_abs : |∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)| ≤
          (ε' / 16 : ℝ) * (H : ℝ) := by
        have h1 := abs_sum_counterexampleInterval_chiFourReal_mul_log_le n
        have hlogU_le16 : Real.log (U : ℝ) ≤ 16 * (p : ℝ) ^ (1 / 8 : ℝ) := by
          have hA := hlog_bound_of (γ := 1 / 8) (by norm_num) (by norm_num)
          linarith only [hA]
        have hp18_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
        have h16_le : 16 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (ε' / 8 : ℝ) * Real.sqrt (p : ℝ) := by
          have hA : (16 : ℝ) ≤ (ε' / 8 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := by
            have hA1 : (16 : ℝ) = (ε' / 8) * (128 / ε') := by field_simp [hε'_pos.ne']; norm_num
            rw [hA1]
            exact mul_le_mul_of_nonneg_left hp_3_8 (by positivity)
          have hB := mul_le_mul_of_nonneg_right hA hp18_pos.le
          have hC : ((ε' / 8 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) =
              (ε' / 8 : ℝ) * Real.sqrt (p : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
            norm_num
          linarith only [hB, hC]
        have h3 : (ε' / 8 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε' / 16 : ℝ) * (H : ℝ) := by
          have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε' / 16)
          linarith only [this]
        linarith only [h1, hlogU_le16, h16_le, h3]
      have hpsi_chi_abs : |psiChiFour (U : ℝ) - psiChiFour (p : ℝ)| ≤ (ε' / 16 : ℝ) * (H : ℝ) := by
        rw [← psiChiFour_Ioc_sub_t192 hp_le_U]
        have h1 : |∑ k ∈ Finset.Ioc p U, chiFourReal k * ArithmeticFunction.vonMangoldt k| ≤
            ∑ k ∈ Finset.Ioc p U, |chiFourReal k * ArithmeticFunction.vonMangoldt k| :=
          Finset.abs_sum_le_sum_abs _ _
        have h2 : (∑ k ∈ Finset.Ioc p U, |chiFourReal k * ArithmeticFunction.vonMangoldt k|) ≤
            ∑ k ∈ Finset.Ioc p U, ArithmeticFunction.vonMangoldt k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hchi_le : |chiFourReal k| ≤ 1 := by
            unfold chiFourReal
            split_ifs <;> norm_num
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hchi_le
        rw [psi_Ioc_sub_t192 hp_le_U] at h2
        have h3 := psi_U_sub_p_le_four_log_sq_of_not_andricaAt_t192 hp16 hnot
        have h4 := four_log_eight_mul_sq_le_512_rpow_t192 hp16
        have h5 : 512 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (ε' / 16 : ℝ) * (H : ℝ) := by
          have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
          have h512_le : 512 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (ε' / 8 : ℝ) * Real.sqrt (p : ℝ) := by
            have hA : (512 : ℝ) ≤ (ε' / 8 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
              have hA1 : (512 : ℝ) = (ε' / 8 : ℝ) * (4096 / ε') := by field_simp [hε'_pos.ne']; norm_num
              rw [hA1]
              exact mul_le_mul_of_nonneg_left hp_1_4 (by positivity)
            have hB := mul_le_mul_of_nonneg_right hA hp14_pos.le
            have hC : ((ε' / 8 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) =
                (ε' / 8 : ℝ) * Real.sqrt (p : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
              norm_num
            linarith only [hB, hC]
          have h6 := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε' / 16)
          linarith only [h512_le, h6]
        linarith only [h1, h2, h3, h4, h5]
      set B_hyp := ∑ d ∈ (Finset.Icc 3 (U / K₁)).filter Odd,
        chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((max K₁ (p / d) : ℕ) : ℝ))
      have hB_diff_abs : |B_hyp - B_chi| ≤ (ε' / 16 : ℝ) * (H : ℝ) :=
        abs_chiFour_boundary_diff_le_t192 hε'_pos hη₁_pos hη₁_lt rfl hp_pos hp_le_U hU_le_2p
          hU_eq hH_lt_K1 hK1_pos hK1_le hD1_eq hH_pos hp_η₁
      have hchi_frac_n :
          |∑ k ∈ Finset.Icc 2 K₁,
            chiFourReal k * ArithmeticFunction.vonMangoldt k *
              (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
                ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ)))| ≤
            (ε' / 16 : ℝ) * (H : ℝ) := by
        have hp1 : 1 ≤ p := by omega
        have hU1 : 1 ≤ U := by omega
        have hK1_le_U : (K₁ : ℝ) ≤ (U : ℝ) ^ θ :=
          hK1_le.trans (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp_le_U) (by linarith only [hθ_lo]))
        have heq :
            (∑ k ∈ Finset.Icc 2 K₁,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
                  ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ)))) =
              -(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) +
                (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)) +
                (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) -
                (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [period_four_diff_rewrite_t192 U k hk1, period_four_diff_rewrite_t192 p k hk1]
          ring
        have hU3 := hC₃ U K₁ (3 / 4) hU1 hK1_le_U
        have hU1' := hC₃ U K₁ (1 / 4) hU1 hK1_le_U
        have hp3 := hC₃ p K₁ (3 / 4) hp1 hK1_le
        have hp1' := hC₃ p K₁ (1 / 4) hp1 hK1_le
        have hU_rpow : (U : ℝ) ^ β₃ ≤ 3 * (p : ℝ) ^ β₃ := by
          have h1 : (U : ℝ) ^ β₃ ≤ (3 * (p : ℝ)) ^ β₃ :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_3p) hβ₃_pos.le
          have h2 : (3 * (p : ℝ)) ^ β₃ = (3 : ℝ) ^ β₃ * (p : ℝ) ^ β₃ :=
            Real.mul_rpow (by norm_num) hp_pos.le
          have h3 : (3 : ℝ) ^ β₃ ≤ 3 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
              (by linarith only [hβ₃_lt] : β₃ ≤ 1)
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hp_pos.le _))
        have hsum_8C :
            |∑ k ∈ Finset.Icc 2 K₁,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
                  ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ)))| ≤
              8 * C₃ * (p : ℝ) ^ β₃ := by
          rw [heq]
          have t1 := abs_sub
            (-(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) +
                (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)) +
                (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)))
            (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2))
          have t2 := abs_add_le
            (-(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) +
                (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)))
            (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2))
          have t3 := abs_add_le
            (-(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)))
            (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
                  (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2))
          rw [abs_neg] at t3
          have hU_mul : C₃ * (U : ℝ) ^ β₃ ≤ 3 * C₃ * (p : ℝ) ^ β₃ := by
            have := mul_le_mul_of_nonneg_left hU_rpow _hC₃_pos.le
            linarith only [this]
          linarith only [t1, t2, t3, hU3, hU1', hp3, hp1', hU_mul]
        have hp_β₃_eq : (p : ℝ) ^ β₃ = Real.sqrt (p : ℝ) / (p : ℝ) ^ δ₃ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
          congr 1; dsimp [δ₃]; ring
        have hp_δ₃_pos : 0 < (p : ℝ) ^ δ₃ := Real.rpow_pos_of_pos hp_pos _
        have h8C_div : 8 * C₃ / (p : ℝ) ^ δ₃ ≤ ε' / 8 := by
          rw [div_le_iff₀ hp_δ₃_pos]
          have hA : 8 * C₃ = (ε' / 8) * (64 * C₃ / ε') := by field_simp [hε'_pos.ne']; norm_num
          rw [hA]
          exact mul_le_mul_of_nonneg_left hp_δ₃ (by positivity)
        have h8C_le : 8 * C₃ * (p : ℝ) ^ β₃ ≤ (ε' / 8 : ℝ) * Real.sqrt (p : ℝ) := by
          rw [hp_β₃_eq, mul_div_assoc']
          calc (8 * C₃ * Real.sqrt (p : ℝ)) / (p : ℝ) ^ δ₃
              = (8 * C₃ / (p : ℝ) ^ δ₃) * Real.sqrt (p : ℝ) := by ring
            _ ≤ (ε' / 8 : ℝ) * Real.sqrt (p : ℝ) :=
                mul_le_mul_of_nonneg_right h8C_div (Real.sqrt_nonneg _)
        have hH_mul := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε' / 16)
        linarith only [hsum_8C, h8C_le, hH_mul]
      have hB_chi_eq : B_chi =
          (∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)) -
          (psiChiFour (U : ℝ) - psiChiFour (p : ℝ)) -
          (B_hyp - B_chi) -
          (∑ k ∈ Finset.Icc 2 K₁,
            chiFourReal k * ArithmeticFunction.vonMangoldt k *
              (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
                ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ)))) := by
        dsimp only [B_hyp]
        linarith only [hhyp]
      rw [hB_chi_eq]
      have htri :
          |(∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)) -
            (psiChiFour (U : ℝ) - psiChiFour (p : ℝ)) -
            (B_hyp - B_chi) -
            (∑ k ∈ Finset.Icc 2 K₁,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
                  ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ))))| ≤
          |∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)| +
          |psiChiFour (U : ℝ) - psiChiFour (p : ℝ)| +
          |B_hyp - B_chi| +
          |∑ k ∈ Finset.Icc 2 K₁,
            chiFourReal k * ArithmeticFunction.vonMangoldt k *
              (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
                ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ)))| := by
        have t1 := abs_sub
          ((∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)) -
            (psiChiFour (U : ℝ) - psiChiFour (p : ℝ)) - (B_hyp - B_chi))
          (∑ k ∈ Finset.Icc 2 K₁,
            chiFourReal k * ArithmeticFunction.vonMangoldt k *
              (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
                ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ))))
        have t2 := abs_sub
          ((∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)) -
            (psiChiFour (U : ℝ) - psiChiFour (p : ℝ)))
          (B_hyp - B_chi)
        have t3 := abs_sub
          (∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ))
          (psiChiFour (U : ℝ) - psiChiFour (p : ℝ))
        linarith only [t1, t2, t3]
      linarith only [htri, hI_abs, hpsi_chi_abs, hB_diff_abs, hchi_frac_n]
    have hS1_eq :
        (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
          ((∑ k ∈ (Finset.Ioc (p / d) (U / d)).filter (fun k ↦ (d * k) % 4 = 1),
              ArithmeticFunction.vonMangoldt k) -
            (H : ℝ) / (2 * (d : ℝ)))) = (A_odd + B_chi) / 2 := by
      have hcongr :
          (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
            ((∑ k ∈ (Finset.Ioc (p / d) (U / d)).filter (fun k ↦ (d * k) % 4 = 1),
                ArithmeticFunction.vonMangoldt k) -
              (H : ℝ) / (2 * (d : ℝ)))) =
          ∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
            (((psiOdd ((U / d : ℕ) : ℝ) - psiOdd ((p / d : ℕ) : ℝ)) - (H : ℝ) / (d : ℝ)) +
              chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((p / d : ℕ) : ℝ))) / 2 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_odd : Odd d := (Finset.mem_filter.mp hd).2
        have hpd_le_Ud : p / d ≤ U / d := Nat.div_le_div_right hp_le_U
        have hproj := (psiOdd_add_and_sub_psiChiFour_eq_mod_four hpd_le_Ud hd_odd).1
        rw [← hproj]
        ring
      rw [hcongr, ← Finset.sum_div, Finset.sum_add_distrib]
    have hS3_eq :
        (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
          ((∑ k ∈ (Finset.Ioc (p / d) (U / d)).filter (fun k ↦ (d * k) % 4 = 3),
              ArithmeticFunction.vonMangoldt k) -
            (H : ℝ) / (2 * (d : ℝ)))) = (A_odd - B_chi) / 2 := by
      have hcongr :
          (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
            ((∑ k ∈ (Finset.Ioc (p / d) (U / d)).filter (fun k ↦ (d * k) % 4 = 3),
                ArithmeticFunction.vonMangoldt k) -
              (H : ℝ) / (2 * (d : ℝ)))) =
          ∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
            (((psiOdd ((U / d : ℕ) : ℝ) - psiOdd ((p / d : ℕ) : ℝ)) - (H : ℝ) / (d : ℝ)) -
              chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((p / d : ℕ) : ℝ))) / 2 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_odd : Odd d := (Finset.mem_filter.mp hd).2
        have hpd_le_Ud : p / d ≤ U / d := Nat.div_le_div_right hp_le_U
        have hproj := (psiOdd_add_and_sub_psiChiFour_eq_mod_four hpd_le_Ud hd_odd).2
        rw [← hproj]
        ring
      rw [hcongr, ← Finset.sum_div, Finset.sum_sub_distrib]
    have hB_bounds := abs_le.mp hB_chi_abs
    rw [hS1_eq, hS3_eq]
    exact split_odd_channels_gt_t192 hH_pos hε'_pos hA_full_gt hA_diff_le hB_bounds.1 hB_bounds.2
  refine ⟨⟨N₀, fun n hn hle ↦ ?_⟩, ⟨N₀, fun n hn hle ↦ ?_⟩⟩
  · by_contra hnot
    have hgt := (hboth n hn hnot).1
    have hH_nn : (0 : ℝ) ≤ (andricaSpan n : ℝ) := by positivity
    have hε_cmp : (1 / 2 - ε) * (andricaSpan n : ℝ) ≤ (1 / 2 - ε') * (andricaSpan n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε'_le_ε]) hH_nn
    linarith only [hle, hgt, hε_cmp]
  · by_contra hnot
    have hgt := (hboth n hn hnot).2
    have hH_nn : (0 : ℝ) ≤ (andricaSpan n : ℝ) := by positivity
    have hε_cmp : (1 / 2 - ε) * (andricaSpan n : ℝ) ≤ (1 / 2 - ε') * (andricaSpan n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε'_le_ε]) hH_nn
    linarith only [hle, hgt, hε_cmp]

end Andrica
