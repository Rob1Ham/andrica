import Andrica.JacobiBuchstabRamifiedDecomposition
import Andrica.MidpointModFourAndSmoothGcdRigidity
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Task `T190` — Prime-Cofactor Uniqueness (`11 ≤ p_n`), Universal `0 ≤ J(m)` & Logarithmic Jacobi–Chebyshev Hyperbola

Isolated Neon proof task (`Andrica/Tasks/T190_PrimeCofactorUniquenessAndJacobiLogHyperbola.lean`).
Read `Andrica/JacobiDivisorAnnihilatorAndBuchstabGateway.lean` (`jacobiTwoSqDivSum`, `jacobiTwoSqDivSum_mul_two_and_prime_eval`),
`Andrica/MidpointModFourAndSmoothGcdRigidity.lean` (`jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three`),
`Andrica/ChiFourTwistedHyperbolaAndOneModFourBounds.lean` (`chiFourReal_mul_and_period_four_sum`), and
`Andrica/UnconditionalShortIntervalJacobiAsymptotic.lean` (`exists_short_interval_jacobi_and_odd_asymptotic`) first!

In `research/scratch/wave38_gate0_t175_t178_master.py`, T177 tests the logarithmic convolution on
20,000 odd integers through 39,999 and cofactor uniqueness at prime starts in `[11, 200000)` plus five selected starts.

### Exact Step-by-Step Proof Blueprint:
1. **`T190.1` (`unique_prime_cofactor_le_sqrt_succ_of_mem_counterexampleInterval`)**:
   For `11 ≤ nthPrime n` and `m ∈ counterexampleInterval n`, at most `1` divisor `d ∈ [1, Nat.sqrt (nthPrime n) + 1]`
   has `(m / d).Prime`!
   *25-Line Proof*:
   - Use `Finset.card_le_one_iff`: suppose `d₁, d₂ ∈ ...`, and assume by contradiction `d₁ ≠ d₂` (`wlog d₁ < d₂` or symmetric).
   - Set `p := nthPrime n`, `s := Nat.sqrt p` (`since 11 ≤ p`, `3 ≤ s` by `Nat.le_sqrt'.mpr` since `3 ^ 2 = 9 ≤ 11`, and `s ^ 2 ≤ p < m`!),
     `q₁ := m / d₁`, `q₂ := m / d₂` (`q₁.Prime`, `q₂.Prime`, `d₁ * q₁ = m`, `d₂ * q₂ = m`).
   - Since `d₁ ≠ d₂` and `0 < q₁`, `q₁ ≠ q₂` (`else d₁ * q₁ = d₂ * q₁ ⟹ d₁ = d₂`).
   - Since `q₁.Prime`, `q₂.Prime`, and `q₁ ≠ q₂`, `Nat.Coprime q₁ q₂` (`(Nat.coprime_primes hq₁ hq₂).mpr hne`),
     so `q₁ * q₂ ∣ m` (`Nat.Coprime.mul_dvd_of_dvd_of_dvd`). Write `m = (q₁ * q₂) * c` with `1 ≤ c` (`since 0 < m`).
   - Multiply `d₁ * q₁ = m` and `d₂ * q₂ = m`:
     `(d₁ * d₂) * (q₁ * q₂) = m * m = (c * m) * (q₁ * q₂)`, so cancelling `0 < q₁ * q₂` gives **`d₁ * d₂ = c * m`**!
   - If `2 ≤ c`: `d₁ * d₂ ≤ (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 < 2 * s ^ 2 ≤ 2 * p < 2 * m ≤ c * m = d₁ * d₂` (`since 3 ≤ s`), impossible!
   - Hence `c = 1`, so **`m = q₁ * q₂`**, which forces **`d₁ = q₂`** and **`d₂ = q₁`** (`both prime and ≤ s + 1`, with `q₁ ≠ q₂`)!
   - Now eliminate `c = 1`: WLOG `q₁ < q₂` (`or split q₁ < q₂ ∨ q₂ < q₁`).
     * If `q₂ ≤ s`: then `q₁ ≤ s - 1`, so `m = q₁ * q₂ ≤ (s - 1) * s < s ^ 2 ≤ p < m`, contradiction!
     * If `q₂ = s + 1`: since `q₂.Prime` and `3 ≤ s` (`so 4 ≤ s + 1`), `s + 1` is an odd prime (`q₂ % 2 = 1` via `hq₂.eq_two_or_odd`),
       so **`s` is EVEN with `3 ≤ s`** (`s % 2 = 0` and `s ≠ 2`), hence **`¬ s.Prime`** (`if hs : s.Prime`, `hs.eq_two_or_odd` contradicts `s ≠ 2` and `s % 2 = 0`)!
       Since `q₁.Prime` and `q₁ < s + 1` and `q₁ ≠ s`, we get **`q₁ ≤ s - 1`**, so `m = q₁ * q₂ ≤ (s - 1) * (s + 1) = s ^ 2 - 1 < s ^ 2 ≤ p < m`, contradiction!

2. **`T190.2` (`jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq`)**:
   - **Part 1 (`∀ m : ℕ, 0 ≤ jacobiTwoSqDivSum m`)**:
     Induct on `m` via `Nat.recOnPosPrimePosCoprime`:
     * `zero` / `one`: `0 ≤ 0`, `0 ≤ 1`.
     * `coprime`: `mul_nonneg` via `jacobiTwoSqDivSum_mul_two_and_prime_eval.1`.
     * `prime_pow p k hp hk`: `Nat.divisors_prime_pow hp k` rewrites `jacobiTwoSqDivSum (p ^ k) = ∑ j ∈ Finset.range (k + 1), (chiFourReal p) ^ j`:
       - `p = 2`: sum is `1 ≥ 0`.
       - `p % 4 = 1`: `chiFourReal p = 1`, sum is `k + 1 ≥ 0`.
       - `p % 4 = 3`: `chiFourReal p = -1`, partial sum of `(-1) ^ j` on `Finset.range (k + 1)` is `1` (even `k`) or `0` (odd `k`) by induction on `k` — always `≥ 0`!
   - **Part 2 (`Odd m → J(m) * log m = 2 * ∑_{d ∣ m, (m / d) % 4 = 1} J(d) * Λ(m / d)`)**:
     In `ArithmeticFunction ℝ`, let `χA := ⟨fun n ↦ chiFourReal n, by simp [chiFourReal]⟩`, `ζR := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)`,
     `ΛA := ArithmeticFunction.vonMangoldt`, `χΛA := ⟨fun n ↦ chiFourReal n * ΛA n, by simp⟩`.
     * For every `d ∣ m` (`Odd m ⟹ Odd (m / d)`), `2 * (if (m / d) % 4 = 1 then 1 else 0) = 1 + chiFourReal (m / d)`, so
       `RHS = ((χA * ζR) * ΛA) m + ((χA * ζR) * χΛA) m` (`using Nat.sum_divisorsAntidiagonal`!).
     * `((χA * ζR) * ΛA) m = (χA * (ζR * ΛA)) m = (χA * ArithmeticFunction.log) m = ∑_{x ∈ m.divisorsAntidiagonal} chiFourReal x.1 * Real.log x.2`.
     * `((χA * ζR) * χΛA) m = (ζR * (χA * χΛA)) m` (`by mul_comm χA ζR, mul_assoc`), and `(χA * χΛA) b = chiFourReal b * Real.log b`
       (`since chiFourReal u * chiFourReal v = chiFourReal (u * v) = chiFourReal b`), so swapping `(x.1, x.2) ↦ (x.2, x.1)` on
       `m.divisorsAntidiagonal` gives `∑_{x ∈ m.divisorsAntidiagonal} chiFourReal x.1 * Real.log x.1`!
     * Adding the two sums combines `Real.log x.2 + Real.log x.1 = Real.log m` (`Real.log_mul`), yielding `J(m) * Real.log m`!

3. **`T190.3` (`sum_odd_jacobiTwoSqDivSum_mul_log_hyperbola_split`)**:
   - Rewrite each `m ∈ (counterexampleInterval n).filter Odd` using `T190.2.2`, convert `d ∈ m.divisors.filter ...` to `(d, k) ∈ m.divisorsAntidiagonal`
     (`Odd d` and `k % 4 = 1`), and biject `(m, (d, k))` with `{(d, k) : Odd d ∧ k % 4 = 1 ∧ nthPrime n < d * k ∧ d * k ≤ counterexampleUpper n}`!
   - Partition `(d, k)` into `k ≤ K` and `K < k` (`Finset.sum_filter_add_sum_filter_not`):
     * `k ≤ K`: `k ∈ (Finset.Icc 1 K).filter (· % 4 = 1)` and `d ∈ (Finset.Ioc (nthPrime n / k) (counterexampleUpper n / k)).filter Odd`.
     * `K < k`: `1 ≤ d ≤ counterexampleUpper n / K` (`since d * K < d * k ≤ U_n` and `1 ≤ K`), `Odd d`, and
       `k ∈ (Finset.Ioc (max K (nthPrime n / d)) (counterexampleUpper n / d)).filter (· % 4 = 1)`.
       Now split `Odd d` into `d % 4 = 1` vs `d % 4 = 3`: for EVERY `d` with `d % 4 = 3`, **`jacobiTwoSqDivSum d = 0`** by
       `jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three` (`T174.1`)! Hence only `d % 4 = 1` survives!

4. **`T190.4` (`exists_odd_jacobi_log_short_interval_asymptotic`)**:
   - Write `J(m) * log m = J(m) * log p_n + J(m) * log (m / p_n)` for `m ∈ I_n` (`p_n = nthPrime n ≥ 2`, `log p_n ≥ log 2 > 0`).
   - Bound `|(∑ J(m)) * log p_n - (π / 8) H * log p_n| ≤ C₀ * p_n ^ (23 / 48) * log p_n` via `exists_short_interval_jacobi_and_odd_asymptotic` (`T168.4`).
   - Since `0 ≤ J(m)` (`T190.2.1`) and `1 < (m : ℝ) / p_n ≤ 1 + (H : ℝ) / p_n`, `0 ≤ Real.log ((m : ℝ) / p_n) ≤ (H : ℝ) / p_n`
     (`Real.log_le_sub_one_of_pos`), so `0 ≤ ∑ J(m) * log (m / p_n) ≤ (H / p_n) * ∑ J(m) = O(1) ≤ C₁ * p_n ^ (23 / 48) * log p_n`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T190.1 (Short-Interval Prime-Cofactor Uniqueness for `11 ≤ p_n`)**:
Every `m ∈ counterexampleInterval n` (`11 ≤ nthPrime n`) has at most `1` divisor `d ≤ ⌊√p_n⌋ + 1` with `(m / d).Prime`. -/
theorem unique_prime_cofactor_le_sqrt_succ_of_mem_counterexampleInterval {n m : ℕ}
    (hp11 : 11 ≤ nthPrime n) (hm : m ∈ counterexampleInterval n) :
    ((Finset.Icc 1 (Nat.sqrt (nthPrime n) + 1)).filter
      (fun d ↦ d ∣ m ∧ (m / d).Prime)).card ≤ 1 := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hs3 : 3 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hs2 : s ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le p
  have hmI := Finset.mem_Ioc.mp hm
  have hpm : p < m := hmI.1
  have aux : ∀ d₁ d₂ : ℕ,
      d₁ ∈ (Finset.Icc 1 (s + 1)).filter (fun d ↦ d ∣ m ∧ (m / d).Prime) →
      d₂ ∈ (Finset.Icc 1 (s + 1)).filter (fun d ↦ d ∣ m ∧ (m / d).Prime) →
      d₁ < d₂ → False := by
    intro d₁ d₂ hd₁ hd₂ hlt
    rw [Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
    rcases hd₁ with ⟨⟨hd₁_1, hd₁_le⟩, hd₁_dvd, hq₁⟩
    rcases hd₂ with ⟨⟨hd₂_1, hd₂_le⟩, hd₂_dvd, hq₂⟩
    set q₁ := m / d₁
    set q₂ := m / d₂
    have hmul₁ : d₁ * q₁ = m := Nat.mul_div_cancel' hd₁_dvd
    have hmul₂ : d₂ * q₂ = m := Nat.mul_div_cancel' hd₂_dvd
    have hq_ne : q₁ ≠ q₂ := by
      intro heq
      have hmul_eq : d₁ * q₁ = d₂ * q₁ := by rw [hmul₁, ← hmul₂, heq]
      have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hq₁.pos hmul_eq
      omega
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hq_ne
    have hq₁_dvd : q₁ ∣ m := ⟨d₁, by linarith only [hmul₁]⟩
    have hq₂_dvd : q₂ ∣ m := ⟨d₂, by linarith only [hmul₂]⟩
    have hprod_dvd : q₁ * q₂ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hq₁_dvd hq₂_dvd
    rcases hprod_dvd with ⟨c, hc⟩
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · simp at hc; omega
      · exact hpos
    have hd_prod : d₁ * d₂ = c * m := by
      have hmul_prod : (d₁ * d₂) * (q₁ * q₂) = (c * m) * (q₁ * q₂) := by
        calc (d₁ * d₂) * (q₁ * q₂)
            = (d₁ * q₁) * (d₂ * q₂) := by ring
          _ = m * m := by rw [hmul₁, hmul₂]
          _ = ((q₁ * q₂) * c) * m := by rw [← hc]
          _ = (c * m) * (q₁ * q₂) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hq₁.pos hq₂.pos) hmul_prod
    have hc_eq : c = 1 := by
      by_contra hc_ne
      have hc2 : 2 ≤ c := by omega
      have hd₁_le_s : d₁ ≤ s := by omega
      have h1 : d₁ * d₂ ≤ s * (s + 1) := Nat.mul_le_mul hd₁_le_s hd₂_le
      have h2 : 2 * s ^ 2 < 2 * m := by nlinarith only [hs2, hpm]
      have h3 : 2 * m ≤ c * m := Nat.mul_le_mul_right m hc2
      nlinarith only [hs3, hd_prod, h1, h2, h3]
    rw [hc_eq, mul_one] at hc
    have hd₁_eq : d₁ = q₂ := by
      have hmul_eq : d₁ * q₁ = q₂ * q₁ := by rw [hmul₁, hc, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hq₁.pos hmul_eq
    have hd₂_eq : d₂ = q₁ := by
      have hmul_eq : d₂ * q₂ = q₁ * q₂ := by rw [hmul₂, hc]
      exact Nat.eq_of_mul_eq_mul_right hq₂.pos hmul_eq
    have hq₂_lt_q₁ : q₂ < q₁ := by omega
    have hq₁_le : q₁ ≤ s + 1 := by omega
    by_cases hq₁_s : q₁ ≤ s
    · have hq₂_le : q₂ ≤ s := by omega
      have hm_le : q₁ * q₂ ≤ s * s := Nat.mul_le_mul hq₁_s hq₂_le
      rw [← sq] at hm_le
      omega
    · have hq₁_eq : q₁ = s + 1 := by omega
      have hq₁_odd : q₁ % 2 = 1 := hq₁.eq_two_or_odd.resolve_left (by omega)
      have hs_even : s % 2 = 0 := by omega
      have hs_not_prime : ¬ s.Prime := by
        intro hsP
        rcases hsP.eq_two_or_odd with h2 | hodd <;> omega
      have hq₂_ne_s : q₂ ≠ s := fun h ↦ hs_not_prime (h ▸ hq₂)
      have hq₂_lt_s : q₂ + 1 ≤ s := by omega
      have hmul_lt : m + 1 ≤ s ^ 2 := by
        rw [hc, hq₁_eq]
        nlinarith only [hq₂_lt_s, hs3]
      omega
  refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ ↦ ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux d₁ d₂ hd₁ hd₂ h
  · exact aux d₂ d₁ hd₂ hd₁ h

private lemma chiFourReal_pow (p k : ℕ) : chiFourReal (p ^ k) = (chiFourReal p) ^ k := by
  induction k with
  | zero => simp [chiFourReal]
  | succ k ih => rw [pow_succ, chiFourReal_mul_and_period_four_sum.1, ih, pow_succ]

private lemma sum_neg_one_pow_range_nonneg (k : ℕ) :
    (0 : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j := by
  have h : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j) = if Even k then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by
          rcases hk with ⟨r, rfl⟩
          exact Nat.not_even_iff_odd.mpr ⟨r, by ring⟩
        have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
          rw [pow_succ, hk.neg_one_pow]
          ring
        simp [hk, hk1, hpow]
      · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
        have hk1 : Even (k + 1) := by
          rcases hk_odd with ⟨r, rfl⟩
          exact ⟨r + 1, by ring⟩
        have hpow : (-1 : ℝ) ^ (k + 1) = 1 := hk1.neg_one_pow
        simp [hk, hk1, hpow]
  rw [h]
  split_ifs <;> norm_num

/-- **T190.2 (Universal Nonnegativity `0 ≤ J(m)` & Exact Odd Logarithmic `1 (mod 4)` Jacobi Convolution)**:
`0 ≤ jacobiTwoSqDivSum m` for all `m : ℕ`, and for all odd `m`,
`J(m) * log m = 2 * ∑_{d ∣ m, (m / d) % 4 = 1} J(d) * Λ(m / d)`. -/
theorem jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq :
    (∀ m : ℕ, 0 ≤ jacobiTwoSqDivSum m) ∧
    (∀ m : ℕ, Odd m →
      jacobiTwoSqDivSum m * Real.log (m : ℝ) =
        2 * ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
          jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d)) := by
  have hnonneg : ∀ m : ℕ, 0 ≤ jacobiTwoSqDivSum m := by
    intro m
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => simp [jacobiTwoSqDivSum]
    | one => simp [jacobiTwoSqDivSum, chiFourReal]
    | coprime a b _ _ hcop ha hb =>
      rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.1 a b hcop]
      exact mul_nonneg ha hb
    | prime_pow p k hp _ =>
      unfold jacobiTwoSqDivSum
      rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, chiFourReal_pow]
      by_cases hp2 : p = 2
      · subst hp2
        have hchi2 : chiFourReal 2 = 0 := by simp [chiFourReal]
        rw [hchi2]
        exact Finset.sum_nonneg fun j _ ↦ by positivity
      · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
        have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hp4 with h1 | h3
        · have hchi : chiFourReal p = 1 := by simp [chiFourReal, hp_odd, h1]
          rw [hchi]
          exact Finset.sum_nonneg fun j _ ↦ by positivity
        · have hchi : chiFourReal p = -1 := by simp [chiFourReal, hp_odd, h3]
          rw [hchi]
          exact sum_neg_one_pow_range_nonneg k
  refine ⟨hnonneg, ?_⟩
  intro m hm_odd
  let χA : ArithmeticFunction ℝ := ⟨fun n ↦ chiFourReal n, by simp [chiFourReal]⟩
  let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let ΛA : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
  let χΛA : ArithmeticFunction ℝ := ⟨fun n ↦ chiFourReal n * ΛA n, by simp [chiFourReal]⟩
  have hχζ : ∀ d : ℕ, (χA * ζR) d = jacobiTwoSqDivSum d := by
    intro d
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ χA a * ζR b)]
    by_cases hd0 : d = 0
    · subst hd0; simp [jacobiTwoSqDivSum]
    · unfold jacobiTwoSqDivSum
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_le : x ≤ d := Nat.divisor_le hx
      have hx_pos : 0 < x := Nat.pos_of_mem_divisors hx
      have hdx0 : d / x ≠ 0 := Nat.ne_of_gt (Nat.div_pos hx_le hx_pos)
      have hζ1 : ζR (d / x) = 1 := by simp [ζR, ArithmeticFunction.natCoe_apply, hdx0]
      change χA x * ζR (d / x) = chiFourReal x
      rw [hζ1, mul_one]
      rfl
  have h_rhs :
      2 * ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
          jacobiTwoSqDivSum d * ΛA (m / d) =
        ((χA * ζR) * ΛA) m + ((χA * ζR) * χΛA) m := by
    rw [Finset.sum_filter, Finset.mul_sum]
    have hterm : ∀ d ∈ m.divisors,
        2 * (if (m / d) % 4 = 1 then jacobiTwoSqDivSum d * ΛA (m / d) else 0) =
          jacobiTwoSqDivSum d * ΛA (m / d) +
            jacobiTwoSqDivSum d * (chiFourReal (m / d) * ΛA (m / d)) := by
      intro d hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hq_odd : Odd (m / d) := (Nat.odd_mul.mp (Nat.mul_div_cancel' hd_dvd ▸ hm_odd)).2
      have hq_mod2 : (m / d) % 2 = 1 := Nat.odd_iff.mp hq_odd
      have hq_mod4 : (m / d) % 4 = 1 ∨ (m / d) % 4 = 3 := by omega
      rcases hq_mod4 with h1 | h3
      · have hchi : chiFourReal (m / d) = 1 := by simp [chiFourReal, hq_mod2, h1]
        simp [h1, hchi]
        ring
      · have hchi : chiFourReal (m / d) = -1 := by simp [chiFourReal, hq_mod2, h3]
        simp [h3, hchi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun a b ↦ (χA * ζR) a * ΛA b)]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [hχζ d]
    · rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun a b ↦ (χA * ζR) a * χΛA b)]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [hχζ d]; rfl
  have hterm1 : ((χA * ζR) * ΛA) m =
      ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.1 * Real.log (x.2 : ℝ) := by
    rw [mul_assoc]
    have hζΛ : ζR * ΛA = ArithmeticFunction.log := ArithmeticFunction.zeta_mul_vonMangoldt
    rw [hζΛ, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [χA, ArithmeticFunction.log_apply]
  have hχχΛ : ∀ b : ℕ, (χA * χΛA) b = chiFourReal b * Real.log (b : ℝ) := by
    intro b
    rw [ArithmeticFunction.mul_apply]
    have hmul : ∑ y ∈ b.divisorsAntidiagonal, χA y.1 * χΛA y.2 =
        ∑ y ∈ b.divisorsAntidiagonal, chiFourReal b * ΛA y.2 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_eq : y.1 * y.2 = b := (Nat.mem_divisorsAntidiagonal.mp hy).1
      change chiFourReal y.1 * (chiFourReal y.2 * ΛA y.2) = chiFourReal b * ΛA y.2
      rw [← mul_assoc, ← chiFourReal_mul_and_period_four_sum.1, hy_eq]
    rw [hmul, ← Finset.mul_sum, Nat.sum_divisorsAntidiagonal' (fun _ b ↦ ΛA b),
      ArithmeticFunction.vonMangoldt_sum]
  have hterm2 : ((χA * ζR) * χΛA) m =
      ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.1 * Real.log (x.1 : ℝ) := by
    have hassoc : (χA * ζR) * χΛA = ζR * (χA * χΛA) := by rw [mul_comm χA ζR, mul_assoc]
    rw [hassoc, ArithmeticFunction.mul_apply]
    have h1 : ∑ x ∈ m.divisorsAntidiagonal, ζR x.1 * (χA * χΛA) x.2 =
        ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.2 * Real.log (x.2 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x.1 ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
      have hζ1 : ζR x.1 = 1 := by simp [ζR, ArithmeticFunction.natCoe_apply, hx1]
      rw [hζ1, one_mul, hχχΛ]
    rw [h1]
    conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal]
    rw [Finset.sum_map]
    rfl
  rw [h_rhs, hterm1, hterm2, ← Finset.sum_add_distrib]
  have hcombine :
      ∑ x ∈ m.divisorsAntidiagonal,
          (chiFourReal x.1 * Real.log (x.2 : ℝ) + chiFourReal x.1 * Real.log (x.1 : ℝ)) =
        ∑ x ∈ m.divisorsAntidiagonal, chiFourReal x.1 * Real.log (m : ℝ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
    have hx2 : (x.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx)
    have hmul_eq : (x.1 : ℝ) * (x.2 : ℝ) = (m : ℝ) := by
      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1
    rw [← mul_add, add_comm (Real.log (x.2 : ℝ)), ← Real.log_mul hx1 hx2, hmul_eq]
  rw [hcombine, ← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (fun a _ ↦ chiFourReal a)]
  rfl

/-- **T190.3 (Exact `K`-Truncated Short-Interval Logarithmic Jacobi–Chebyshev Hyperbola Identity)**:
Splits `∑_{m ∈ I_n, Odd m} J(m) log m` at arbitrary `1 ≤ K` into `k ≤ K` (`k % 4 = 1` Chebyshev × short-interval odd Jacobi)
plus `d ≤ U_n / K` (**purely `d % 4 = 1`** Jacobi × short-interval `1 (mod 4)` Chebyshev, since `J(d) = 0` for all `d % 4 = 3`!). -/
theorem sum_odd_jacobiTwoSqDivSum_mul_log_hyperbola_split (n : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (∑ m ∈ (counterexampleInterval n).filter Odd,
      jacobiTwoSqDivSum m * Real.log (m : ℝ)) =
    2 * (∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k % 4 = 1),
      ArithmeticFunction.vonMangoldt k *
        ∑ d ∈ (Finset.Ioc (nthPrime n / k) (counterexampleUpper n / k)).filter Odd,
          jacobiTwoSqDivSum d) +
    2 * (∑ d ∈ (Finset.Icc 1 (counterexampleUpper n / K)).filter (fun d ↦ d % 4 = 1),
      jacobiTwoSqDivSum d *
        ∑ k ∈ (Finset.Ioc (max K (nthPrime n / d)) (counterexampleUpper n / d)).filter
            (fun k ↦ k % 4 = 1),
          ArithmeticFunction.vonMangoldt k) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hlhs_log :
      (∑ m ∈ (counterexampleInterval n).filter Odd,
          jacobiTwoSqDivSum m * Real.log (m : ℝ)) =
        2 * ∑ m ∈ (counterexampleInterval n).filter Odd,
          ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
            jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq.2 m (Finset.mem_filter.mp hm).2
  set S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
      (fun dk ↦ Odd dk.1 ∧ dk.2 % 4 = 1 ∧ p < dk.1 * dk.2 ∧ dk.1 * dk.2 ≤ U)
  have hS_eq :
      (∑ m ∈ (counterexampleInterval n).filter Odd,
          ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
            jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d)) =
        ∑ dk ∈ S, jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ (x.2, x.1 / x.2)) (fun dk ↦ ⟨dk.1 * dk.2, dk.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc,
        Nat.mem_divisors] at hx
      rcases hx with ⟨⟨⟨hpm, hmU⟩, hm_odd⟩, ⟨hd_dvd, hm0⟩, hmod1⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hd0 ↦ by simp [hd0] at hd_dvd; omega)
      have hdU : d ≤ U := le_trans (Nat.le_of_dvd (by omega) hd_dvd) hmU
      have hk_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      have hk_pos : 1 ≤ m / d := by
        rcases Nat.eq_zero_or_pos (m / d) with h0 | hpos
        · rw [h0, mul_zero] at hk_eq; omega
        · exact hpos
      have hkU : m / d ≤ U := by nlinarith only [hd_pos, hk_eq, hmU]
      have hd_odd : Odd d := (Nat.odd_mul.mp (hk_eq ▸ hm_odd)).1
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hd_pos, hdU⟩, ⟨hk_pos, hkU⟩⟩, hd_odd, hmod1, by omega, by omega⟩
    · rintro ⟨d, k⟩ hdk
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨hd1, hdU⟩, ⟨hk1, hkU⟩⟩, hd_odd, hk_mod1, hlt, hle⟩
      have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
      have hmul_odd : Odd (d * k) := hd_odd.mul hk_odd
      have hmul0 : d * k ≠ 0 := by omega
      simp only [Finset.mem_sigma, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc,
        Nat.mem_divisors]
      refine ⟨⟨⟨hlt, hle⟩, hmul_odd⟩, ⟨⟨⟨k, rfl⟩, hmul0⟩, ?_⟩⟩
      rw [Nat.mul_div_cancel_left k hd1]
      exact hk_mod1
    · rintro ⟨m, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      exact Sigma.ext (Nat.mul_div_cancel' hx.2.1.1) (by simp)
    · rintro ⟨d, k⟩ hdk
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      exact Prod.ext rfl (Nat.mul_div_cancel_left k hdk.1.1.1)
    · intro x _
      rfl
  have hsplit :
      (∑ dk ∈ S, jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2) =
        (∑ dk ∈ S.filter (fun dk ↦ dk.2 ≤ K),
            jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2) +
          ∑ dk ∈ S.filter (fun dk ↦ ¬ dk.2 ≤ K),
            jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2 :=
    (Finset.sum_filter_add_sum_filter_not S (fun dk ↦ dk.2 ≤ K) _).symm
  have hpart1 :
      (∑ dk ∈ S.filter (fun dk ↦ dk.2 ≤ K),
          jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2) =
        ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k % 4 = 1),
          ArithmeticFunction.vonMangoldt k *
            ∑ d ∈ (Finset.Ioc (p / k) (U / k)).filter Odd, jacobiTwoSqDivSum d := by
    have hmul_sum :
        (∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k % 4 = 1),
            ArithmeticFunction.vonMangoldt k *
              ∑ d ∈ (Finset.Ioc (p / k) (U / k)).filter Odd, jacobiTwoSqDivSum d) =
          ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k % 4 = 1),
            ∑ d ∈ (Finset.Ioc (p / k) (U / k)).filter Odd,
              ArithmeticFunction.vonMangoldt k * jacobiTwoSqDivSum d := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    rw [hmul_sum, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun dk ↦ ⟨dk.2, dk.1⟩) (fun x ↦ (x.2, x.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hdk
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨⟨hd1, hdU⟩, ⟨hk1, hkU⟩⟩, hd_odd, hk_mod1, hlt, hle⟩, hkK⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      refine ⟨⟨⟨hk1, hkK⟩, hk_mod1⟩, ⟨⟨?_, ?_⟩, hd_odd⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hk1).mpr hlt
      · exact (Nat.le_div_iff_mul_le hk1).mpr hle
    · rintro ⟨k, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨⟨hk1, hkK⟩, hk_mod1⟩, ⟨⟨hpk, hdUk⟩, hd_odd⟩⟩
      have hlt : p < d * k := (Nat.div_lt_iff_lt_mul hk1).mp hpk
      have hle : d * k ≤ U := (Nat.le_div_iff_mul_le hk1).mp hdUk
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · simp at hlt
        · exact hpos
      have hdU : d ≤ U := by nlinarith only [hk1, hle]
      have hkU : k ≤ U := by nlinarith only [hd1, hle]
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hd1, hdU⟩, ⟨hk1, hkU⟩⟩, hd_odd, hk_mod1, hlt, hle⟩, hkK⟩
    · intro dk _; rfl
    · intro x _; rfl
    · intro dk _; exact mul_comm _ _
  set S₂ := S.filter (fun dk ↦ ¬ dk.2 ≤ K)
  have hsplit2 :
      (∑ dk ∈ S₂, jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2) =
        (∑ dk ∈ S₂.filter (fun dk ↦ dk.1 % 4 = 1),
            jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2) +
          ∑ dk ∈ S₂.filter (fun dk ↦ ¬ dk.1 % 4 = 1),
            jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2 :=
    (Finset.sum_filter_add_sum_filter_not S₂ (fun dk ↦ dk.1 % 4 = 1) _).symm
  have hzero2 :
      (∑ dk ∈ S₂.filter (fun dk ↦ ¬ dk.1 % 4 = 1),
          jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2) = 0 := by
    refine Finset.sum_eq_zero fun dk hdk ↦ ?_
    simp only [Finset.mem_filter, S₂, S] at hdk
    have hd_odd : Odd dk.1 := hdk.1.1.2.1
    have hd_mod2 : dk.1 % 2 = 1 := Nat.odd_iff.mp hd_odd
    have hd_ne1 : dk.1 % 4 ≠ 1 := hdk.2
    have hd_mod3 : dk.1 % 4 = 3 := by omega
    rw [jacobiTwoSqDivSum_eq_zero_of_mod_four_eq_three hd_mod3, zero_mul]
  have hpart2 :
      (∑ dk ∈ S₂.filter (fun dk ↦ dk.1 % 4 = 1),
          jacobiTwoSqDivSum dk.1 * ArithmeticFunction.vonMangoldt dk.2) =
        ∑ d ∈ (Finset.Icc 1 (U / K)).filter (fun d ↦ d % 4 = 1),
          jacobiTwoSqDivSum d *
            ∑ k ∈ (Finset.Ioc (max K (p / d)) (U / d)).filter (fun k ↦ k % 4 = 1),
              ArithmeticFunction.vonMangoldt k := by
    have hmul_sum :
        (∑ d ∈ (Finset.Icc 1 (U / K)).filter (fun d ↦ d % 4 = 1),
            jacobiTwoSqDivSum d *
              ∑ k ∈ (Finset.Ioc (max K (p / d)) (U / d)).filter (fun k ↦ k % 4 = 1),
                ArithmeticFunction.vonMangoldt k) =
          ∑ d ∈ (Finset.Icc 1 (U / K)).filter (fun d ↦ d % 4 = 1),
            ∑ k ∈ (Finset.Ioc (max K (p / d)) (U / d)).filter (fun k ↦ k % 4 = 1),
              jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt k := by
      refine Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _
    rw [hmul_sum, Finset.sum_sigma']
    refine Finset.sum_nbij' (fun dk ↦ ⟨dk.1, dk.2⟩) (fun x ↦ (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hdk
      simp only [Finset.mem_filter, S₂, S, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨⟨⟨hd1, hdU⟩, ⟨hk1, hkU⟩⟩, _, hk_mod1, hlt, hle⟩, hnotK⟩, hd_mod1⟩
      have hdK : d * K ≤ U := by nlinarith only [hd1, hnotK, hle]
      have hdUK : d ≤ U / K := (Nat.le_div_iff_mul_le hK).mpr hdK
      have hpd : p / d < k := (Nat.div_lt_iff_lt_mul hd1).mpr (by linarith only [hlt])
      have hkUd : k ≤ U / d := (Nat.le_div_iff_mul_le hd1).mpr (by linarith only [hle])
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, max_lt_iff]
      exact ⟨⟨⟨hd1, hdUK⟩, hd_mod1⟩, ⟨⟨⟨by omega, hpd⟩, hkUd⟩, hk_mod1⟩⟩
    · rintro ⟨d, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
        max_lt_iff] at hx
      rcases hx with ⟨⟨⟨hd1, hdUK⟩, hd_mod1⟩, ⟨⟨⟨hKk, hpd⟩, hkUd⟩, hk_mod1⟩⟩
      have hdK : d * K ≤ U := (Nat.le_div_iff_mul_le hK).mp hdUK
      have hdU : d ≤ U := by nlinarith only [hK, hdK]
      have hlt : p < d * k := by
        have := (Nat.div_lt_iff_lt_mul hd1).mp hpd
        linarith only [this]
      have hle : d * k ≤ U := by
        have := (Nat.le_div_iff_mul_le hd1).mp hkUd
        linarith only [this]
      have hk1 : 1 ≤ k := by omega
      have hkU : k ≤ U := by nlinarith only [hd1, hle]
      have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
      simp only [Finset.mem_filter, S₂, S, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨⟨hd1, hdU⟩, ⟨hk1, hkU⟩⟩, hd_odd, hk_mod1, hlt, hle⟩, by omega⟩, hd_mod1⟩
    · intro dk _; rfl
    · intro x _; rfl
    · intro dk _; rfl
  rw [hlhs_log, hS_eq, hsplit, hpart1, hsplit2, hzero2, add_zero, hpart2, mul_add]

/-- **T190.4 (Unconditional `(π / 8) * H * log p_n + O(p_n^{23/48} log p_n)` Short-Interval Jacobi–Log Asymptotic)**:
Evaluates the LHS of `T190.3` unconditionally across all `n : ℕ` with zero GRH assumptions. -/
theorem exists_odd_jacobi_log_short_interval_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∑ m ∈ (counterexampleInterval n).filter Odd,
        jacobiTwoSqDivSum m * Real.log (m : ℝ)) -
        (Real.pi / 8) * (andricaSpan n : ℝ) * Real.log (nthPrime n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) * Real.log (nthPrime n : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_short_interval_jacobi_and_odd_asymptotic
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₀ + 3 * (3 + C₀) / Real.log 2 + 1, by positivity, fun n ↦ ?_⟩
  set p := nthPrime n
  set H := andricaSpan n
  set U := counterexampleUpper n
  set I_odd := (counterexampleInterval n).filter Odd
  set S_odd := ∑ m ∈ I_odd, jacobiTwoSqDivSum m
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hlog2_le : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_ge2
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le
  have hodd_asymp : |S_odd - (Real.pi / 8) * (H : ℝ)| ≤ C₀ * (p : ℝ) ^ (23 / 48 : ℝ) :=
    (hC₀ n).2
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_le : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have h1_le_sqrt : 1 ≤ Real.sqrt (p : ℝ) :=
      (Real.le_sqrt (by norm_num) hp_pos.le).mpr (by linarith only [hp_ge1])
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    linarith only [hfl, h1_le_sqrt]
  have h_rpow_le : (p : ℝ) ^ (23 / 48 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
  have hS_odd_le : S_odd ≤ (3 + C₀) * Real.sqrt (p : ℝ) := by
    have habs := (abs_le.mp hodd_asymp).2
    have hpi8 : Real.pi / 8 ≤ 1 := by linarith only [Real.pi_lt_four]
    have hH_nn : (0 : ℝ) ≤ (H : ℝ) := by positivity
    nlinarith only [habs, hpi8, hH_le, hH_nn, h_rpow_le, hC₀_pos]
  have hdiff_nonneg :
      0 ≤ ∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ)) := by
    refine Finset.sum_nonneg fun m hm ↦ ?_
    have hmI : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
    have hpm : p < m := (Finset.mem_Ioc.mp hmI).1
    have hpmR : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpm.le
    have hJ : 0 ≤ jacobiTwoSqDivSum m := jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq.1 m
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hp_pos hpmR
    exact mul_nonneg hJ (sub_nonneg.mpr hlog_le)
  have hdiff_le :
      (∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ))) ≤
        S_odd * ((H : ℝ) / (p : ℝ)) := by
    have hterm_le : ∀ m ∈ I_odd,
        jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ)) ≤
          jacobiTwoSqDivSum m * ((H : ℝ) / (p : ℝ)) := by
      intro m hm
      have hmI : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
      have hm_mem := Finset.mem_Ioc.mp hmI
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_le_U : (m : ℝ) ≤ (p : ℝ) + (H : ℝ) := by exact_mod_cast (by omega : m ≤ p + H)
      have hJ : 0 ≤ jacobiTwoSqDivSum m := jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq.1 m
      have hlog_div : Real.log (m : ℝ) - Real.log (p : ℝ) = Real.log ((m : ℝ) / (p : ℝ)) :=
        (Real.log_div hm_pos.ne' hp_pos.ne').symm
      have hlog_ub : Real.log ((m : ℝ) / (p : ℝ)) ≤ (H : ℝ) / (p : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hp_pos)
        have h2 : (m : ℝ) / (p : ℝ) - 1 ≤ (H : ℝ) / (p : ℝ) := by
          rw [div_sub_one hp_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith only [hm_le_U]) hp_pos.le
        linarith only [h1, h2]
      rw [hlog_div]
      exact mul_le_mul_of_nonneg_left hlog_ub hJ
    calc (∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ)))
        ≤ ∑ m ∈ I_odd, jacobiTwoSqDivSum m * ((H : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm_le
      _ = S_odd * ((H : ℝ) / (p : ℝ)) := (Finset.sum_mul _ _ _).symm
  have hS_odd_nn : 0 ≤ S_odd :=
    Finset.sum_nonneg fun m _ ↦ jacobiTwoSqDivSum_nonneg_and_odd_mul_log_eq.1 m
  have hSH_le : S_odd * ((H : ℝ) / (p : ℝ)) ≤ 3 * (3 + C₀) := by
    have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hp_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    have hHp_le : (H : ℝ) / (p : ℝ) ≤ 3 / Real.sqrt (p : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hsqrt_pos]
      nlinarith only [hH_le, hsqrt_pos, hp_sq]
    have hmul : S_odd * ((H : ℝ) / (p : ℝ)) ≤ ((3 + C₀) * Real.sqrt (p : ℝ)) * (3 / Real.sqrt (p : ℝ)) :=
      mul_le_mul hS_odd_le hHp_le (by positivity) (by positivity)
    have hsimp : ((3 + C₀) * Real.sqrt (p : ℝ)) * (3 / Real.sqrt (p : ℝ)) = 3 * (3 + C₀) := by
      field_simp [hsqrt_pos.ne']
    linarith only [hmul, hsimp]
  have hdecomp :
      (∑ m ∈ I_odd, jacobiTwoSqDivSum m * Real.log (m : ℝ)) -
          (Real.pi / 8) * (H : ℝ) * Real.log (p : ℝ) =
        (S_odd - (Real.pi / 8) * (H : ℝ)) * Real.log (p : ℝ) +
          ∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ)) := by
    have h1 :
        (∑ m ∈ I_odd, jacobiTwoSqDivSum m * Real.log (m : ℝ)) =
          S_odd * Real.log (p : ℝ) +
            ∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [h1]
    ring
  have h1_le_rpow : 1 ≤ (p : ℝ) ^ (23 / 48 : ℝ) := Real.one_le_rpow hp_ge1 (by norm_num)
  have hconst_le :
      3 * (3 + C₀) ≤ (3 * (3 + C₀) / Real.log 2) * (p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ) := by
    have hfac : 1 ≤ ((p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ)) / Real.log 2 := by
      rw [one_le_div hlog2_pos]
      calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
        _ ≤ (p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul h1_le_rpow hlog2_le hlog2_pos.le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 3 * (3 + C₀))
    linarith only [hmul, show 3 * (3 + C₀) * (((p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ)) / Real.log 2) =
      (3 * (3 + C₀) / Real.log 2) * (p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ) by ring]
  rw [hdecomp]
  calc |(S_odd - (Real.pi / 8) * (H : ℝ)) * Real.log (p : ℝ) +
        ∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ))|
      ≤ |(S_odd - (Real.pi / 8) * (H : ℝ)) * Real.log (p : ℝ)| +
          |∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ))| := abs_add_le _ _
    _ = |S_odd - (Real.pi / 8) * (H : ℝ)| * Real.log (p : ℝ) +
          ∑ m ∈ I_odd, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (p : ℝ)) := by
        rw [abs_mul, abs_of_pos hlogp_pos, abs_of_nonneg hdiff_nonneg]
    _ ≤ (C₀ * (p : ℝ) ^ (23 / 48 : ℝ)) * Real.log (p : ℝ) + 3 * (3 + C₀) := by
        gcongr
        linarith only [hdiff_le, hSH_le]
    _ ≤ (C₀ * (p : ℝ) ^ (23 / 48 : ℝ)) * Real.log (p : ℝ) +
          (3 * (3 + C₀) / Real.log 2) * (p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ) := by
        linarith only [hconst_le]
    _ ≤ (C₀ + 3 * (3 + C₀) / Real.log 2 + 1) * (p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ) := by
        have hnn : 0 ≤ (p : ℝ) ^ (23 / 48 : ℝ) * Real.log (p : ℝ) := by positivity
        nlinarith only [hnn]

end Andrica
