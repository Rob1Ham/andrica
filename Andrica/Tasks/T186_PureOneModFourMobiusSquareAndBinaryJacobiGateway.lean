import Andrica.OddSelbergWeightsAndModFourDivisibility
import Andrica.UnconditionalShortIntervalJacobiAsymptotic
import Mathlib.NumberTheory.ZetaValues

/-!
# Task `T186` — Pure-`1 (mod 4)` Möbius-Square `O(p_n^{95/192})` Divisor Asymptotic & Zero-Correction Binary Jacobi Cofactor Inequality

Isolated Neon proof task (`Andrica/Tasks/T186_PureOneModFourMobiusSquareAndBinaryJacobiGateway.lean`).
Read `Andrica/OddSelbergWeightsAndModFourDivisibility.lean` (`T181.4`: `0 ≤ jacobiTwoSqDivSum m`),
`Andrica/JacobiDivisorAnnihilatorAndBuchstabGateway.lean` (`T167.1`: `jacobiTwoSqDivSum_mul_two_and_prime_eval`), and
`Andrica/UnconditionalShortIntervalJacobiAsymptotic.lean` (`T168.3`–`T168.4`, lines `1425–1618`) first!

Gate-0 verified with **`0` violations** (`v1 = 0, v2 = 0, v3_span = 0, v4 = 0, v_bin = 0`) in
`research/scratch/wave38_gate0_t175_t178_master.py` and `research/scratch/wave39_gate0_and_endgame_synthesis.py`:
Eliminates **100% of `3 (mod 4)` prime contamination** (`both unramified and ramified q^{2a}!`) via Möbius-square
inclusion-exclusion, proving an **unconditional `O(p_n^{95/192})` short-interval pure-`1 (mod 4)` divisor theorem**,
plus the **exact all-`n` zero-correction binary Jacobi cofactor lower bound**!

### Exact Step-by-Step Proof Blueprint:
1. **`T186.1` (`jacobiTwoSqDivSum_three_mod_four_prime_sq_mul`)**:
   - Prove `private lemma exists_eq_pow_mul_not_dvd {q : ℕ} (hq : 2 ≤ q) : ∀ r : ℕ, 1 ≤ r → ∃ a r₀ : ℕ, r = q ^ a * r₀ ∧ ¬ q ∣ r₀`
     by `Nat.strong_induction_on r` (`if q ∣ r, obtain ⟨r', rfl⟩ := hdvd, 1 ≤ r' < q * r', apply ih r'`).
   - Prove `private lemma jacobi_prime_pow_three {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (a : ℕ) : jacobiTwoSqDivSum (q ^ a) = if Even a then 1 else 0`
     via `Nat.divisors_prime_pow hq a`, `chiFourReal q = -1`, and induction on `a`.
   - For `r = 0`: `simp`. For `1 ≤ r`: write `r = q ^ a * r₀` (`¬ q ∣ r₀`), note `q ^ 2 * r = q ^ (a + 2) * r₀`,
     apply `jacobiTwoSqDivSum_mul_two_and_prime_eval.1` (`via (hq.coprime_iff_not_dvd.mpr hnd).pow_left _`),
     and use `Even (a + 2) ↔ Even a`!
2. **`T186.2` (`sum_moebius_sq_three_mod_four_jacobiTwoSqDivSum_eq`)**:
   - Since `Odd m` (`so 1 ≤ m`) and `m ≤ M ^ 2`, any `k` with `k ^ 2 ∣ m` has `1 ≤ k`, `k ^ 2 ≤ m ≤ M ^ 2` (`so k ≤ M`), and `k ∈ m.divisors`.
     Rewrite the domain to `m.divisors.filter (fun k ↦ Squarefree k ∧ (∀ p, p.Prime → p ∣ k → p % 4 = 3) ∧ k ^ 2 ∣ m)`.
   - Prove the identity for all `m : ℕ` with `Odd m` by `Nat.recOnPosPrimePosCoprime`:
     * `zero`: impossible (`¬ Odd 0`). `one`: both sides equal `1`.
     * `prime_pow p e hp he` (`Odd p`, so `p % 4 = 1 ∨ p % 4 = 3`):
       - `p % 4 = 1`: only `k = 1` survives (`if k ≠ 1, k.minFac = p % 4 = 1 ≠ 3`), and `J(p ^ e) = e + 1 = (p ^ e).divisors.card`.
       - `p % 4 = 3`: RHS is `0` (`witness p ∣ p ^ e`). If `e = 1`, only `k = 1` survives with `J(p) = 0`.
         If `2 ≤ e`, the filtered divisors are `{1, p}`, giving `1 * J(p ^ e) + (-1) * J(p ^ (e - 2)) = 0` by `T186.1`!
     * `coprime a b ha hb hab iha ihb`: factor the sum across `(k₁, k₂) ↦ k₁ * k₂` (`just like T181 lines 152–170`),
       using `ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime` and `T167.1`!
3. **`T186.3` (`exists_pure_one_mod_four_divisor_short_interval_asymptotic`)**:
   - Note: for `m ≥ 1`, `(∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1)` automatically implies `Odd m` (`since 2 ∣ m → 2 % 4 = 1`, contradiction)!
   - For `(nthPrime n : ℝ) < (2 : ℝ) ^ (96 : ℝ)` (`or < 4096`), bound trivially by `(U_n - p_n) * U_n + |c_M1| * H ≤ C_small * p_n^{95/192}`.
   - For `4096 ≤ nthPrime n`: apply `T186.2` with `M := Nat.sqrt (counterexampleUpper n) + 1` (`m < (M)^2`), swap `m` and `k`, and split `k` at `K₀ := Nat.floor ((nthPrime n : ℝ) ^ (3 / 8 : ℝ))`:
     * **Main range `1 ≤ k ≤ K₀` (`Odd k`)**:
       Biject `{m ∈ counterexampleInterval n : Odd m ∧ k ^ 2 ∣ m}` via `m = k ^ 2 * r` with `{r ∈ Finset.Ioc (p_n / k ^ 2) (U_n / k ^ 2) : Odd r}`!
       Verify `1 ≤ (p_n / k ^ 2) / 2` (`since k ^ 2 ≤ p_n^{3/4} ≤ p_n / 8` for `p_n ≥ 4096`) and
       `(U_n / k ^ 2 - p_n / k ^ 2 : ℝ) ≤ 3 * Real.sqrt ((p_n / k ^ 2 : ℕ) : ℝ)` (and the `/ 2` version, `exact copy of UnconditionalShortIntervalJacobiAsymptotic.lean lines 1507–1615`, verified with `v3_span = 0` across all `p_n ≥ 4096`!).
       Sum the error `C_odd * ((p_n / k ^ 2 : ℕ) : ℝ) ^ (23 / 48 : ℝ) ≤ C_odd * (p_n : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-(23 / 24 : ℝ))` over `k ∈ Icc 1 K₀`:
       Prove by induction on `K` that `∑ k ∈ Icc 1 K, (k : ℝ) ^ (-(23 / 24 : ℝ)) ≤ 24 * (K : ℝ) ^ (1 / 24 : ℝ)` (`via Mean Value / rpow concavity: (k : ℝ)^(1/24) - (k - 1 : ℝ)^(1/24) ≥ (1/24) * (k : ℝ)^(-23/24)`, or dyadic blocks `∑_{j} 2^j * (2^j)^(-23/24) = ∑_j (2^(1/24))^j` — **10-LINE DYADIC BLOCK PROOF**: on `[2^j, 2^{j+1})`, `k^{-23/24} ≤ (2^j)^{-23/24}`, times `2^j` terms = `(2^j)^{1/24} ≤ K₀^{1/24}`, times `Nat.log 2 K₀ + 1 ≤ C * p_n^ε`? Wait: `23/48 + (3/8)*(1/24) = 95/192` EXACTLY without extra log if you sum the geometric series `∑_{j=0}^L (2^{1/24})^j = ((2^{1/24})^{L+1} - 1) / (2^{1/24} - 1) ≤ C_geo * (2^L)^{1/24} ≤ C_geo * K₀^{1/24}`!! **YES!! GEOMETRIC SERIES OF `(2^{1/24})^j` HAS ZERO LOG LOSS AND TAKES 8 LINES**!!).
       Bound the `tsum` tail `∑'_{k > K₀} 1 / k ^ 2 ≤ 2 / K₀` (`telescoping 1 / k^2 ≤ 1 / (k - 1) - 1 / k`), giving `(H : ℝ) * (2 / K₀) = O(p_n^{1/8}) ≪ p_n^{95/192}`!
     * **Tail range `k > K₀`**:
       Re-index `(m, k)` (`m = k ^ 2 * r ∈ counterexampleInterval n`, `k > K₀`) by the cofactor `r := m / k ^ 2 ≤ U_n / (K₀ + 1) ^ 2 ≤ 4 * ⌊p_n^{1/4}⌋`!
       **Crucial Uniqueness Lemma (`8` lines)**: For EACH `r ≥ 1`, at most **one** `k ≥ 1` satisfies `r * k ^ 2 ∈ counterexampleInterval n`!
       (*Proof*: If `k₁ < k₂` both satisfy `p_n < r * k_i ^ 2 ≤ U_n`, then `(r * k₁) ^ 2 = r * (r * k₁ ^ 2) > p_n ≥ (Nat.sqrt p_n) ^ 2`, so `Nat.sqrt p_n + 1 ≤ r * k₁`; hence `r * k₂ ^ 2 - r * k₁ ^ 2 ≥ r * ((k₁ + 1) ^ 2 - k₁ ^ 2) = 2 * (r * k₁) + r ≥ 2 * Nat.sqrt p_n + 3 > andricaSpan n`, contradiction!)
       And for each `r ≥ 1`, `jacobiTwoSqDivSum r ≤ (r.divisors.card : ℝ) ≤ 2 * Real.sqrt (r : ℝ)` (`since d ∣ r → d ≤ √r ∨ r / d ≤ √r`), so summing over `1 ≤ r ≤ R_top` (`R_top = U_n / (K₀ + 1) ^ 2 ≤ 4 * p_n^{1/4}`) gives `≤ R_top * 2 * √R_top ≤ 16 * p_n^{3/8} ≤ 16 * p_n^{95/192}`!
   - For `1 / 4 < pureOneModFourDivisorConst < Real.pi / 8`:
     * At `k = 1`, term is `+1`; at `k = 3`, term is `-1 / 9`; for every `k ≥ 5` (`Odd k`, `k = 2 * j + 1` with `j ≥ 2`), `1 / (2 * j + 1) ^ 2 ≤ (1 / 4) * (1 / (j - 1 : ℝ) - 1 / (j : ℝ))`? Even simpler: for ALL `j ≥ 1`, `1 / (2 * j + 1 : ℝ) ^ 2 ≤ (1 / 4) * (1 / (j : ℝ) - 1 / (j + 1 : ℝ))`? Check `j = 1`: `1 / 9 ≤ (1 / 4) * (1 - 1 / 2) = 1 / 8` — **TRUE (`4 * 2 = 8 < 9`, and `(2j + 1)^2 = 4 j^2 + 4 j + 1 > 4 j (j + 1)` FOR ALL `j ≥ 1`!!)**!!
       Wait: then `∑'_{j ≥ 1} 1 / (2j + 1)^2 ≤ 1 / 4`, so `∑' k ≥ 1 - 1 / 4 = 3 / 4`, hence `pureOneModFourDivisorConst ≥ (Real.pi / 8) * (3 / 4) = (3 / 32) * Real.pi > 1 / 4` (`since Real.pi > 3` via `Real.pi_gt_three`, `9 / 32 > 8 / 32`!!), AND for upper bound `< Real.pi / 8`: `k = 3` gives `-1 / 9`, while `∑'_{j ≥ 2} 1 / (2j + 1)^2 ≤ (1 / 4) * (1 / 2) = 1 / 8`? Wait: `-1 / 9 + 1 / 8 = +1 / 72 > 0`, so split off `j = 2` (`k = 5` IS NOT `3 mod 4`, so `k = 5` has term `0`!!)!
       **BINGO!! `k = 5` HAS `5 % 4 = 1 ≠ 3`, SO THE TAIL STARTS AT `j ≥ 3` (`k ≥ 7`), WHERE `∑'_{j ≥ 3} 1 / (2j + 1)^2 ≤ (1 / 4) * (1 / 3) = 1 / 12 < 1 / 9`!!**
       Hence `∑' k ≤ 1 - 1 / 9 + 1 / 12 = 35 / 36 < 1`, so `pureOneModFourDivisorConst ≤ (35 / 288) * Real.pi < Real.pi / 8` — **8 LINES OF PURE TELESCOPING ALGEBRA**!
4. **`T186.4` (`two_mul_sum_jacobi_one_mod_four_prime_cofactors_le`)**:
   - Disjoint subset of `(counterexampleInterval n).filter Odd`:
     * Set `P₀ := (counterexampleInterval n).filter (fun q ↦ q.Prime ∧ q % 4 = 1)` (`every q ∈ P₀ is odd and has J(q) = 2`).
     * Set `S_cof := ((Finset.Icc 3 (Nat.sqrt (nthPrime n))).filter Odd).sigma (fun d ↦ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter (fun q ↦ q.Prime ∧ q % 4 = 1))`.
     * Map `⟨d, q⟩ ∈ S_cof ↦ d * q ∈ (counterexampleInterval n).filter Odd`:
       - Since `d ≤ s := Nat.sqrt (nthPrime n)` and `s ^ 2 ≤ nthPrime n < d * q`, we have `s < q`, so `d < q`!
       - Because `3 ≤ d` and `3 < q`, `d * q` is **not prime** (`disjoint from P₀`!).
       - Because `d < q` and `q.Prime`, `Nat.Coprime d q` holds (`(hq.coprime_iff_not_dvd.mpr ...).symm`), so `J(d * q) = J(d) * J(q) = 2 * J(d)` (`T167.1`)!
       - **Injectivity**: If `d₁ * q₁ = d₂ * q₂` (`d₁, d₂ ≤ s < q₁, q₂`), then `¬ (q₁ ∣ d₂)`, so `q₁ ∣ d₂ * q₂` gives `q₁ ∣ q₂`, hence `q₁ = q₂` and `d₁ = d₂`!
     * Conclude by `0 ≤ jacobiTwoSqDivSum m` (`T181.4`) and `Finset.sum_le_sum_of_subset_of_nonneg`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Classical in
/-- Asymptotic density constant `(π / 8) * ∑'_{k ≥ 1, sqfree, ∀ p ∣ k, p % 4 = 3} μ(k) / k^2` (`≈ 0.3408 ∈ (1 / 4, π / 8)`)
for `∑_{m ∈ I_n, ∀ p ∣ m, p % 4 = 1} τ(m)`. -/
noncomputable def pureOneModFourDivisorConst : ℝ :=
  (Real.pi / 8) *
    ∑' k : ℕ,
      if 1 ≤ k ∧ Squarefree k ∧ (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 3) then
        (ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) ^ 2)
      else 0

private lemma exists_eq_pow_mul_not_dvd {q : ℕ} (hq : 2 ≤ q) :
    ∀ r : ℕ, 1 ≤ r → ∃ a r₀ : ℕ, r = q ^ a * r₀ ∧ ¬ q ∣ r₀ := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases hdvd : q ∣ r
    · obtain ⟨r', rfl⟩ := hdvd
      have hr'1 : 1 ≤ r' := by
        by_contra h0
        have h' : r' = 0 := by omega
        subst h'
        omega
      have hr'_lt : r' < q * r' := by nlinarith only [hq, hr'1]
      obtain ⟨a, r₀, hr'_eq, hnd⟩ := ih r' hr'_lt hr'1
      exact ⟨a + 1, r₀, by rw [hr'_eq, pow_succ']; ring, hnd⟩
    · exact ⟨0, r, by simp, hdvd⟩

/-- **T186.1 (Exact `q^2` Scale Invariance of `jacobiTwoSqDivSum` for `3 (mod 4)` Primes)**:
For every prime `q ≡ 3 (mod 4)` and every `r : ℕ`, `J(q^2 * r) = J(r)`. -/
theorem jacobiTwoSqDivSum_three_mod_four_prime_sq_mul {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (r : ℕ) :
    jacobiTwoSqDivSum (q ^ 2 * r) = jacobiTwoSqDivSum r := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
    obtain ⟨a, r₀, hr_eq, hnd⟩ := exists_eq_pow_mul_not_dvd hq.two_le r hr1
    have hcop : Nat.Coprime q r₀ := hq.coprime_iff_not_dvd.mpr hnd
    have hcop_a : Nat.Coprime (q ^ a) r₀ := hcop.pow_left a
    have hcop_a2 : Nat.Coprime (q ^ (a + 2)) r₀ := hcop.pow_left (a + 2)
    have hmul_eq : q ^ 2 * r = q ^ (a + 2) * r₀ := by
      rw [hr_eq]
      ring
    rw [hmul_eq, jacobiTwoSqDivSum_mul_two_and_prime_eval.1 _ _ hcop_a2]
    conv_rhs => rw [hr_eq, jacobiTwoSqDivSum_mul_two_and_prime_eval.1 _ _ hcop_a]
    congr 1
    unfold jacobiTwoSqDivSum
    rw [Nat.divisors_prime_pow hq (a + 2), Nat.divisors_prime_pow hq a,
      Finset.sum_map, Finset.sum_map]
    dsimp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hq_chi : chiFourReal q = -1 := by
      unfold chiFourReal
      have hq2 : q % 2 ≠ 0 := by omega
      simp [hq2, hq4]
    have hpair : chiFourReal (q ^ (a + 1)) + chiFourReal (q ^ (a + 2)) = 0 := by
      rw [show q ^ (a + 2) = q ^ (a + 1) * q by ring,
        chiFourReal_mul_and_period_four_sum.1, hq_chi]
      ring
    rw [hpair, add_zero]

private lemma mod_four_eq_one_of_forall_prime_dvd :
    ∀ d : ℕ, d ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1) → d % 4 = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd0 hpf
    by_cases hd1 : d = 1
    · subst hd1
      norm_num
    · set q := d.minFac
      have hqP : q.Prime := Nat.minFac_prime hd1
      have hqdvd : q ∣ d := Nat.minFac_dvd d
      have hq4 : q % 4 = 1 := hpf q hqP hqdvd
      set t := d / q
      have ht_lt : t < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hqP.one_lt
      have hqt : q * t = d := Nat.mul_div_cancel' hqdvd
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hqt
        exact hd0 hqt.symm
      have ht_pf : ∀ p : ℕ, p.Prime → p ∣ t → p % 4 = 1 :=
        fun p hpP hpt ↦ hpf p hpP (dvd_trans hpt (hqt ▸ dvd_mul_left t q))
      have ht4 : t % 4 = 1 := ih t ht_lt ht0 ht_pf
      rw [← hqt, Nat.mul_mod, hq4, ht4]

open Classical in
/-- **T186.2 (Exact Möbius-Square Inclusion-Exclusion Isolating Pure-`1 (mod 4)` Divisor Counts)**:
For every odd `m` with `m ≤ M^2`, summing `μ(k) * J(m / k^2)` over `3 (mod 4)`-only squarefree `k`
annihilates **100% of integers having any `3 (mod 4)` prime factor** (`ramified or unramified`) and evaluates
to `τ(m)` on pure-`1 (mod 4)` integers. -/
theorem sum_moebius_sq_three_mod_four_jacobiTwoSqDivSum_eq {m M : ℕ}
    (hm_odd : Odd m) (hm_le : m ≤ M ^ 2) :
    (∑ k ∈ (Finset.Icc 1 M).filter
        (fun k ↦ Squarefree k ∧ (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 3) ∧ k ^ 2 ∣ m),
      (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)) =
    if (∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) then (m.divisors.card : ℝ) else 0 := by
  have hm1 : 1 ≤ m := by rcases hm_odd with ⟨t, rfl⟩; omega
  have hm0 : m ≠ 0 := by omega
  have hM1 : 1 ≤ M := by
    by_contra hlt
    have hM0 : M = 0 := by omega
    rw [hM0] at hm_le
    omega
  split_ifs with h1
  · have hfilt :
        (Finset.Icc 1 M).filter
          (fun k ↦ Squarefree k ∧ (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 3) ∧ k ^ 2 ∣ m) = {1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hk1, _⟩, _, hk_pf, hk2_dvd⟩
        by_contra hk_ne1
        set q := k.minFac
        have hqP : q.Prime := Nat.minFac_prime (by omega)
        have hqk : q ∣ k := Nat.minFac_dvd k
        have hq3 : q % 4 = 3 := hk_pf q hqP hqk
        have hqm : q ∣ m := dvd_trans hqk (dvd_trans (by rw [sq]; exact dvd_mul_left k k) hk2_dvd)
        have hq1 : q % 4 = 1 := h1 q hqP hqm
        omega
      · rintro rfl
        refine ⟨⟨le_rfl, hM1⟩, squarefree_one, ?_, one_dvd m⟩
        intro p hp hdvd
        exact absurd hdvd hp.not_dvd_one
    rw [hfilt, Finset.sum_singleton]
    have hmu1 : ArithmeticFunction.moebius 1 = 1 := by simp
    rw [hmu1]
    simp only [Int.cast_one, one_pow, Nat.div_one, one_mul]
    unfold jacobiTwoSqDivSum
    have hchi1 : ∀ d ∈ m.divisors, chiFourReal d = 1 := by
      intro d hd
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := fun h0 ↦ hm0 (zero_dvd_iff.mp (h0 ▸ hdm))
      have hd_pf : ∀ p : ℕ, p.Prime → p ∣ d → p % 4 = 1 :=
        fun p hpP hpd ↦ h1 p hpP (dvd_trans hpd hdm)
      have hd4 : d % 4 = 1 := mod_four_eq_one_of_forall_prime_dvd d hd0 hd_pf
      unfold chiFourReal
      have hd2 : d % 2 ≠ 0 := by omega
      simp [hd2, hd4]
    rw [Finset.sum_congr rfl hchi1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · push Not at h1
    obtain ⟨q, hqP, hqdvd, hq_ne1⟩ := h1
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqdvd
      rcases hqdvd with ⟨t, ht⟩
      rw [Nat.odd_iff] at hm_odd
      omega
    have hq_odd : q % 2 = 1 := hqP.eq_two_or_odd.resolve_left hq_ne2
    have hq3 : q % 4 = 3 := by omega
    set S := (Finset.Icc 1 M).filter
      (fun k ↦ Squarefree k ∧ (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 3) ∧ k ^ 2 ∣ m)
    by_cases hq2_dvd : q ^ 2 ∣ m
    · have hsplit :
          (∑ k ∈ S, (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)) =
            (∑ k ∈ S.filter (fun k ↦ q ∣ k),
              (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)) +
            (∑ k ∈ S.filter (fun k ↦ ¬ q ∣ k),
              (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)) :=
        (Finset.sum_filter_add_sum_filter_not S (fun k ↦ q ∣ k) _).symm
      have hbij :
          (∑ k ∈ S.filter (fun k ↦ q ∣ k),
            (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)) =
            -(∑ k ∈ S.filter (fun k ↦ ¬ q ∣ k),
              (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)) := by
        rw [← Finset.sum_neg_distrib]
        symm
        refine Finset.sum_bij (fun k _ ↦ q * k) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, S, Finset.mem_Icc] at hk ⊢
          rcases hk with ⟨⟨⟨hk1, _⟩, hk_sqf, hk_pf, hk2_dvd⟩, hq_ndvd⟩
          have hcop : Nat.Coprime q k := hqP.coprime_iff_not_dvd.mpr hq_ndvd
          have hcop2 : Nat.Coprime (q ^ 2) (k ^ 2) := hcop.pow 2 2
          have hqk2_dvd : (q * k) ^ 2 ∣ m := by
            rw [mul_pow]
            exact hcop2.mul_dvd_of_dvd_of_dvd hq2_dvd hk2_dvd
          have hqk_le_M : q * k ≤ M := by
            have hle_m : (q * k) ^ 2 ≤ m := Nat.le_of_dvd hm1 hqk2_dvd
            have hle_M2 : (q * k) ^ 2 ≤ M ^ 2 := le_trans hle_m hm_le
            by_contra hgt
            have hlt : M < q * k := by omega
            have hpow : M ^ 2 < (q * k) ^ 2 := by nlinarith
            omega
          have hqk_sqf : Squarefree (q * k) :=
            (Nat.squarefree_mul hcop).mpr ⟨hqP.squarefree, hk_sqf⟩
          have hqk_pf : ∀ p : ℕ, p.Prime → p ∣ q * k → p % 4 = 3 := by
            intro p hpP hpdvd
            rcases hpP.dvd_mul.mp hpdvd with hpq | hpk
            · rw [(Nat.prime_dvd_prime_iff_eq hpP hqP).mp hpq]
              exact hq3
            · exact hk_pf p hpP hpk
          have hqk_ge1 : 1 ≤ q * k := by
            have hq1 : 1 ≤ q := hqP.one_lt.le
            nlinarith
          exact ⟨⟨⟨hqk_ge1, hqk_le_M⟩, hqk_sqf, hqk_pf, hqk2_dvd⟩, dvd_mul_right q k⟩
        · intro k₁ _ k₂ _ heq
          exact Nat.mul_left_cancel hqP.pos heq
        · intro k₁ hk₁
          simp only [Finset.mem_filter, S, Finset.mem_Icc] at hk₁
          rcases hk₁ with ⟨⟨⟨hk₁1, hk₁M⟩, hk₁_sqf, hk₁_pf, hk₁2_dvd⟩, hq_dvd_k₁⟩
          set k₀ := k₁ / q
          have hqk0 : q * k₀ = k₁ := Nat.mul_div_cancel' hq_dvd_k₁
          have hk₀1 : 1 ≤ k₀ := by
            by_contra hlt
            have h0 : k₀ = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
            rw [h0, mul_zero] at hqk0
            exact absurd (hqk0 ▸ hk₁1) (by omega)
          have hk₀M : k₀ ≤ M := le_trans (Nat.div_le_self k₁ q) hk₁M
          have hk₀_sqf : Squarefree k₀ := Squarefree.of_mul_right (hqk0 ▸ hk₁_sqf)
          have hk₀_pf : ∀ p : ℕ, p.Prime → p ∣ k₀ → p % 4 = 3 :=
            fun p hpP hpdvd ↦ hk₁_pf p hpP (dvd_trans hpdvd (hqk0 ▸ dvd_mul_left k₀ q))
          have hk₀2_dvd : k₀ ^ 2 ∣ m :=
            dvd_trans (pow_dvd_pow_of_dvd (hqk0 ▸ dvd_mul_left k₀ q) 2) hk₁2_dvd
          have hq_ndvd_k₀ : ¬ q ∣ k₀ := by
            intro hdvd
            have hqq : q * q ∣ k₁ := by
              rw [← hqk0]
              exact Nat.mul_dvd_mul_left q hdvd
            exact hqP.not_isUnit (hk₁_sqf q hqq)
          refine ⟨k₀, ?_, hqk0⟩
          simp only [Finset.mem_filter, S, Finset.mem_Icc]
          exact ⟨⟨⟨hk₀1, hk₀M⟩, hk₀_sqf, hk₀_pf, hk₀2_dvd⟩, hq_ndvd_k₀⟩
        · intro k hk
          simp only [Finset.mem_filter, S, Finset.mem_Icc] at hk
          rcases hk with ⟨⟨⟨hk1, _⟩, _, _, hk2_dvd⟩, hq_ndvd⟩
          have hcop : Nat.Coprime q k := hqP.coprime_iff_not_dvd.mpr hq_ndvd
          have hcop2 : Nat.Coprime (q ^ 2) (k ^ 2) := hcop.pow 2 2
          have hqk2_dvd : (q * k) ^ 2 ∣ m := by
            rw [mul_pow]
            exact hcop2.mul_dvd_of_dvd_of_dvd hq2_dvd hk2_dvd
          have hmu_eq : ArithmeticFunction.moebius (q * k) = -ArithmeticFunction.moebius k := by
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hqP]
            ring
          set t := m / (q * k) ^ 2
          have ht_eq : (q * k) ^ 2 * t = m := Nat.mul_div_cancel' hqk2_dvd
          have hmk2_eq : m / k ^ 2 = q ^ 2 * t := by
            have hk2_pos : 0 < k ^ 2 := pow_pos (by omega) 2
            have hm_eq : m = (q ^ 2 * t) * k ^ 2 := by
              calc m = (q * k) ^ 2 * t := ht_eq.symm
                _ = (q ^ 2 * t) * k ^ 2 := by ring
            rw [hm_eq, Nat.mul_div_left _ hk2_pos]
          have hJ_eq : jacobiTwoSqDivSum (m / k ^ 2) = jacobiTwoSqDivSum (m / (q * k) ^ 2) := by
            rw [hmk2_eq]
            exact jacobiTwoSqDivSum_three_mod_four_prime_sq_mul hqP hq3 t
          rw [hmu_eq, ← hJ_eq]
          push_cast
          ring
      rw [hsplit, hbij, neg_add_cancel]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, S] at hk
      rcases hk with ⟨_, _, _, hk2_dvd⟩
      have hq_ndvd_k : ¬ q ∣ k := by
        intro hqk
        exact hq2_dvd (dvd_trans (pow_dvd_pow_of_dvd hqk 2) hk2_dvd)
      have hcop2 : Nat.Coprime q (k ^ 2) := (hqP.coprime_iff_not_dvd.mpr hq_ndvd_k).pow_right 2
      have hmk2 : k ^ 2 * (m / k ^ 2) = m := Nat.mul_div_cancel' hk2_dvd
      have hq_dvd_mk2 : q ∣ m / k ^ 2 := hcop2.dvd_of_dvd_mul_left (hmk2.symm ▸ hqdvd)
      set t := (m / k ^ 2) / q
      have hqt : q * t = m / k ^ 2 := Nat.mul_div_cancel' hq_dvd_mk2
      have hq_ndvd_t : ¬ q ∣ t := by
        intro hqt_dvd
        apply hq2_dvd
        have hq2_mk2 : q ^ 2 ∣ m / k ^ 2 := by
          rw [← hqt, sq]
          exact Nat.mul_dvd_mul_left q hqt_dvd
        exact dvd_trans hq2_mk2 (Nat.div_dvd_of_dvd hk2_dvd)
      rw [← hqt, jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.2 q t hqP hq3 hq_ndvd_t, mul_zero]

open Classical in
private noncomputable def pureOneModFourTerm (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ Squarefree k ∧ (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 3) then
    (ArithmeticFunction.moebius k : ℝ) / ((k : ℝ) ^ 2)
  else 0

private lemma abs_pureOneModFourTerm_le (k : ℕ) :
    |pureOneModFourTerm k| ≤ 1 / (k : ℝ) ^ 2 := by
  unfold pureOneModFourTerm
  split_ifs with h
  · rw [abs_div, abs_sq]
    have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
    exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
  · rw [abs_zero]
    positivity

private lemma summable_pureOneModFourTerm : Summable pureOneModFourTerm := by
  refine Summable.of_norm_bounded hasSum_zeta_two.summable fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_pureOneModFourTerm_le k

private lemma abs_tsum_pureOneModFourTerm_tail_le (B : ℕ) (hB : 1 ≤ B) :
    |∑' k : ℕ, pureOneModFourTerm (k + (B + 1))| ≤ 1 / (B : ℝ) := by
  set f : ℕ → ℝ := fun k ↦ pureOneModFourTerm (k + (B + 1))
  set g : ℕ → ℝ := fun k ↦ 1 / ((k + B : ℕ) : ℝ) - 1 / ((k + (B + 1) : ℕ) : ℝ)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    dsimp [g]
    have h1 : (0 : ℝ) < ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + B)
    have h2 : ((k + B : ℕ) : ℝ) ≤ ((k + (B + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + B ≤ k + (B + 1))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have hg_tendsto : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k)
      Filter.atTop (nhds (1 / (B : ℝ))) := by
    have hsum_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k) =
        fun N : ℕ ↦ 1 / (B : ℝ) - 1 / ((N + B : ℕ) : ℝ) := by
      ext N
      have htele := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k + B : ℕ) : ℝ)) N
      simpa [g, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htele
    rw [hsum_eq]
    have hlim : Filter.Tendsto (fun N : ℕ ↦ ((N + B : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun N : ℕ ↦ ((N + B : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun C ↦ ⟨Nat.ceil C, fun N hN ↦ ?_⟩
        have hC : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
        have hNB : (Nat.ceil C : ℝ) ≤ ((N + B : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil C ≤ N + B)
        linarith
      exact tendsto_inv_atTop_zero.comp hnat
    simpa [one_div] using tendsto_const_nhds.sub hlim
  have hg_hasSum : HasSum g (1 / (B : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg (1 / (B : ℝ))).mpr hg_tendsto
  have hnorm_le : ∀ k : ℕ, ‖f k‖ ≤ g k := by
    intro k
    rw [Real.norm_eq_abs]
    have h1 := abs_pureOneModFourTerm_le (k + (B + 1))
    have hdiff : g k = 1 / (((k + B : ℕ) : ℝ) * ((k + (B + 1) : ℕ) : ℝ)) := by
      have hkb_pos : (0 : ℝ) < ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + B)
      have hkb1_pos : (0 : ℝ) < ((k + (B + 1) : ℕ) : ℝ) := by positivity
      dsimp [g]
      push_cast
      field_simp
      ring
    rw [hdiff]
    have hmul_pos : (0 : ℝ) < ((k + B : ℕ) : ℝ) * ((k + (B + 1) : ℕ) : ℝ) := by
      have hkb_pos : (0 : ℝ) < ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + B)
      positivity
    have hmul_le : ((k + B : ℕ) : ℝ) * ((k + (B + 1) : ℕ) : ℝ) ≤
        ((k + (B + 1) : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact h1.trans (one_div_le_one_div_of_le hmul_pos hmul_le)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hg_hasSum.summable
  calc
    |∑' k : ℕ, f k| = ‖∑' k : ℕ, f k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, g k := hnorm_sum.tsum_le_tsum hnorm_le hg_hasSum.summable
    _ = 1 / (B : ℝ) := hg_hasSum.tsum_eq

private lemma pureOneModFourConst_bounds :
    1 / 4 < pureOneModFourDivisorConst ∧ pureOneModFourDivisorConst < Real.pi / 8 := by
  have hterm0 : pureOneModFourTerm 0 = 0 := by
    unfold pureOneModFourTerm
    split_ifs with h
    · exfalso; omega
    · rfl
  have hterm1 : pureOneModFourTerm 1 = 1 := by
    unfold pureOneModFourTerm
    split_ifs with h
    · simp
    · exfalso
      refine h ⟨le_rfl, squarefree_one, fun p hp hdvd ↦ ?_⟩
      exact absurd hdvd hp.not_dvd_one
  have hterm3 : pureOneModFourTerm 3 = -1 / 9 := by
    have h3 : (3 : ℕ).Prime := by norm_num
    have hpf : ∀ p : ℕ, p.Prime → p ∣ 3 → p % 4 = 3 := by
      intro p hp hdvd
      rw [(Nat.prime_dvd_prime_iff_eq hp h3).mp hdvd]
    have hmu : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime h3
    unfold pureOneModFourTerm
    split_ifs with h
    · rw [hmu]; norm_num
    · exfalso; exact h ⟨by norm_num, h3.squarefree, hpf⟩
  have hterm7 : pureOneModFourTerm 7 = -1 / 49 := by
    have h7 : (7 : ℕ).Prime := by norm_num
    have hpf : ∀ p : ℕ, p.Prime → p ∣ 7 → p % 4 = 3 := by
      intro p hp hdvd
      rw [(Nat.prime_dvd_prime_iff_eq hp h7).mp hdvd]
    have hmu : ArithmeticFunction.moebius 7 = -1 := ArithmeticFunction.moebius_apply_prime h7
    unfold pureOneModFourTerm
    split_ifs with h
    · rw [hmu]; norm_num
    · exfalso; exact h ⟨by norm_num, h7.squarefree, hpf⟩
  have hterm_even : ∀ m : ℕ, 1 ≤ m → 2 ∣ m → pureOneModFourTerm m = 0 := by
    intro m hm h2
    have hnot : ¬ (∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 3) := by
      intro h
      have := h 2 Nat.prime_two h2
      omega
    unfold pureOneModFourTerm
    split_ifs with h
    · exfalso; exact hnot h.2.2
    · rfl
  have hterm5 : pureOneModFourTerm 5 = 0 := by
    have h5 : (5 : ℕ).Prime := by norm_num
    have hnot : ¬ (∀ p : ℕ, p.Prime → p ∣ 5 → p % 4 = 3) := by
      intro h
      have := h 5 h5 dvd_rfl
      omega
    unfold pureOneModFourTerm
    split_ifs with h
    · exfalso; exact hnot h.2.2
    · rfl
  have hterm9 : pureOneModFourTerm 9 = 0 := by
    have hnot : ¬ Squarefree (9 : ℕ) := by
      intro h
      have := Nat.isUnit_iff.mp (h 3 (by norm_num))
      omega
    unfold pureOneModFourTerm
    split_ifs with h
    · exfalso; exact hnot h.2.1
    · rfl
  have hprefix : ∑ k ∈ Finset.range 11, pureOneModFourTerm k = 383 / 441 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [hterm0, hterm1, hterm_even 2 (by omega) (by norm_num), hterm3,
      hterm_even 4 (by omega) (by norm_num), hterm5,
      hterm_even 6 (by omega) (by norm_num), hterm7,
      hterm_even 8 (by omega) (by norm_num), hterm9,
      hterm_even 10 (by omega) (by norm_num)]
    norm_num
  have hsplit := summable_pureOneModFourTerm.sum_add_tsum_nat_add 11
  have htail := abs_tsum_pureOneModFourTerm_tail_le 10 (by omega)
  have htsum_eq :
      pureOneModFourDivisorConst = (Real.pi / 8) * ∑' k : ℕ, pureOneModFourTerm k := rfl
  have htail_bounds := abs_le.mp htail
  have hsum_lo : (3 : ℝ) / 4 < ∑' k : ℕ, pureOneModFourTerm k := by
    linarith only [hsplit, hprefix, htail_bounds.1]
  have hsum_hi : ∑' k : ℕ, pureOneModFourTerm k < 1 := by
    linarith only [hsplit, hprefix, htail_bounds.2]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [htsum_eq]
  constructor
  · have h1 : (1 : ℝ) / 4 < (3 / 8 : ℝ) * (3 / 4 : ℝ) := by norm_num
    have h2 : (3 / 8 : ℝ) * (3 / 4 : ℝ) < (Real.pi / 8) * (3 / 4 : ℝ) := by nlinarith only [hpi3]
    have h3 : (Real.pi / 8) * (3 / 4 : ℝ) < (Real.pi / 8) * ∑' k : ℕ, pureOneModFourTerm k :=
      mul_lt_mul_of_pos_left hsum_lo (by linarith only [hpi3])
    linarith only [h1, h2, h3]
  · calc (Real.pi / 8) * ∑' k : ℕ, pureOneModFourTerm k
        < (Real.pi / 8) * 1 := mul_lt_mul_of_pos_left hsum_hi (by linarith only [hpi3])
      _ = Real.pi / 8 := mul_one _

private lemma abs_div_sub_div_sub_div_le_one_local {p H q : ℕ} (hq : 0 < q) :
    |(((p + H) / q - p / q : ℕ) : ℝ) - (H : ℝ) / (q : ℝ)| ≤ 1 := by
  have hsub : p / q ≤ (p + H) / q := Nat.div_le_div_right (Nat.le_add_right p H)
  have hmod1 : q * ((p + H) / q) + (p + H) % q = p + H := Nat.div_add_mod (p + H) q
  have hmod2 : q * (p / q) + p % q = p := Nat.div_add_mod p q
  have hlt1 : (p + H) % q < q := Nat.mod_lt (p + H) hq
  have hlt2 : p % q < q := Nat.mod_lt p hq
  have hnat_hi : q * ((p + H) / q - p / q) ≤ H + q := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hnat_lo : H ≤ q * ((p + H) / q - p / q) + q := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hreal_hi : (q : ℝ) * (((p + H) / q - p / q : ℕ) : ℝ) ≤ (H : ℝ) + (q : ℝ) := by
    exact_mod_cast hnat_hi
  have hreal_lo : (H : ℝ) ≤ (q : ℝ) * (((p + H) / q - p / q : ℕ) : ℝ) + (q : ℝ) := by
    exact_mod_cast hnat_lo
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmul_div : (q : ℝ) * ((H : ℝ) / (q : ℝ)) = (H : ℝ) := mul_div_cancel₀ _ hq_pos.ne'
  rw [abs_le]
  constructor <;> nlinarith

private lemma span_div_le_three_sqrt_of_ge {p H m : ℕ}
    (hp : 16384 ≤ p) (hH_sq : H ^ 2 ≤ 9 * p) (hm2 : 2 ≤ m) (hm5 : 5 * m ≤ p) :
    ((((p + H) / m - p / m : ℕ) : ℝ)) ≤ 3 * Real.sqrt ((p / m : ℕ) : ℝ) := by
  have hm_pos : 0 < m := by omega
  have hdiv_le : p / m ≤ (p + H) / m := Nat.div_le_div_right (Nat.le_add_right p H)
  have hmod1 : m * ((p + H) / m) + (p + H) % m = p + H := Nat.div_add_mod (p + H) m
  have hmod2 : m * (p / m) + p % m = p := Nat.div_add_mod p m
  have hlt1 : (p + H) % m < m := Nat.mod_lt (p + H) hm_pos
  have hlt2 : p % m < m := Nat.mod_lt p hm_pos
  have hm_sub_le : m * ((p + H) / m - p / m) ≤ H + m := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hp_le_m : p ≤ m * (p / m) + m := by omega
  have h128_H : 128 * H ≤ 3 * p := by
    have h1 : (128 * H) ^ 2 ≤ (3 * p) ^ 2 := by
      have hp_ge : 16384 ≤ p := hp
      nlinarith only [hH_sq, hp_ge]
    nlinarith only [h1]
  have hm2_sq : (m * ((p + H) / m - p / m)) ^ 2 ≤ (H + m) ^ 2 :=
    Nat.pow_le_pow_left hm_sub_le 2
  have hLHS : 640 * (H + m) ^ 2 ≤ 3038 * (m * p) := by
    have hA : 2 * H ^ 2 ≤ 9 * (m * p) := by nlinarith only [hH_sq, hm2]
    have hB : 128 * (2 * H * m) ≤ 6 * (m * p) := by nlinarith only [h128_H]
    have hC : 5 * m ^ 2 ≤ m * p := by nlinarith only [hm5]
    nlinarith only [hA, hB, hC]
  have hRHS : 4608 * (m * p) ≤ 640 * (9 * m ^ 2 * (p / m)) := by
    have h5m_p : 4 * p ≤ 5 * (m * (p / m)) := by omega
    nlinarith only [h5m_p]
  have hsq_nat : ((p + H) / m - p / m) ^ 2 ≤ 9 * (p / m) := by
    have hm2_pos : 0 < m ^ 2 := pow_pos hm_pos 2
    have hmul_sq : m ^ 2 * ((p + H) / m - p / m) ^ 2 ≤ m ^ 2 * (9 * (p / m)) := by
      have h1 : 640 * (m ^ 2 * ((p + H) / m - p / m) ^ 2) ≤ 640 * (m ^ 2 * (9 * (p / m))) := by
        have heq1 : m ^ 2 * ((p + H) / m - p / m) ^ 2 = (m * ((p + H) / m - p / m)) ^ 2 := by ring
        have heq2 : m ^ 2 * (9 * (p / m)) = 9 * m ^ 2 * (p / m) := by ring
        rw [heq1, heq2]
        nlinarith only [hm2_sq, hLHS, hRHS]
      omega
    exact Nat.le_of_mul_le_mul_left hmul_sq hm2_pos
  have hsq_real : ((((p + H) / m - p / m : ℕ) : ℝ) / 3) ^ 2 ≤ ((p / m : ℕ) : ℝ) := by
    have hcast : ((((p + H) / m - p / m : ℕ) : ℝ)) ^ 2 ≤ 9 * ((p / m : ℕ) : ℝ) := by
      exact_mod_cast hsq_nat
    linarith only [hcast]
  have hsqrt := Real.le_sqrt_of_sq_le hsq_real
  linarith only [hsqrt]

private lemma sum_rpow_neg_23_24_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-23 / 24 : ℝ) ≤ 24 * (K : ℝ) ^ (1 / 24 : ℝ) := by
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      (k : ℝ) ^ (-23 / 24 : ℝ) ≤
        24 * ((k : ℝ) ^ (1 / 24 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 24 : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hk1 : k = 1
    · subst hk1
      norm_num
    · have hk2 : 2 ≤ k := by omega
      set a : ℝ := ((k - 1 : ℕ) : ℝ)
      set b : ℝ := (k : ℝ)
      have ha1 : 1 ≤ a := by dsimp [a]; exact_mod_cast (by omega : 1 ≤ k - 1)
      have hab : a ≤ b := by dsimp [a, b]; exact_mod_cast (by omega : k - 1 ≤ k)
      have hba : b - a = 1 := by
        dsimp [a, b]
        rw [Nat.cast_sub (by omega : 1 ≤ k)]
        push_cast
        ring
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 / 24 : ℝ)) (Set.Icc a b) :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 24)).continuousOn
      have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ (1 / 24 : ℝ)) (interior (Set.Icc a b)) := by
        intro x hx
        have hx1 : 1 ≤ x := le_trans ha1 (interior_subset hx).1
        have hx0 : x ≠ 0 := by linarith only [hx1]
        exact (Real.hasDerivAt_rpow_const (Or.inl hx0)).differentiableAt.differentiableWithinAt
      have hderiv_ge : ∀ x ∈ interior (Set.Icc a b),
          (1 / 24 : ℝ) * b ^ (-23 / 24 : ℝ) ≤ deriv (fun t : ℝ ↦ t ^ (1 / 24 : ℝ)) x := by
        intro x hx
        have hmem : x ∈ Set.Icc a b := interior_subset hx
        have hx_pos : 0 < x := by linarith only [ha1, hmem.1]
        have hx_le : x ≤ b := hmem.2
        have hdx : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 24 : ℝ)) ((1 / 24 : ℝ) * x ^ (-23 / 24 : ℝ)) x := by
          have h := Real.hasDerivAt_rpow_const (p := (1 / 24 : ℝ)) (Or.inl hx_pos.ne')
          convert h using 2
          norm_num
        rw [hdx.deriv]
        have hrpow : b ^ (-23 / 24 : ℝ) ≤ x ^ (-23 / 24 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by norm_num)
        linarith only [hrpow]
      have hmvt := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderiv_ge
        a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
      rw [hba, mul_one] at hmvt
      dsimp [a, b] at hmvt
      linarith only [hmvt]
  calc ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-23 / 24 : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 K,
          24 * ((k : ℝ) ^ (1 / 24 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 24 : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = 24 * ∑ k ∈ Finset.Icc 1 K,
          ((k : ℝ) ^ (1 / 24 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 24 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = 24 * ∑ j ∈ Finset.range K,
          (((j + 1 : ℕ) : ℝ) ^ (1 / 24 : ℝ) - (j : ℝ) ^ (1 / 24 : ℝ)) := by
        congr 1
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1]
    _ = 24 * ((K : ℝ) ^ (1 / 24 : ℝ) - ((0 : ℕ) : ℝ) ^ (1 / 24 : ℝ)) := by
        rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (1 / 24 : ℝ)) K]
    _ = 24 * (K : ℝ) ^ (1 / 24 : ℝ) := by
        have h0 : ((0 : ℕ) : ℝ) ^ (1 / 24 : ℝ) = 0 := by
          rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
        rw [h0, sub_zero]

private lemma card_divisors_le_two_mul_nat_sqrt {r : ℕ} (hr : 1 ≤ r) :
    r.divisors.card ≤ 2 * Nat.sqrt r := by
  set s := Nat.sqrt r
  have hsub : r.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun a ↦ r / a) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hd_dvd, hr0⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hr
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    by_cases hds : d ≤ s
    · exact Or.inl ⟨hd1, hds⟩
    · right
      set a := r / d
      have hda : d * a = r := Nat.mul_div_cancel' hd_dvd
      have ha1 : 1 ≤ a := by
        by_contra hlt
        have h0 : a = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
        rw [h0, mul_zero] at hda
        exact absurd (hda ▸ hr) (by omega)
      have has : a ≤ s := by
        by_contra hgt
        have hs1_d : s + 1 ≤ d := by omega
        have hs1_a : s + 1 ≤ a := by omega
        have hsq_le : (s + 1) ^ 2 ≤ r := by
          rw [← hda, sq]
          exact Nat.mul_le_mul hs1_d hs1_a
        have hr_lt : r < (s + 1) ^ 2 := Nat.lt_succ_sqrt' r
        omega
      refine ⟨a, Finset.mem_Icc.mpr ⟨ha1, has⟩, ?_⟩
      exact Nat.div_div_self hd_dvd hr0
  calc r.divisors.card
      ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun a ↦ r / a)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (fun a ↦ r / a)).card :=
        Finset.card_union_le _ _
    _ ≤ s + s := add_le_add (by rw [Nat.card_Icc]; omega)
        (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
    _ = 2 * s := by omega

private lemma abs_jacobiTwoSqDivSum_le_two_sqrt {r : ℕ} (hr : 1 ≤ r) :
    |jacobiTwoSqDivSum r| ≤ 2 * Real.sqrt (r : ℝ) := by
  have hchi_abs : ∀ d : ℕ, |chiFourReal d| ≤ 1 := by
    intro d
    unfold chiFourReal
    split_ifs <;> norm_num
  have h1 : |jacobiTwoSqDivSum r| ≤ (r.divisors.card : ℝ) := by
    calc |jacobiTwoSqDivSum r| = |∑ d ∈ r.divisors, chiFourReal d| := rfl
      _ ≤ ∑ d ∈ r.divisors, |chiFourReal d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ r.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ hchi_abs d
      _ = (r.divisors.card : ℝ) := by simp
  have h2 : (r.divisors.card : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := by
    exact_mod_cast card_divisors_le_two_mul_nat_sqrt hr
  have h3 : (Nat.sqrt r : ℝ) ≤ Real.sqrt (r : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast Nat.sqrt_le' r
  linarith only [h1, h2, h3]

private lemma eq_of_mul_sq_mem_counterexampleInterval {n r k₁ k₂ : ℕ}
    (hr : 1 ≤ r) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hm₁ : r * k₁ ^ 2 ∈ counterexampleInterval n)
    (hm₂ : r * k₂ ^ 2 ∈ counterexampleInterval n) : k₁ = k₂ := by
  set p := nthPrime n
  set U := counterexampleUpper n
  have hU_le : U ≤ p + 2 * Nat.sqrt p + 2 := by
    have hp_lt : (p : ℝ) < ((Nat.sqrt p + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' p
    have hsqrt_lt : Real.sqrt (p : ℝ) < (Nat.sqrt p : ℝ) + 1 := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      push_cast at hp_lt
      exact hp_lt
    have hfl_lt : ⌊2 * Real.sqrt (p : ℝ)⌋₊ < 2 * Nat.sqrt p + 2 := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      push_cast
      linarith only [hsqrt_lt]
    have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
    omega
  have hstep : ∀ a b : ℕ, 1 ≤ a → a < b →
      r * a ^ 2 ∈ counterexampleInterval n → r * b ^ 2 ∈ counterexampleInterval n → False := by
    intro a b ha1 hab ha_mem hb_mem
    rw [counterexampleInterval, Finset.mem_Ioc] at ha_mem hb_mem
    have hsq_gt : (Nat.sqrt p) ^ 2 < (r * a) ^ 2 := by
      have hsp : (Nat.sqrt p) ^ 2 ≤ p := by
        rw [sq]
        exact Nat.sqrt_le p
      have hrk : r * a ^ 2 ≤ (r * a) ^ 2 := by
        nlinarith only [hr, ha1]
      omega
    have hs_lt : Nat.sqrt p < r * a := by
      by_contra hle
      have : (r * a) ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hdiff : r * a ^ 2 + 2 * Nat.sqrt p + 3 ≤ r * b ^ 2 := by
      have ha1_le : a + 1 ≤ b := hab
      have hsq_le : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left ha1_le 2
      have hmul_le : r * (a + 1) ^ 2 ≤ r * b ^ 2 := Nat.mul_le_mul_left r hsq_le
      nlinarith only [hr, hs_lt, hmul_le]
    omega
  by_contra hne
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact hstep k₁ k₂ hk₁ hlt hm₁ hm₂
  · exact hne heq
  · exact hstep k₂ k₁ hk₂ hgt hm₂ hm₁

open Classical in
/-- **T186.3 (Unconditional `O(p_n^{95/192})` Short-Interval Pure-`1 (mod 4)` Divisor Asymptotic)**:
Proves `1 / 4 < pureOneModFourDivisorConst < π / 8` and establishes the `100%` GRH-free short-interval asymptotic
`∑_{m ∈ I_n, ∀ p ∣ m, p % 4 = 1} τ(m) = pureOneModFourDivisorConst * H + O(p_n^{95/192})` across all `n : ℕ`. -/
theorem exists_pure_one_mod_four_divisor_short_interval_asymptotic :
    1 / 4 < pureOneModFourDivisorConst ∧
    pureOneModFourDivisorConst < Real.pi / 8 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1),
          (m.divisors.card : ℝ)) -
        pureOneModFourDivisorConst * (andricaSpan n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (95 / 192 : ℝ) := by
  refine ⟨pureOneModFourConst_bounds.1, pureOneModFourConst_bounds.2, ?_⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_sum_Ioc_divisor_chiFourReal_sub_pi_div_four_le
  set C_small : ℝ := 5000000
  set C_large : ℝ := 48 * C₀ + 16
  set C_tot : ℝ := max C_small C_large
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_tot, hC_tot_pos, fun n ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_le : (H : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    linarith only [hfl]
  have h1_le_sqrt : 1 ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by norm_num) hp_pos.le).mpr (by simpa using hp_ge1)
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by linarith only [hH_le, h1_le_sqrt]
  have hH_sq_le : H ^ 2 ≤ 9 * p := by
    have hsq : (H : ℝ) ^ 2 ≤ (3 * Real.sqrt (p : ℝ)) ^ 2 := by nlinarith only [hH_le_3sqrt]
    rw [mul_pow, Real.sq_sqrt hp_pos.le] at hsq
    exact_mod_cast hsq
  by_cases hp_small : p < 16384
  · have hH_bd : H ≤ 257 := by
      have hp_R : (p : ℝ) ≤ 128 ^ 2 := by exact_mod_cast (by omega : p ≤ 128 ^ 2)
      have hsqrt_le : Real.sqrt (p : ℝ) ≤ 128 := by
        calc Real.sqrt (p : ℝ) ≤ Real.sqrt (128 ^ 2) := Real.sqrt_le_sqrt hp_R
          _ = 128 := Real.sqrt_sq (by norm_num)
      have hH_R : (H : ℝ) ≤ 257 := by linarith only [hH_le, hsqrt_le]
      exact_mod_cast hH_R
    have hU_bd : U ≤ 16641 := by omega
    set S_pure := ∑ m ∈ (counterexampleInterval n).filter
      (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1), (m.divisors.card : ℝ)
    have hS_nonneg : 0 ≤ S_pure := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hS_le : S_pure ≤ (H : ℝ) * (U : ℝ) := by
      have hsub1 : (counterexampleInterval n).filter
          (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1) ⊆ counterexampleInterval n :=
        Finset.filter_subset _ _
      have hcard_I : (counterexampleInterval n).card = H := by
        change (Finset.Ioc p U).card = H
        rw [Nat.card_Ioc, hU_eq]
        omega
      have hterm_le : ∀ m ∈ (counterexampleInterval n).filter
          (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1),
          (m.divisors.card : ℝ) ≤ (U : ℝ) := by
        intro m hm
        have hmI := (Finset.mem_filter.mp hm).1
        rw [counterexampleInterval, Finset.mem_Ioc] at hmI
        have hcd : m.divisors.card ≤ m := Nat.card_divisors_le_self m
        exact_mod_cast (hcd.trans hmI.2)
      calc S_pure ≤ ∑ _m ∈ (counterexampleInterval n).filter
            (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1), (U : ℝ) :=
          Finset.sum_le_sum hterm_le
        _ = (((counterexampleInterval n).filter
            (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1)).card : ℝ) * (U : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((counterexampleInterval n).card : ℝ) * (U : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub1) (Nat.cast_nonneg _)
        _ = (H : ℝ) * (U : ℝ) := by rw [hcard_I]
    have hconst_pos : 0 < pureOneModFourDivisorConst :=
      lt_trans (by norm_num) pureOneModFourConst_bounds.1
    have hconst_lt : pureOneModFourDivisorConst < 1 := by
      have hpi4 : Real.pi / 8 < 1 := by linarith only [Real.pi_lt_four]
      linarith only [pureOneModFourConst_bounds.2, hpi4]
    have hS_bd : S_pure ≤ 257 * 16641 := by
      have hHR : (H : ℝ) ≤ 257 := by exact_mod_cast hH_bd
      have hUR : (U : ℝ) ≤ 16641 := by exact_mod_cast hU_bd
      calc S_pure ≤ (H : ℝ) * (U : ℝ) := hS_le
        _ ≤ 257 * 16641 := mul_le_mul hHR hUR (Nat.cast_nonneg _) (by norm_num)
    have hM_bd : pureOneModFourDivisorConst * (H : ℝ) ≤ 257 := by
      have hHR : (H : ℝ) ≤ 257 := by exact_mod_cast hH_bd
      nlinarith only [hconst_pos, hconst_lt, hHR]
    have hM_nonneg : 0 ≤ pureOneModFourDivisorConst * (H : ℝ) :=
      mul_nonneg hconst_pos.le (Nat.cast_nonneg _)
    have hdiff_bd : |S_pure - pureOneModFourDivisorConst * (H : ℝ)| ≤ 5000000 := by
      rw [abs_le]
      constructor <;> linarith only [hS_nonneg, hS_bd, hM_bd, hM_nonneg]
    have hrpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (95 / 192 : ℝ) :=
      Real.one_le_rpow hp_ge1 (by norm_num)
    have hC_ge : C_small ≤ C_tot := le_max_left _ _
    dsimp [p, H] at hdiff_bd ⊢
    calc |S_pure - pureOneModFourDivisorConst * (andricaSpan n : ℝ)|
        ≤ C_small := hdiff_bd
      _ ≤ C_small * (nthPrime n : ℝ) ^ (95 / 192 : ℝ) := le_mul_of_one_le_right (by positivity) hrpow_ge1
      _ ≤ C_tot * (nthPrime n : ℝ) ^ (95 / 192 : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · have hp_ge : 16384 ≤ p := by omega
    have hH_lt_p : H < p := by
      have hsq : 4 * p < (p - 1) ^ 2 := by
        zify [hp1]
        nlinarith only [hp_ge]
      have hsqrt : Nat.sqrt (4 * p) < p - 1 := Nat.sqrt_lt'.mpr hsq
      have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
      omega
    have hU_lt_2p : U < 2 * p := by omega
    set M := Nat.sqrt U + 1
    have hU_lt_M2 : U < M ^ 2 := Nat.lt_succ_sqrt' U
    have hM_pos : 1 ≤ M := by omega
    set K₀ := Nat.floor ((p : ℝ) ^ (3 / 8 : ℝ))
    have h1_le_rpow : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 8 : ℝ) :=
      Real.one_le_rpow hp_ge1 (by norm_num)
    have hK₀_pos : 1 ≤ K₀ := Nat.le_floor h1_le_rpow
    have hK₀_le_rpow : (K₀ : ℝ) ≤ (p : ℝ) ^ (3 / 8 : ℝ) := Nat.floor_le (by positivity)
    have hrpow_le_2K₀ : (p : ℝ) ^ (3 / 8 : ℝ) ≤ 2 * (K₀ : ℝ) := by
      have h1 : (p : ℝ) ^ (3 / 8 : ℝ) < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_pos
      linarith only [h1, h2]
    have hK₀8_le_p3 : (K₀ : ℝ) ^ (8 : ℕ) ≤ (p : ℝ) ^ (3 : ℕ) := by
      have h1 : (K₀ : ℝ) ^ (8 : ℕ) ≤ ((p : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hK₀_le_rpow 8
      have h2 : ((p : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) = (p : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        norm_num
      linarith only [h1, h2]
    have h10_K₀2_le_p : 10 * K₀ ^ 2 ≤ p := by
      have hp_R : (10000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 10000 ≤ p)
      have h4_R : ((10 * K₀ ^ 2 : ℕ) : ℝ) ^ (4 : ℕ) ≤ (p : ℝ) ^ (4 : ℕ) := by
        push_cast
        have hpow : ((10 : ℝ) * (K₀ : ℝ) ^ 2) ^ (4 : ℕ) = (10000 : ℝ) * (K₀ : ℝ) ^ (8 : ℕ) := by ring
        rw [hpow]
        calc (10000 : ℝ) * (K₀ : ℝ) ^ (8 : ℕ)
            ≤ (p : ℝ) * (p : ℝ) ^ (3 : ℕ) := mul_le_mul hp_R hK₀8_le_p3 (by positivity) hp_pos.le
          _ = (p : ℝ) ^ (4 : ℕ) := by ring
      have hle_R : ((10 * K₀ ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) :=
        (pow_le_pow_iff_left₀ (by positivity) hp_pos.le (by norm_num : 4 ≠ 0)).mp h4_R
      exact_mod_cast hle_R
    have hK₀_lt_M : K₀ < M := by
      have hH_pos : 1 ≤ H := by
        dsimp [H]
        unfold andricaSpan
        omega
      have hpU : p < U := by omega
      have h1 : K₀ ^ 2 < U := by
        have : K₀ ^ 2 ≤ 10 * K₀ ^ 2 := by nlinarith only
        omega
      by_contra hge
      have hle : M ≤ K₀ := by omega
      have hpow : M ^ 2 ≤ K₀ ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    set I_odd := (counterexampleInterval n).filter Odd
    set S_pure := ∑ m ∈ (counterexampleInterval n).filter
      (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1), (m.divisors.card : ℝ)
    have hS_pure_eq1 :
        S_pure = ∑ m ∈ I_odd,
          (if (∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1) then (m.divisors.card : ℝ) else 0) := by
      have hfilt : (counterexampleInterval n).filter
          (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1) =
          I_odd.filter (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1) := by
        ext m
        simp only [I_odd, Finset.mem_filter]
        constructor
        · rintro ⟨hmI, hm_pf⟩
          have h2_ndvd : ¬ 2 ∣ m := by
            intro h2
            have := hm_pf 2 Nat.prime_two h2
            omega
          have hodd_m : Odd m := Nat.odd_iff.mpr (by omega)
          exact ⟨⟨hmI, hodd_m⟩, hm_pf⟩
        · rintro ⟨⟨hmI, _⟩, hm_pf⟩
          exact ⟨hmI, hm_pf⟩
      rw [show S_pure = ∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ ∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1), (m.divisors.card : ℝ) from rfl,
        hfilt, Finset.sum_filter]
    set threeModFourSqfree := (Finset.Icc 1 M).filter
      (fun k ↦ Squarefree k ∧ ∀ q : ℕ, q.Prime → q ∣ k → q % 4 = 3)
    have hS_pure_eq2 :
        S_pure = ∑ k ∈ threeModFourSqfree,
          (ArithmeticFunction.moebius k : ℝ) *
            ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2) := by
      rw [hS_pure_eq1]
      have hinner : ∀ m ∈ I_odd,
          (if (∀ q : ℕ, q.Prime → q ∣ m → q % 4 = 1) then (m.divisors.card : ℝ) else 0) =
            ∑ k ∈ threeModFourSqfree,
              (if k ^ 2 ∣ m then
                (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)
              else 0) := by
        intro m hm
        simp only [I_odd, Finset.mem_filter] at hm
        rcases hm with ⟨hmI, hodd_m⟩
        rw [counterexampleInterval, Finset.mem_Ioc] at hmI
        have hmM : m ≤ M ^ 2 := by omega
        have hsum_eq := sum_moebius_sq_three_mod_four_jacobiTwoSqDivSum_eq hodd_m hmM
        rw [← hsum_eq]
        have hfilt_eq :
            (Finset.Icc 1 M).filter
              (fun k ↦ Squarefree k ∧ (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 3) ∧ k ^ 2 ∣ m) =
              threeModFourSqfree.filter (fun k ↦ k ^ 2 ∣ m) := by
          ext k
          simp only [threeModFourSqfree, Finset.mem_filter, Finset.mem_Icc]
          tauto
        rw [hfilt_eq, Finset.sum_filter]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
    set T_small := threeModFourSqfree.filter (fun k ↦ k ≤ K₀)
    set T_large := threeModFourSqfree.filter (fun k ↦ ¬ k ≤ K₀)
    set S_small := ∑ k ∈ T_small,
      (ArithmeticFunction.moebius k : ℝ) *
        ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)
    set S_large := ∑ k ∈ T_large,
      (ArithmeticFunction.moebius k : ℝ) *
        ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)
    have hsplit_k : S_pure = S_small + S_large := by
      rw [hS_pure_eq2]
      exact (Finset.sum_filter_add_sum_filter_not threeModFourSqfree (fun k ↦ k ≤ K₀) _).symm
    set M_small : ℝ := (Real.pi / 8) * (H : ℝ) * ∑ k ∈ Finset.Icc 1 K₀, pureOneModFourTerm k
    have hM_small_eq :
        M_small = ∑ k ∈ T_small,
          (ArithmeticFunction.moebius k : ℝ) * ((Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2) := by
      have hT_eq : T_small = (Finset.Icc 1 K₀).filter
          (fun k ↦ Squarefree k ∧ ∀ q : ℕ, q.Prime → q ∣ k → q % 4 = 3) := by
        ext k
        simp only [T_small, threeModFourSqfree, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hk1, _⟩, hk_sqf, hk_pf⟩, hkK⟩
          exact ⟨⟨hk1, hkK⟩, hk_sqf, hk_pf⟩
        · rintro ⟨⟨hk1, hkK⟩, hk_sqf, hk_pf⟩
          exact ⟨⟨⟨hk1, le_trans hkK hK₀_lt_M.le⟩, hk_sqf, hk_pf⟩, hkK⟩
      have hsum_pure :
          ∑ k ∈ Finset.Icc 1 K₀, pureOneModFourTerm k =
            ∑ k ∈ T_small, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 := by
        rw [hT_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        unfold pureOneModFourTerm
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ⟨h1.2.1, h1.2.2⟩
        · exfalso; exact h1 ⟨hk.1, h2.1, h2.2⟩
        · rfl
      rw [show M_small = (Real.pi / 8) * (H : ℝ) * ∑ k ∈ Finset.Icc 1 K₀, pureOneModFourTerm k from rfl,
        hsum_pure, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hS_small_err :
        |S_small - M_small| ≤ (48 * C₀ + 1) * (p : ℝ) ^ (95 / 192 : ℝ) := by
      have hterm_err : ∀ k ∈ T_small,
          |(∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)) -
              (Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2| ≤
            2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) + 1 := by
        intro k hk
        simp only [T_small, threeModFourSqfree, Finset.mem_filter, Finset.mem_Icc] at hk
        rcases hk with ⟨⟨⟨hk1, _⟩, hk_sqf, hk_pf⟩, hk_le_K₀⟩
        have hk_odd : Odd k := by
          rw [Nat.odd_iff]
          by_contra heven
          have h2_dvd : 2 ∣ k := ⟨k / 2, by omega⟩
          have := hk_pf 2 Nat.prime_two h2_dvd
          omega
        have hk2_odd : Odd (k ^ 2) := hk_odd.pow
        have hk2_pos : 0 < k ^ 2 := pow_pos hk1 2
        set L := p / k ^ 2
        set U' := U / k ^ 2
        have hinner_eq :
            (∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)) =
              ∑ r ∈ (Finset.Ioc L U').filter Odd, jacobiTwoSqDivSum r := by
          refine Finset.sum_bij (fun m _ ↦ m / k ^ 2) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [I_odd, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hm ⊢
            rcases hm with ⟨⟨hmI, hodd_m⟩, hk2_dvd⟩
            have hm_eq : k ^ 2 * (m / k ^ 2) = m := Nat.mul_div_cancel' hk2_dvd
            have hodd_r : Odd (m / k ^ 2) := (Nat.odd_mul.mp (hm_eq ▸ hodd_m)).2
            have hL_lt : L < m / k ^ 2 := by
              refine (Nat.div_lt_iff_lt_mul hk2_pos).mpr ?_
              rw [mul_comm, hm_eq]
              exact hmI.1
            have hr_le : m / k ^ 2 ≤ U' := by
              refine (Nat.le_div_iff_mul_le hk2_pos).mpr ?_
              rw [mul_comm, hm_eq]
              exact hmI.2
            exact ⟨⟨hL_lt, hr_le⟩, hodd_r⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            have hdvd1 := (Finset.mem_filter.mp hm₁).2
            have hdvd2 := (Finset.mem_filter.mp hm₂).2
            rw [← Nat.mul_div_cancel' hdvd1, ← Nat.mul_div_cancel' hdvd2, heq]
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hr
            rcases hr with ⟨⟨hL_lt, hr_le⟩, hodd_r⟩
            refine ⟨k ^ 2 * r, ?_, Nat.mul_div_right r hk2_pos⟩
            have hpm : p < k ^ 2 * r := by
              rw [mul_comm]
              exact (Nat.div_lt_iff_lt_mul hk2_pos).mp hL_lt
            have hmU : k ^ 2 * r ≤ U := by
              rw [mul_comm]
              exact (Nat.le_div_iff_mul_le hk2_pos).mp hr_le
            have hodd_m : Odd (k ^ 2 * r) := hk2_odd.mul hodd_r
            simp only [I_odd, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc]
            exact ⟨⟨⟨hpm, hmU⟩, hodd_m⟩, dvd_mul_right (k ^ 2) r⟩
          · intro m _
            rfl
        have hk2_le_K₀2 : k ^ 2 ≤ K₀ ^ 2 := Nat.pow_le_pow_left hk_le_K₀ 2
        have h10k2_le_p : 10 * k ^ 2 ≤ p := by nlinarith only [hk2_le_K₀2, h10_K₀2_le_p]
        have hL_ge10 : 10 ≤ L := (Nat.le_div_iff_mul_le hk2_pos).mpr (by linarith only [h10k2_le_p])
        have hL_ge1 : 1 ≤ L := by omega
        have hLU : L ≤ U' := Nat.div_le_div_right (by omega : p ≤ U)
        have hL2_ge1 : 1 ≤ L / 2 := by omega
        have hLU2 : L / 2 ≤ U' / 2 := Nat.div_le_div_right hLU
        have hsplit_odd :
            (∑ r ∈ Finset.Ioc L U', jacobiTwoSqDivSum r) =
              (∑ r ∈ (Finset.Ioc L U').filter Odd, jacobiTwoSqDivSum r) +
                (∑ r ∈ (Finset.Ioc L U').filter (fun r ↦ ¬ Odd r), jacobiTwoSqDivSum r) :=
          (Finset.sum_filter_add_sum_filter_not (Finset.Ioc L U') Odd jacobiTwoSqDivSum).symm
        have heven_bij :
            (∑ r ∈ (Finset.Ioc L U').filter (fun r ↦ ¬ Odd r), jacobiTwoSqDivSum r) =
              ∑ r' ∈ Finset.Ioc (L / 2) (U' / 2), jacobiTwoSqDivSum r' := by
          refine Finset.sum_bij' (fun r _ ↦ r / 2) (fun r' _ ↦ 2 * r') ?_ ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.odd_iff] at hr ⊢
            omega
          · intro r' hr'
            simp only [Finset.mem_Ioc, Finset.mem_filter, Nat.odd_iff] at hr' ⊢
            omega
          · intro r hr
            simp only [Finset.mem_filter, Nat.odd_iff] at hr
            omega
          · intro r' _
            omega
          · intro r hr
            simp only [Finset.mem_filter, Nat.odd_iff] at hr
            have hr_eq : r = 2 * (r / 2) := by omega
            conv_lhs => rw [hr_eq]
            exact jacobiTwoSqDivSum_mul_two_and_prime_eval.2.1 (r / 2)
        have hspan1 : ((U' - L : ℕ) : ℝ) ≤ 3 * Real.sqrt (L : ℝ) := by
          by_cases hk1_eq : k = 1
          · subst hk1_eq
            have hL_eq : L = p := by simp [L]
            have hU_eq' : U' = U := by simp [U']
            rw [hL_eq, hU_eq', show U - p = H by omega]
            exact hH_le_3sqrt
          · have hk2 : 2 ≤ k := by omega
            have hk2_ge2 : 2 ≤ k ^ 2 := by nlinarith only [hk2]
            have hm5 : 5 * k ^ 2 ≤ p := by omega
            have hU_eq' : U' = (p + H) / k ^ 2 := by rw [← hU_eq]
            rw [hU_eq']
            exact span_div_le_three_sqrt_of_ge hp_ge hH_sq_le hk2_ge2 hm5
        have hspan2 : ((U' / 2 - L / 2 : ℕ) : ℝ) ≤ 3 * Real.sqrt ((L / 2 : ℕ) : ℝ) := by
          have hL2_eq : L / 2 = p / (2 * k ^ 2) := by
            dsimp [L]
            rw [Nat.div_div_eq_div_mul]
            ring_nf
          have hU2_eq : U' / 2 = (p + H) / (2 * k ^ 2) := by
            dsimp [U']
            rw [← hU_eq, Nat.div_div_eq_div_mul]
            ring_nf
          rw [hL2_eq, hU2_eq]
          exact span_div_le_three_sqrt_of_ge hp_ge hH_sq_le (by omega) (by omega)
        have hbd1_raw := hC₀ L U' hL_ge1 hLU hspan1
        have hbd2_raw := hC₀ (L / 2) (U' / 2) hL2_ge1 hLU2 hspan2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hL_le_div : (L : ℝ) ≤ (p : ℝ) / (k : ℝ) ^ 2 := by
          rw [le_div_iff₀ (pow_pos hk_pos 2)]
          exact_mod_cast Nat.div_mul_le_self p (k ^ 2)
        have hL2_le_div : ((L / 2 : ℕ) : ℝ) ≤ (p : ℝ) / (k : ℝ) ^ 2 := by
          have h1 : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L 2
          exact h1.trans hL_le_div
        have hrpow_div : ((p : ℝ) / (k : ℝ) ^ 2) ^ (23 / 48 : ℝ) =
            (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) := by
          rw [Real.div_rpow hp_pos.le (sq_nonneg _)]
          have hk_sq : ((k : ℝ) ^ (2 : ℕ)) ^ (23 / 48 : ℝ) = (k : ℝ) ^ (23 / 24 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
            norm_num
          rw [hk_sq, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
          congr 2
          norm_num
        have hbd1 : |(∑ r ∈ Finset.Ioc L U', jacobiTwoSqDivSum r) -
              (Real.pi / 4) * ((U' - L : ℕ) : ℝ)| ≤
            C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) := by
          have hle : (L : ℝ) ^ (23 / 48 : ℝ) ≤ ((p : ℝ) / (k : ℝ) ^ 2) ^ (23 / 48 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le_div (by norm_num)
          rw [hrpow_div] at hle
          calc |(∑ r ∈ Finset.Ioc L U', jacobiTwoSqDivSum r) -
                (Real.pi / 4) * ((U' - L : ℕ) : ℝ)|
              ≤ C₀ * (L : ℝ) ^ (23 / 48 : ℝ) := hbd1_raw
            _ ≤ C₀ * ((p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ)) :=
                mul_le_mul_of_nonneg_left hle hC₀_pos.le
            _ = C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) := by ring
        have hbd2 : |(∑ r' ∈ Finset.Ioc (L / 2) (U' / 2), jacobiTwoSqDivSum r') -
              (Real.pi / 4) * ((U' / 2 - L / 2 : ℕ) : ℝ)| ≤
            C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) := by
          have hle : ((L / 2 : ℕ) : ℝ) ^ (23 / 48 : ℝ) ≤ ((p : ℝ) / (k : ℝ) ^ 2) ^ (23 / 48 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hL2_le_div (by norm_num)
          rw [hrpow_div] at hle
          calc |(∑ r' ∈ Finset.Ioc (L / 2) (U' / 2), jacobiTwoSqDivSum r') -
                (Real.pi / 4) * ((U' / 2 - L / 2 : ℕ) : ℝ)|
              ≤ C₀ * ((L / 2 : ℕ) : ℝ) ^ (23 / 48 : ℝ) := hbd2_raw
            _ ≤ C₀ * ((p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ)) :=
                mul_le_mul_of_nonneg_left hle hC₀_pos.le
            _ = C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) := by ring
        have hdiff_k : |((U' - L : ℕ) : ℝ) - (H : ℝ) / (k : ℝ) ^ 2| ≤ 1 := by
          have h := abs_div_sub_div_sub_div_le_one_local (p := p) (H := H) hk2_pos
          have hU' : (p + H) / k ^ 2 = U' := by rw [← hU_eq]
          rw [hU'] at h
          simpa [L, Nat.cast_pow] using h
        have hhalf_diff : |((U' / 2 - L / 2 : ℕ) : ℝ) - ((U' - L : ℕ) : ℝ) / 2| ≤ 1 / 2 := by
          have h1 : 2 * (U' / 2 - L / 2) ≤ (U' - L) + 1 := by omega
          have h2 : (U' - L) ≤ 2 * (U' / 2 - L / 2) + 1 := by omega
          have h1R : 2 * ((U' / 2 - L / 2 : ℕ) : ℝ) ≤ ((U' - L : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          have h2R : ((U' - L : ℕ) : ℝ) ≤ 2 * ((U' / 2 - L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
          exact abs_le.mpr ⟨by linarith only [h1R, h2R], by linarith only [h1R, h2R]⟩
        have hpi_err :
            |(Real.pi / 4) * ((U' - L : ℕ) : ℝ) - (Real.pi / 4) * ((U' / 2 - L / 2 : ℕ) : ℝ) -
                (Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2| ≤ 1 := by
          have hfac :
              (Real.pi / 4) * ((U' - L : ℕ) : ℝ) - (Real.pi / 4) * ((U' / 2 - L / 2 : ℕ) : ℝ) -
                  (Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2 =
                (Real.pi / 4) * ((((U' - L : ℕ) : ℝ) / 2 - ((U' / 2 - L / 2 : ℕ) : ℝ)) +
                  (((U' - L : ℕ) : ℝ) - (H : ℝ) / (k : ℝ) ^ 2) / 2) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (by positivity [Real.pi_pos])]
          have hpi4 : Real.pi / 4 ≤ 1 := by linarith only [Real.pi_lt_four]
          have h_in :
              |(((U' - L : ℕ) : ℝ) / 2 - ((U' / 2 - L / 2 : ℕ) : ℝ)) +
                  (((U' - L : ℕ) : ℝ) - (H : ℝ) / (k : ℝ) ^ 2) / 2| ≤ 1 := by
            have hA : |((U' - L : ℕ) : ℝ) / 2 - ((U' / 2 - L / 2 : ℕ) : ℝ)| ≤ 1 / 2 := by
              rw [abs_sub_comm]
              exact hhalf_diff
            have hB : |(((U' - L : ℕ) : ℝ) - (H : ℝ) / (k : ℝ) ^ 2) / 2| ≤ 1 / 2 := by
              rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              linarith only [hdiff_k]
            linarith only [abs_add_le (((U' - L : ℕ) : ℝ) / 2 - ((U' / 2 - L / 2 : ℕ) : ℝ))
              ((((U' - L : ℕ) : ℝ) - (H : ℝ) / (k : ℝ) ^ 2) / 2), hA, hB]
          nlinarith only [hpi4, h_in, Real.pi_pos]
        rw [hinner_eq]
        set X1 := (∑ r ∈ Finset.Ioc L U', jacobiTwoSqDivSum r) - (Real.pi / 4) * ((U' - L : ℕ) : ℝ)
        set X2 := (∑ r' ∈ Finset.Ioc (L / 2) (U' / 2), jacobiTwoSqDivSum r') -
          (Real.pi / 4) * ((U' / 2 - L / 2 : ℕ) : ℝ)
        set X3 := (Real.pi / 4) * ((U' - L : ℕ) : ℝ) - (Real.pi / 4) * ((U' / 2 - L / 2 : ℕ) : ℝ) -
          (Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2
        have hrearr :
            (∑ r ∈ (Finset.Ioc L U').filter Odd, jacobiTwoSqDivSum r) -
                (Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2 =
              X1 - X2 + X3 := by
          dsimp [X1, X2, X3]
          rw [hsplit_odd, heven_bij]
          ring
        rw [hrearr]
        have htri : |X1 - X2 + X3| ≤ |X1| + |X2| + |X3| := by
          calc |X1 - X2 + X3| ≤ |X1 - X2| + |X3| := abs_add_le _ _
            _ ≤ (|X1| + |X2|) + |X3| := add_le_add (abs_sub _ _) le_rfl
        linarith only [htri, hbd1, hbd2, hpi_err]
      have hsum_bd :
          |S_small - M_small| ≤
            ∑ k ∈ T_small, (2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) + 1) := by
        rw [show S_small = ∑ k ∈ T_small,
            (ArithmeticFunction.moebius k : ℝ) *
              ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2) from rfl,
          hM_small_eq, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [← mul_sub, abs_mul]
        have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
        have hterm := hterm_err k hk
        nlinarith only [hmu, hterm, abs_nonneg (ArithmeticFunction.moebius k : ℝ),
          abs_nonneg ((∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)) -
            (Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2)]
      have hT_sub_Icc : T_small ⊆ Finset.Icc 1 K₀ := fun k hk ↦ by
        simp only [T_small, threeModFourSqfree, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨hk.1.1.1, hk.2⟩
      have hIcc_sum_bd :
          ∑ k ∈ T_small, (2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) + 1) ≤
            ∑ k ∈ Finset.Icc 1 K₀,
              (2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub_Icc fun _ _ _ ↦ by positivity
      have hrpow_sum :
          ∑ k ∈ Finset.Icc 1 K₀,
              (2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) + 1) ≤
            48 * C₀ * (p : ℝ) ^ (95 / 192 : ℝ) + (p : ℝ) ^ (95 / 192 : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 := sum_rpow_neg_23_24_le K₀
        have hK₀_rpow : (K₀ : ℝ) ^ (1 / 24 : ℝ) ≤ (p : ℝ) ^ (1 / 64 : ℝ) := by
          calc (K₀ : ℝ) ^ (1 / 24 : ℝ)
              ≤ ((p : ℝ) ^ (3 / 8 : ℝ)) ^ (1 / 24 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hK₀_le_rpow (by norm_num)
            _ = (p : ℝ) ^ (1 / 64 : ℝ) := by
                rw [← Real.rpow_mul hp_pos.le]
                norm_num
        have h2 : 2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) *
            ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) ^ (-23 / 24 : ℝ) ≤
            48 * C₀ * (p : ℝ) ^ (95 / 192 : ℝ) := by
          calc 2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) *
              ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) ^ (-23 / 24 : ℝ)
              ≤ 2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (24 * (K₀ : ℝ) ^ (1 / 24 : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ 2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (24 * (p : ℝ) ^ (1 / 64 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK₀_rpow (by norm_num)) (by positivity)
            _ = 48 * C₀ * ((p : ℝ) ^ (23 / 48 : ℝ) * (p : ℝ) ^ (1 / 64 : ℝ)) := by ring
            _ = 48 * C₀ * (p : ℝ) ^ (95 / 192 : ℝ) := by
                congr 1
                rw [← Real.rpow_add hp_pos]
                norm_num
        have h3 : (∑ _k ∈ Finset.Icc 1 K₀, (1 : ℝ)) ≤ (p : ℝ) ^ (95 / 192 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
            show K₀ + 1 - 1 = K₀ by omega]
          exact hK₀_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num))
        linarith only [h2, h3]
      linarith only [hsum_bd, hIcc_sum_bd, hrpow_sum]
    have hM_small_err :
        |M_small - pureOneModFourDivisorConst * (H : ℝ)| ≤ 6 * (p : ℝ) ^ (95 / 192 : ℝ) := by
      have htsum_eq :
          pureOneModFourDivisorConst = (Real.pi / 8) * ∑' k : ℕ, pureOneModFourTerm k := rfl
      have hIcc_range :
          ∑ k ∈ Finset.Icc 1 K₀, pureOneModFourTerm k =
            ∑ k ∈ Finset.range (K₀ + 1), pureOneModFourTerm k := by
        have hsplit_r : Finset.range (K₀ + 1) = insert 0 (Finset.Icc 1 K₀) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hsplit_r, Finset.sum_insert (by simp)]
        have h0 : pureOneModFourTerm 0 = 0 := by simp [pureOneModFourTerm]
        rw [h0, zero_add]
      have hsplit_tsum := summable_pureOneModFourTerm.sum_add_tsum_nat_add (K₀ + 1)
      have hdiff_tsum :
          (∑ k ∈ Finset.Icc 1 K₀, pureOneModFourTerm k) - ∑' k : ℕ, pureOneModFourTerm k =
            -(∑' k : ℕ, pureOneModFourTerm (k + (K₀ + 1))) := by
        rw [hIcc_range, ← hsplit_tsum]
        ring
      have hfac :
          M_small - pureOneModFourDivisorConst * (H : ℝ) =
            (Real.pi / 8) * (H : ℝ) *
              (-(∑' k : ℕ, pureOneModFourTerm (k + (K₀ + 1)))) := by
        rw [show M_small = (Real.pi / 8) * (H : ℝ) * ∑ k ∈ Finset.Icc 1 K₀, pureOneModFourTerm k from rfl,
          htsum_eq, ← hdiff_tsum]
        ring
      rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by positivity [Real.pi_pos])]
      have htail := abs_tsum_pureOneModFourTerm_tail_le K₀ hK₀_pos
      have hpi8 : Real.pi / 8 ≤ 1 := by linarith only [Real.pi_lt_four]
      have hH_rpow : (H : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact hH_le_3sqrt
      have hK₀_inv : 1 / (K₀ : ℝ) ≤ 2 * (p : ℝ) ^ (-3 / 8 : ℝ) := by
        have hK₀_pos_R : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_pos
        rw [div_le_iff₀ hK₀_pos_R, mul_assoc]
        have h1 : (p : ℝ) ^ (-3 / 8 : ℝ) * (K₀ : ℝ) = (K₀ : ℝ) / (p : ℝ) ^ (3 / 8 : ℝ) := by
          rw [show (-3 / 8 : ℝ) = -(3 / 8 : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
            mul_comm, ← div_eq_mul_inv]
        rw [h1]
        have h2 : (1 : ℝ) ≤ 2 * (K₀ : ℝ) / (p : ℝ) ^ (3 / 8 : ℝ) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith only [hrpow_le_2K₀])
        rw [mul_div_assoc] at h2
        exact h2
      have h18_le : (p : ℝ) ^ (1 / 8 : ℝ) ≤ (p : ℝ) ^ (95 / 192 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      calc (Real.pi / 8) * (H : ℝ) * |∑' k : ℕ, pureOneModFourTerm (k + (K₀ + 1))|
          ≤ (1 * (3 * (p : ℝ) ^ (1 / 2 : ℝ))) * (2 * (p : ℝ) ^ (-3 / 8 : ℝ)) :=
            mul_le_mul (mul_le_mul hpi8 hH_rpow (Nat.cast_nonneg _) (by norm_num))
              (htail.trans hK₀_inv) (abs_nonneg _) (by positivity)
        _ = 6 * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-3 / 8 : ℝ)) := by ring
        _ = 6 * (p : ℝ) ^ (1 / 8 : ℝ) := by
            congr 1
            rw [← Real.rpow_add hp_pos]
            norm_num
        _ ≤ 6 * (p : ℝ) ^ (95 / 192 : ℝ) := mul_le_mul_of_nonneg_left h18_le (by norm_num)
    have hS_large_err : |S_large| ≤ 8 * (p : ℝ) ^ (95 / 192 : ℝ) := by
      set R₀ := U / (K₀ + 1) ^ 2
      set P_large := T_large.sigma (fun k ↦ I_odd.filter (fun m ↦ k ^ 2 ∣ m))
      have hS_large_bd1 :
          |S_large| ≤ ∑ x ∈ P_large, 2 * Real.sqrt ((x.2 / x.1 ^ 2 : ℕ) : ℝ) := by
        have hsigma :
            ∑ k ∈ T_large, ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m),
                2 * Real.sqrt ((m / k ^ 2 : ℕ) : ℝ) =
              ∑ x ∈ P_large, 2 * Real.sqrt ((x.2 / x.1 ^ 2 : ℕ) : ℝ) := by
          dsimp only [P_large]
          exact Finset.sum_sigma' T_large (fun k ↦ I_odd.filter (fun m ↦ k ^ 2 ∣ m))
            (fun k m ↦ 2 * Real.sqrt ((m / k ^ 2 : ℕ) : ℝ))
        rw [← hsigma]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [abs_mul]
        have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
        have hinner_bd :
            |∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)| ≤
              ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), 2 * Real.sqrt ((m / k ^ 2 : ℕ) : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          simp only [I_odd, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hm
          rcases hm with ⟨⟨hmI, _⟩, hk2_dvd⟩
          have hr1 : 1 ≤ m / k ^ 2 := by
            simp only [T_large, threeModFourSqfree, Finset.mem_filter, Finset.mem_Icc] at hk
            have hk1 : 1 ≤ k := hk.1.1.1
            have hk2_pos : 0 < k ^ 2 := pow_pos hk1 2
            exact (Nat.le_div_iff_mul_le hk2_pos).mpr (by have := Nat.le_of_dvd (by omega) hk2_dvd; linarith)
          exact abs_jacobiTwoSqDivSum_le_two_sqrt hr1
        calc |(ArithmeticFunction.moebius k : ℝ)| *
              |∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)|
            ≤ 1 * ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), 2 * Real.sqrt ((m / k ^ 2 : ℕ) : ℝ) :=
              mul_le_mul hmu hinner_bd (abs_nonneg _) (by norm_num)
          _ = ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), 2 * Real.sqrt ((m / k ^ 2 : ℕ) : ℝ) := one_mul _
      have hinj : ∀ x₁ ∈ P_large, ∀ x₂ ∈ P_large,
          x₁.2 / x₁.1 ^ 2 = x₂.2 / x₂.1 ^ 2 → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_sigma.mp hx₁ with ⟨hx₁_T, hx₁_m⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨hx₂_T, hx₂_m⟩
        simp only [T_large, threeModFourSqfree, Finset.mem_filter, Finset.mem_Icc] at hx₁_T hx₂_T
        simp only [I_odd, Finset.mem_filter] at hx₁_m hx₂_m
        have hk₁1 : 1 ≤ x₁.1 := hx₁_T.1.1.1
        have hk₂1 : 1 ≤ x₂.1 := hx₂_T.1.1.1
        set r := x₁.2 / x₁.1 ^ 2
        have hm₁_eq : r * x₁.1 ^ 2 = x₁.2 := by
          rw [mul_comm]
          exact Nat.mul_div_cancel' hx₁_m.2
        have hm₂_eq : r * x₂.1 ^ 2 = x₂.2 := by
          rw [heq, mul_comm]
          exact Nat.mul_div_cancel' hx₂_m.2
        have hm₁_mem : r * x₁.1 ^ 2 ∈ counterexampleInterval n := hm₁_eq ▸ hx₁_m.1.1
        have hm₂_mem : r * x₂.1 ^ 2 ∈ counterexampleInterval n := hm₂_eq ▸ hx₂_m.1.1
        have hr1 : 1 ≤ r := by
          have hm₁I := hx₁_m.1.1
          rw [counterexampleInterval, Finset.mem_Ioc] at hm₁I
          have := Nat.le_of_dvd (by omega) hx₁_m.2
          exact (Nat.le_div_iff_mul_le (pow_pos hk₁1 2)).mpr (by linarith)
        have hk_eq : x₁.1 = x₂.1 :=
          eq_of_mul_sq_mem_counterexampleInterval hr1 hk₁1 hk₂1 hm₁_mem hm₂_mem
        have hm_eq : x₁.2 = x₂.2 := by rw [← hm₁_eq, ← hm₂_eq, hk_eq]
        cases x₁; cases x₂
        dsimp at hk_eq hm_eq
        subst hk_eq; subst hm_eq
        rfl
      have himg_sub : P_large.image (fun x ↦ (x.2 / x.1 ^ 2 : ℕ)) ⊆ Finset.Icc 1 R₀ := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
        rcases Finset.mem_sigma.mp hx with ⟨hx_T, hx_m⟩
        simp only [T_large, threeModFourSqfree, Finset.mem_filter, Finset.mem_Icc] at hx_T
        simp only [I_odd, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hx_m
        have hk1 : 1 ≤ x.1 := hx_T.1.1.1
        have hk_ge : K₀ + 1 ≤ x.1 := by omega
        have hk2_ge : (K₀ + 1) ^ 2 ≤ x.1 ^ 2 := Nat.pow_le_pow_left hk_ge 2
        have hr1 : 1 ≤ x.2 / x.1 ^ 2 := by
          have := Nat.le_of_dvd (by omega) hx_m.2
          exact (Nat.le_div_iff_mul_le (pow_pos hk1 2)).mpr (by linarith)
        have hr_le : x.2 / x.1 ^ 2 ≤ R₀ :=
          le_trans (Nat.div_le_div_right hx_m.1.1.2) (Nat.div_le_div_left hk2_ge (by positivity))
        exact Finset.mem_Icc.mpr ⟨hr1, hr_le⟩
      have hsum_img :
          ∑ x ∈ P_large, 2 * Real.sqrt ((x.2 / x.1 ^ 2 : ℕ) : ℝ) =
            ∑ r ∈ P_large.image (fun x ↦ (x.2 / x.1 ^ 2 : ℕ)), 2 * Real.sqrt ((r : ℕ) : ℝ) := by
        symm
        exact Finset.sum_image (f := fun r : ℕ ↦ 2 * Real.sqrt (r : ℝ))
          (fun x₁ hx₁ x₂ hx₂ heq ↦ hinj x₁ hx₁ x₂ hx₂ heq)
      have hsum_Icc :
          ∑ r ∈ P_large.image (fun x ↦ (x.2 / x.1 ^ 2 : ℕ)), 2 * Real.sqrt ((r : ℕ) : ℝ) ≤
            ∑ r ∈ Finset.Icc 1 R₀, 2 * Real.sqrt (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
      have hR₀_le : (R₀ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have hK₀1_ge : (p : ℝ) ^ (3 / 8 : ℝ) < ((K₀ + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one _
        have hK₀1_sq : (p : ℝ) ^ (3 / 4 : ℝ) ≤ ((K₀ + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : ((p : ℝ) ^ (3 / 8 : ℝ)) ^ (2 : ℕ) ≤ ((K₀ + 1 : ℕ) : ℝ) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hK₀1_ge.le 2
          have h2 : ((p : ℝ) ^ (3 / 8 : ℝ)) ^ (2 : ℕ) = (p : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
            norm_num
          linarith only [h1, h2]
        have hU_R : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_lt_2p.le
        have hR₀_div : (R₀ : ℝ) ≤ (U : ℝ) / ((K₀ + 1 : ℕ) : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self U ((K₀ + 1) ^ 2)
        calc (R₀ : ℝ) ≤ (U : ℝ) / ((K₀ + 1 : ℕ) : ℝ) ^ 2 := hR₀_div
          _ ≤ (2 * (p : ℝ)) / (p : ℝ) ^ (3 / 4 : ℝ) :=
              div_le_div₀ (by positivity) hU_R (by positivity) hK₀1_sq
          _ = 2 * ((p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]; ring
          _ = 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
              congr 1
              conv_lhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
              rw [← Real.rpow_add hp_pos]
              norm_num
      have hIcc_bd :
          ∑ r ∈ Finset.Icc 1 R₀, 2 * Real.sqrt (r : ℝ) ≤ 8 * (p : ℝ) ^ (95 / 192 : ℝ) := by
        have hterm_le : ∀ r ∈ Finset.Icc 1 R₀, 2 * Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt (R₀ : ℝ) := by
          intro r hr
          rw [Finset.mem_Icc] at hr
          gcongr
          exact hr.2
        have h1 : ∑ r ∈ Finset.Icc 1 R₀, 2 * Real.sqrt (r : ℝ) ≤
            (R₀ : ℝ) * (2 * Real.sqrt (R₀ : ℝ)) := by
          calc ∑ r ∈ Finset.Icc 1 R₀, 2 * Real.sqrt (r : ℝ)
              ≤ ∑ _r ∈ Finset.Icc 1 R₀, 2 * Real.sqrt (R₀ : ℝ) := Finset.sum_le_sum hterm_le
            _ = ((Finset.Icc 1 R₀).card : ℝ) * (2 * Real.sqrt (R₀ : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = (R₀ : ℝ) * (2 * Real.sqrt (R₀ : ℝ)) := by
                rw [Nat.card_Icc]
                simp
        have hsqrt_R₀ : Real.sqrt (R₀ : ℝ) ≤ Real.sqrt 2 * (p : ℝ) ^ (1 / 8 : ℝ) := by
          calc Real.sqrt (R₀ : ℝ) ≤ Real.sqrt (2 * (p : ℝ) ^ (1 / 4 : ℝ)) :=
                Real.sqrt_le_sqrt hR₀_le
            _ = Real.sqrt 2 * Real.sqrt ((p : ℝ) ^ (1 / 4 : ℝ)) :=
                Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 2 * (p : ℝ) ^ (1 / 8 : ℝ) := by
                congr 1
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]
                norm_num
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by
          have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
          rwa [Real.sqrt_sq (by norm_num)] at h
        have h38_le : (p : ℝ) ^ (3 / 8 : ℝ) ≤ (p : ℝ) ^ (95 / 192 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
        calc ∑ r ∈ Finset.Icc 1 R₀, 2 * Real.sqrt (r : ℝ)
            ≤ (R₀ : ℝ) * (2 * Real.sqrt (R₀ : ℝ)) := h1
          _ ≤ (2 * (p : ℝ) ^ (1 / 4 : ℝ)) * (2 * (2 * (p : ℝ) ^ (1 / 8 : ℝ))) := by
              refine mul_le_mul hR₀_le ?_ (by positivity) (by positivity)
              have : Real.sqrt (R₀ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 8 : ℝ) :=
                hsqrt_R₀.trans (mul_le_mul_of_nonneg_right hsqrt2 (by positivity))
              linarith only [this]
          _ = 8 * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = 8 * (p : ℝ) ^ (3 / 8 : ℝ) := by
              congr 1
              rw [← Real.rpow_add hp_pos]
              norm_num
          _ ≤ 8 * (p : ℝ) ^ (95 / 192 : ℝ) := by linarith only [h38_le]
      linarith only [hS_large_bd1, hsum_img, hsum_Icc, hIcc_bd]
    have hrearr :
        S_pure - pureOneModFourDivisorConst * (H : ℝ) =
          (S_small - M_small) + (M_small - pureOneModFourDivisorConst * (H : ℝ)) + S_large := by
      rw [hsplit_k]
      ring
    have htot_bd :
        |S_pure - pureOneModFourDivisorConst * (H : ℝ)| ≤
          C_tot * (p : ℝ) ^ (95 / 192 : ℝ) := by
      rw [hrearr]
      have htri :
          |(S_small - M_small) + (M_small - pureOneModFourDivisorConst * (H : ℝ)) + S_large| ≤
            |S_small - M_small| + |M_small - pureOneModFourDivisorConst * (H : ℝ)| + |S_large| := by
        calc |(S_small - M_small) + (M_small - pureOneModFourDivisorConst * (H : ℝ)) + S_large|
            ≤ |(S_small - M_small) + (M_small - pureOneModFourDivisorConst * (H : ℝ))| + |S_large| :=
              abs_add_le _ _
          _ ≤ |S_small - M_small| + |M_small - pureOneModFourDivisorConst * (H : ℝ)| + |S_large| :=
              add_le_add (abs_add_le _ _) le_rfl
      have hC_ge : C_large ≤ C_tot := le_max_right _ _
      have hrpow_nn : 0 ≤ (p : ℝ) ^ (95 / 192 : ℝ) := by positivity
      calc |(S_small - M_small) + (M_small - pureOneModFourDivisorConst * (H : ℝ)) + S_large|
          ≤ (48 * C₀ + 1) * (p : ℝ) ^ (95 / 192 : ℝ) +
              6 * (p : ℝ) ^ (95 / 192 : ℝ) + 8 * (p : ℝ) ^ (95 / 192 : ℝ) := by
            linarith only [htri, hS_small_err, hM_small_err, hS_large_err]
        _ = (48 * C₀ + 15) * (p : ℝ) ^ (95 / 192 : ℝ) := by ring
        _ ≤ C_large * (p : ℝ) ^ (95 / 192 : ℝ) := by
            dsimp [C_large]
            nlinarith only [hrpow_nn]
        _ ≤ C_tot * (p : ℝ) ^ (95 / 192 : ℝ) :=
            mul_le_mul_of_nonneg_right hC_ge hrpow_nn
    exact htot_bd

/-- **T186.4 (Exact All-`n` Zero-Correction Binary Jacobi Cofactor Inequality)**:
Across every `n : ℕ`, `1 (mod 4)` primes in `I_n` (`weight 2`) plus `1 (mod 4)` prime cofactors `d * q ∈ I_n`
across all odd `3 ≤ d ≤ ⌊√p_n⌋` (`weight 2 * J(d)`) inject disjointly into `(counterexampleInterval n).filter Odd`. -/
theorem two_mul_sum_jacobi_one_mod_four_prime_cofactors_le (n : ℕ) :
    2 * (((counterexampleInterval n).filter (fun q ↦ q.Prime ∧ q % 4 = 1)).card : ℝ) +
    2 * (∑ d ∈ (Finset.Icc 3 (Nat.sqrt (nthPrime n))).filter Odd,
      jacobiTwoSqDivSum d *
        (((Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1)).card : ℝ)) ≤
    ∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set s := Nat.sqrt p
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hs1 : 1 ≤ s := by
    have : 1 ^ 2 ≤ p := by omega
    exact Nat.le_sqrt'.mpr this
  set I_odd := (counterexampleInterval n).filter Odd
  set P₀ := (counterexampleInterval n).filter (fun q ↦ q.Prime ∧ q % 4 = 1)
  set D_odd := (Finset.Icc 3 s).filter Odd
  let Q_d : ℕ → Finset ℕ := fun d ↦ (Finset.Ioc (p / d) (U / d)).filter (fun q ↦ q.Prime ∧ q % 4 = 1)
  set S_cof := D_odd.sigma Q_d
  have hP₀_sub : P₀ ⊆ I_odd := by
    intro q hq
    simp only [P₀, I_odd, Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, Nat.odd_iff.mpr (by omega)⟩
  have hP₀_sum : ∑ q ∈ P₀, jacobiTwoSqDivSum q = 2 * (P₀.card : ℝ) := by
    have hterm : ∀ q ∈ P₀, jacobiTwoSqDivSum q = 2 := by
      intro q hq
      simp only [P₀, Finset.mem_filter] at hq
      rcases hq with ⟨_, hqP, hq4⟩
      have hq2 : q ≠ 2 := by omega
      rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.1 q hqP]
      simp [hq2, hq4]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  have hs_lt_q : ∀ x ∈ S_cof, s < x.2 := by
    intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
    simp only [D_odd, Finset.mem_filter, Finset.mem_Icc] at hx1
    simp only [Q_d, Finset.mem_filter, Finset.mem_Ioc] at hx2
    have hd_pos : 0 < x.1 := by omega
    have hpx : p < x.1 * x.2 := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd_pos).mp hx2.1.1
    have hsq_le : s ^ 2 ≤ p := by
      rw [sq]
      exact Nat.sqrt_le p
    have hss : s * s < s * x.2 := by nlinarith only [hsq_le, hpx, hx1.1.2]
    exact Nat.lt_of_mul_lt_mul_left hss
  have hScof_sub : S_cof.image (fun x ↦ x.1 * x.2) ⊆ I_odd := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
    simp only [D_odd, Finset.mem_filter, Finset.mem_Icc] at hx1
    simp only [Q_d, Finset.mem_filter, Finset.mem_Ioc] at hx2
    have hd_pos : 0 < x.1 := by omega
    have hpm : p < x.1 * x.2 := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd_pos).mp hx2.1.1
    have hmU : x.1 * x.2 ≤ U := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd_pos).mp hx2.1.2
    have hq_odd : Odd x.2 := Nat.odd_iff.mpr (by omega)
    simp only [I_odd, Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc]
    exact ⟨⟨hpm, hmU⟩, hx1.2.mul hq_odd⟩
  have hdisj : Disjoint P₀ (S_cof.image (fun x ↦ x.1 * x.2)) := by
    rw [Finset.disjoint_left]
    intro m hmP hmS
    simp only [P₀, Finset.mem_filter] at hmP
    rcases Finset.mem_image.mp hmS with ⟨x, hx, rfl⟩
    have hx_s := hs_lt_q x hx
    rcases Finset.mem_sigma.mp hx with ⟨hx1, _⟩
    simp only [D_odd, Finset.mem_filter, Finset.mem_Icc] at hx1
    rcases hmP.2.1.eq_one_or_self_of_dvd x.1 (dvd_mul_right _ _) with h1 | heq
    · omega
    · have : x.1 * x.2 = x.1 * 1 := by simpa using heq.symm
      have : x.2 = 1 := Nat.mul_left_cancel (by omega) this
      omega
  have hinj : ∀ x₁ ∈ S_cof, ∀ x₂ ∈ S_cof, x₁.1 * x₁.2 = x₂.1 * x₂.2 → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁_s := hs_lt_q x₁ hx₁
    have hx₂_s := hs_lt_q x₂ hx₂
    rcases Finset.mem_sigma.mp hx₁ with ⟨hx₁1, hx₁2⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨hx₂1, hx₂2⟩
    simp only [D_odd, Finset.mem_filter, Finset.mem_Icc] at hx₁1 hx₂1
    simp only [Q_d, Finset.mem_filter] at hx₁2 hx₂2
    have hq₁P : x₁.2.Prime := hx₁2.2.1
    have hq₂P : x₂.2.Prime := hx₂2.2.1
    have hdvd : x₁.2 ∣ x₂.1 * x₂.2 := ⟨x₁.1, heq.symm.trans (mul_comm x₁.1 x₁.2)⟩
    have hq₁_dvd_q₂ : x₁.2 ∣ x₂.2 := by
      rcases hq₁P.dvd_mul.mp hdvd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1
        omega
      · exact h2
    have hq_eq : x₁.2 = x₂.2 := (Nat.prime_dvd_prime_iff_eq hq₁P hq₂P).mp hq₁_dvd_q₂
    have hd_eq : x₁.1 = x₂.1 := by
      rw [hq_eq] at heq
      exact Nat.mul_right_cancel hq₂P.pos heq
    cases x₁; cases x₂
    dsimp at hd_eq hq_eq
    subst hd_eq; subst hq_eq
    rfl
  have hScof_sum :
      ∑ m ∈ S_cof.image (fun x ↦ x.1 * x.2), jacobiTwoSqDivSum m =
        2 * (∑ d ∈ D_odd, jacobiTwoSqDivSum d * ((Q_d d).card : ℝ)) := by
    rw [Finset.sum_image (fun x₁ hx₁ x₂ hx₂ heq ↦ hinj x₁ hx₁ x₂ hx₂ heq)]
    have hterm : ∀ x ∈ S_cof, jacobiTwoSqDivSum (x.1 * x.2) = 2 * jacobiTwoSqDivSum x.1 := by
      intro x hx
      have hx_s := hs_lt_q x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      simp only [D_odd, Finset.mem_filter, Finset.mem_Icc] at hx1
      simp only [Q_d, Finset.mem_filter] at hx2
      have hqP : x.2.Prime := hx2.2.1
      have hq4 : x.2 % 4 = 1 := hx2.2.2
      have hq2 : x.2 ≠ 2 := by omega
      have hndvd : ¬ x.2 ∣ x.1 := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hcop : Nat.Coprime x.1 x.2 := (hqP.coprime_iff_not_dvd.mpr hndvd).symm
      rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.1 _ _ hcop,
        jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.1 x.2 hqP]
      simp [hq2, hq4]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hsub_union : P₀ ∪ S_cof.image (fun x ↦ x.1 * x.2) ⊆ I_odd :=
    Finset.union_subset hP₀_sub hScof_sub
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_union
    (fun m _ _ ↦ jacobiTwoSqDivSum_nonneg_and_mul_log_eq.1 m)
  rw [Finset.sum_union hdisj, hP₀_sum, hScof_sum] at hle
  exact hle

end Andrica
