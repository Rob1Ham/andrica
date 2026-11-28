import Andrica.JacobiBuchstabRamifiedDecomposition
import Andrica.MidpointModFourAndSmoothGcdRigidity
import Andrica.SquarefreeShortInterval
import Andrica.QuarterRoughnessTrichotomy
import Andrica.BalancedSemiprimeRoughnessPartition
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Task `T184` — Square-Ramified `3 (mod 4)` Jacobi Invariance, Exact Möbius-Square Elimination & Pure-`ℳ₁` Gateway `3Z''`

Isolated Neon proof task (`Andrica/Tasks/T184_PureOneModFourMobiusSquareGateway.lean`).
Read `Andrica/JacobiBuchstabRamifiedDecomposition.lean` (`T173`, WHOLE FILE — 420 lines),
`Andrica/UnconditionalShortIntervalJacobiAsymptotic.lean` (`T168.3`–`T168.4`, lines `1425–1618`),
`Andrica/SquarefreeSixPiSqAsymptotic.lean` (`T84`, lines `45–260`), and
`Andrica/SquarefreeShortInterval.lean` (`card_mul_sq_mem_counterexampleInterval_le_one`) first!

Gate-0 verified with **`0` violations** (`v1 = 0` across `200,000` integers, `v2 = 0` across `25,000` odd integers,
`v3_span = 0` across primes up to `10^7`) in `research/scratch/wave38_jacobi_buchstab_endgame_audit.py` and
`research/scratch/wave38_gate0_t175_t178_master.py`:
Eliminates **100% of `3 (mod 4)` primes** (including the entire square-ramified sum `S_{ram 3 mod 4}` from `Gateway 3Z'`!)
via exact Möbius-square inclusion-exclusion, yielding the unconditional `O(p_n^{95/192})` short-interval pure-`ℳ₁` divisor
asymptotic and **Pure-`ℳ₁` Endgame Gateway `3Z''`**.

### Exact Step-by-Step Proof Blueprint:
1. **`T184.1` (`jacobiTwoSqDivSum_mul_sq_three_mod_four_eq`)**:
   For `q.Prime`, `q % 4 = 3`, and EVERY `r : ℕ`: `jacobiTwoSqDivSum (q ^ 2 * r) = jacobiTwoSqDivSum r`!
   *15-Line Proof*:
   - If `r = 0`, `q ^ 2 * 0 = 0`, `rfl`.
   - If `r ≠ 0`, let `a := r.factorization q` and `u := ordCompl[q] r`. By `Nat.ordProj_mul_ordCompl_eq_self r q`,
     `q ^ a * u = r`, `q ^ 2 * r = q ^ (a + 2) * u`, and `Nat.coprime_ordCompl hq hr` gives `(q ^ n).Coprime u` (`Nat.Coprime.pow_left`).
   - Apply `jacobiTwoSqDivSum_mul_two_and_prime_eval.1` (`coprime multiplicativity`) to reduce to
     `jacobiTwoSqDivSum (q ^ (a + 2)) = jacobiTwoSqDivSum (q ^ a)`!
   - By `Nat.divisors_prime_pow hq`, `jacobiTwoSqDivSum (q ^ n) = ∑ j ∈ Finset.range (n + 1), chiFourReal (q ^ j)`.
     Peel off `j = a + 1` and `j = a + 2` via `Finset.sum_range_succ`:
     `chiFourReal (q ^ (a + 1)) + chiFourReal (q ^ (a + 2)) = chiFourReal (q ^ (a + 1)) * (1 + chiFourReal q) = 0`
     (`using chiFourReal_mul_and_period_four_sum.1` and `chiFourReal q = -1` since `q % 4 = 3`)!

2. **`T184.2` (`sum_sq_dvd_moebius_three_mod_four_jacobiTwoSqDivSum_eq`)**:
   For `Odd m`, `1 ≤ m`, and `m ≤ M ^ 2`:
   - **Case 1 (`∀ p ∈ m.primeFactors, p % 4 = 1`)**:
     * Show `(threeModFourSqfreeSet M).filter (fun k ↦ k ^ 2 ∣ m) = {1}`:
       `1 ≤ M` (`since 1 ≤ m ≤ M ^ 2`), and if `k ≠ 1` had `k ∈ ...`, `q := k.minFac` has `q ∈ k.primeFactors` (`q % 4 = 3`)
       and `q ∣ k ∣ k ^ 2 ∣ m` (`q ∈ m.primeFactors`, so `q % 4 = 1`, contradiction!).
     * Show every `d ∈ m.divisors` has `d % 4 = 1` (`induct on d` via `Nat.recOnPosPrimePosCoprime` or note `Odd d` and
       if `d % 4 = 3` then `d` cannot have all prime factors `1 mod 4` since a product of `1 mod 4` numbers is `1 mod 4`!).
       Hence `chiFourReal d = 1` for all `d ∈ m.divisors`, giving `jacobiTwoSqDivSum m = (m.divisors.card : ℝ)`.
   - **Case 2 (`¬ ∀ p ∈ m.primeFactors, p % 4 = 1`)**:
     * Since `Odd m`, every `p ∈ m.primeFactors` is odd, so pick `q ∈ m.primeFactors` with `q.Prime`, `q ∣ m`, `q % 4 = 3`.
     * **Subcase 2a (`¬ q ^ 2 ∣ m`)**: For every `k` with `k ^ 2 ∣ m`, `¬ q ∣ k` (`else q ^ 2 ∣ k ^ 2 ∣ m`), so
       `Nat.Coprime (k ^ 2) q`, hence `q ∣ (m / k ^ 2)` while `¬ q ^ 2 ∣ (m / k ^ 2)`. Writing `m / k ^ 2 = q * t` with
       `¬ q ∣ t`, `jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.2` gives `jacobiTwoSqDivSum (m / k ^ 2) = 0` termwise!
     * **Subcase 2b (`q ^ 2 ∣ m`)**: Partition `S := (threeModFourSqfreeSet M).filter (fun k ↦ k ^ 2 ∣ m)` by `q ∣ k`
       (`Finset.sum_filter_add_sum_filter_not`) and biject `S.filter (¬ q ∣ ·)` with `S.filter (q ∣ ·)` via `k₀ ↦ q * k₀`
       and `k₁ ↦ k₁ / q`!
       - Note: `(q * k₀) ^ 2 = q ^ 2 * k₀ ^ 2 ∣ m` by `Nat.Coprime.mul_dvd_of_dvd_of_dvd` (`since ¬ q ∣ k₀` and `q.Prime`),
         and `(q * k₀) ^ 2 ≤ m ≤ M ^ 2 ⟹ q * k₀ ≤ M`!
       - By multiplicativity of `moebius` on coprime `(q, k₀)`, `μ (q * k₀) = - μ k₀`.
       - Since `m / k₀ ^ 2 = q ^ 2 * (m / (q * k₀) ^ 2)`, **`T184.1`** gives
         `jacobiTwoSqDivSum (m / k₀ ^ 2) = jacobiTwoSqDivSum (m / (q * k₀) ^ 2)`, cancelling every pair to `0`!

3. **`T184.3` (`exists_pure_one_mod_four_divisor_short_interval_asymptotic`)**:
   - **Part 1 (`1 / 4 < pureOneModFourDivisorConst ∧ pureOneModFourDivisorConst < Real.pi / 8`)**:
     Let `f (k : ℕ) : ℝ := if 1 ≤ k ∧ Squarefree k ∧ (∀ q ∈ k.primeFactors, q % 4 = 3) then (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 else 0`.
     * Prove `Summable f` (`comparison with hasSum_zeta_two.summable` just like `SquarefreeSixPiSqAsymptotic.lean` line 45!).
     * Split `∑' k, f k = (∑ k ∈ Finset.range 11, f k) + ∑' k, f (k + 11)` (`sum_add_tsum_nat_offset 11` or `hasSum_nat_add_iff' 11`).
     * Evaluate `∑ k ∈ Finset.range 11, f k` explicitly on `k = 0..10`:
       only `k = 1` (`+1`), `k = 3` (`-1/9`), and `k = 7` (`-1/49`) are nonzero (`2, 4, 6, 8, 10` have `2 ∈ primeFactors`,
       `5` has `5 % 4 = 1`, `9` is not squarefree!), so the finite prefix equals `1 - 1 / 9 - 1 / 49 = 383 / 441`!
     * For the tail `k + 11` (`m ≥ 11`): note `f m = 0` for all EVEN `m`, and for all `m ≥ 11`, `|f m| ≤ 1 / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℝ) * (m : ℝ)) = 1 / (m - 1 : ℝ) - 1 / (m : ℝ)`, whose telescoping sum from `m = 11` is **`1 / 10`**!
       Wait: check `383 / 441 + 1 / 10 = 4271 / 4410 < 1` (`4271 < 4410`!) AND `383 / 441 - 1 / 10 = 3389 / 4410 > 3 / 4` (`13556 > 13230`!)!
       EVEN WITHOUT PARITY ON THE TAIL, `m ≥ 11` telescoping `1 / ((k + 10) * (k + 11))` gives `1 / 10`, which ALREADY proves BOTH:
       - `∑' k, f k ≤ 383 / 441 + 1 / 10 = 4271 / 4410 < 1` ⟹ `pureOneModFourDivisorConst < Real.pi / 8`, AND
       - `∑' k, f k ≥ 383 / 441 - 1 / 10 = 3389 / 4410 > 3 / 4`, and with `Real.pi > 3` (`Real.pi_gt_three`),
         `pureOneModFourDivisorConst > (3 / 8) * (3 / 4) = 9 / 32 > 1 / 4 = 8 / 32`!!
       **ZERO parity splitting needed on the tail — plain `1 / ((k + 10) * (k + 11))` telescoping from `11` gives `9 / 32 > 1 / 4` and `4271 / 4410 < 1` in 25 lines!**
   - **Part 2 (`O(p_n^{95/192})` Short-Interval Pure-`ℳ₁` Divisor Sum)**:
     * Absorb `nthPrime n < 16384` into a constant (`since {p_n < 16384}` has bounded LHS & RHS, or `n < 2000` is finite!).
     * For `16384 ≤ p` (`p = nthPrime n`, `U = counterexampleUpper n`, `H = andricaSpan n`):
       Set `M := Nat.sqrt U + 1` (`so m ≤ U < M ^ 2` by `Nat.lt_succ_sqrt' U`), apply **`T184.2`** to every `m ∈ I_n` (`Odd m`),
       and swap `∑_{m ∈ I_n, Odd m}` with `∑_{k ∈ threeModFourSqfreeSet M}`!
       Split `k` at `K₀ := Nat.floor ((p : ℝ) ^ (3 / 8 : ℝ))`:
       - **Small `1 ≤ k ≤ K₀`**: Notice `Odd k` (`every k ∈ threeModFourSqfreeSet M` is odd!), so `Odd (k ^ 2 * r) ↔ Odd r`!
         Thus `∑_{m ∈ I_n, Odd m, k^2 ∣ m} J(m / k^2) = (∑_{r ∈ Ioc (p / k^2) (U / k^2)} J(r)) - (∑_{r' ∈ Ioc (p / (2 * k^2)) (U / (2 * k^2))} J(r'))`
         (`exact mirror of UnconditionalShortIntervalJacobiAsymptotic.lean lines 1507–1616`!).
         Verify the `3 * √L` span condition of `exists_abs_sum_Ioc_divisor_chiFourReal_sub_pi_div_four_le` (`T168.3`) for both
         `L₁ = p / k ^ 2` (`≥ 10` since `p ≥ 16384` and `k ^ 2 ≤ p^{3/4}`) and `L₂ = p / (2 * k ^ 2)` (`≥ 5`):
         each `1 ≤ k ≤ K₀` contributes error `≤ C_J * (p / k ^ 2 : ℝ) ^ (23 / 48) + 4 ≤ C_J * p ^ (23 / 48) / (k : ℝ) ^ (23 / 24) + 4`!
         Bound `∑_{k=1}^{K₀} 1 / (k : ℝ) ^ (23 / 24) ≤ 24 * (K₀ : ℝ) ^ (1 / 24) ≤ 24 * p ^ (1 / 64)` (`via MVT on x ^ (1 / 24)` or
         coarse `1 / k ^ (23 / 24)` integral comparison; note `23 / 48 + 1 / 64 = 95 / 192`!) — OR EVEN SIMPLER:
         Wait: check `(k : ℝ) ^ (1 / 24) - (k - 1 : ℝ) ^ (1 / 24) ≥ (1 / 24) * (k : ℝ) ^ (-23 / 24)` (`by concavity / MVT of x ^ (1 / 24)` on `[k - 1, k]`, `deriv (fun x : ℝ ↦ x ^ (1 / 24 : ℝ))` via `Real.hasDerivAt_rpow_const`!), which telescopes `∑_{k=1}^{K₀} (k : ℝ) ^ (-23 / 24) ≤ 24 * (K₀ : ℝ) ^ (1 / 24)` in **10 lines**!
       - **Large `K₀ < k ≤ M`**:
         * Series tail `|(Real.pi / 8) * H * ∑'_{k > K₀} f k| ≤ O(H / K₀) = O(p ^ (1 / 8)) ≤ O(p ^ (95 / 192))`.
         * Discrete tail `∑_{k ∈ threeModFourSqfreeSet M, K₀ < k} ∑_{m ∈ I_n, Odd m, k^2 ∣ m} J(m / k^2)`:
           Recall `0 ≤ J(r) ≤ (r.divisors.card : ℝ) ≤ 2 * Real.sqrt (r : ℝ)` (`each divisor d of r satisfies d ≤ Nat.sqrt r` or `r / d ≤ Nat.sqrt r`!).
           Swap sum to `r = m / k ^ 2 ≤ U / (K₀ + 1) ^ 2` (`≤ 3 * p ^ (1 / 4)`):
           - For `r = 1`: at most `1` square in `I_n` (`sqrt_succ_sq_mem_and_unique_sq`).
           - For `2 ≤ r ≤ U / (K₀ + 1) ^ 2`: `card_mul_sq_mem_counterexampleInterval_le_one` (`T76.1`) gives at most `1` value of `k`
             with `r * k ^ 2 ∈ I_n`!
           Summing `2 * Real.sqrt (r : ℝ) ≤ 2 * √(3 * p ^ (1 / 4))` over `r ≤ 3 * p ^ (1 / 4)` gives `≤ 12 * p ^ (3 / 8) ≤ 12 * p ^ (95 / 192)`!

4. **`T184.4` (`exists_pure_one_mod_four_buchstab_gateway`, Endgame Gateway `3Z''`)**:
   - Mirror `exists_jacobi_buchstab_semiprime_pi_annulus_gateway` (`JacobiBuchstabRamifiedDecomposition.lean` lines `330–419`) on
     `M1_set := (counterexampleInterval n).filter (fun m ↦ Odd m ∧ ∀ p ∈ m.primeFactors, p % 4 = 1)`:
   - Split `M1_set` into `m.minFac < d n` (`smooth pure-ℳ₁`) and `d n ≤ m.minFac` (`rough pure-ℳ₁`).
   - Peel off the optional square `sqA := (Nat.sqrt (nthPrime n) + 1) ^ 2` (`contributing ≤ 3` to `(m.divisors.card : ℝ)` when `d n ≤ sqA.minFac`
     since `(Nat.sqrt p + 1).Prime` just as in `JacobiBuchstabRamifiedDecomposition.lean` lines `370–398`!).
   - On `m ∈ M1_set` with `d n ≤ m.minFac` and `m ≠ sqA` (`where U_n < (d n)^3`):
     By `primeFactorsList_length_le_two_of_cube_gt` (`Ω(m) ≤ 2`), either `m.Prime` (`with m % 4 = 1` and `m.divisors.card = 2`)
     or `m = q₁ * q₂` with `q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ d n ≤ q₁ ∧ q₁ % 4 = 1 ∧ q₂ % 4 = 1` (`with m.divisors.card = 4`,
     exact bijection as in `JacobiBuchstabRamifiedDecomposition.lean` lines `195–325`)!
   - Conclude `0 < ((counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card ⟹ AndricaAt n`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Squarefree integers in `[1, M]` whose prime factors are all `≡ 3 (mod 4)`. -/
def threeModFourSqfreeSet (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun k ↦ Squarefree k ∧ ∀ q ∈ k.primeFactors, q % 4 = 3)

/-- Exact asymptotic density constant `(π / 8) * ∏_{q ≡ 3 (mod 4)} (1 - 1 / q^2) ≈ 0.3361932...`
for `∑_{m ∈ I_n, ∀ p ∣ m, p ≡ 1 (mod 4)} τ(m)`, written in series form over `3 (mod 4)`-supported squarefree `k`. -/
noncomputable def pureOneModFourDivisorConst : ℝ :=
  (Real.pi / 8) *
    ∑' k : ℕ,
      if 1 ≤ k ∧ Squarefree k ∧ (∀ q ∈ k.primeFactors, q % 4 = 3) then
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
      else 0

/-- **T184.1 (Universal Square-Ramified `3 (mod 4)` Jacobi Divisor-Sum Invariance)**:
For every prime `q ≡ 3 (mod 4)` and **every** `r : ℕ`, `J(q^2 * r) = J(r)`. -/
theorem jacobiTwoSqDivSum_mul_sq_three_mod_four_eq {q : ℕ} (r : ℕ)
    (hq : q.Prime) (hq3 : q % 4 = 3) :
    jacobiTwoSqDivSum (q ^ 2 * r) = jacobiTwoSqDivSum r := by
  by_cases hr : r = 0
  · subst hr
    simp
  · set a := r.factorization q
    set u := ordCompl[q] r
    have hpu : q ^ a * u = r := Nat.ordProj_mul_ordCompl_eq_self r q
    have hcop : Nat.Coprime q u := Nat.coprime_ordCompl hq hr
    have hcop_a : Nat.Coprime (q ^ a) u := hcop.pow_left a
    have hcop_a2 : Nat.Coprime (q ^ (a + 2)) u := hcop.pow_left (a + 2)
    have hmul_eq : q ^ 2 * r = q ^ (a + 2) * u := by
      rw [← hpu]
      ring
    rw [hmul_eq, jacobiTwoSqDivSum_mul_two_and_prime_eval.1 _ _ hcop_a2]
    conv_rhs => rw [← hpu, jacobiTwoSqDivSum_mul_two_and_prime_eval.1 _ _ hcop_a]
    congr 1
    unfold jacobiTwoSqDivSum
    rw [Nat.divisors_prime_pow hq (a + 2), Nat.divisors_prime_pow hq a,
      Finset.sum_map, Finset.sum_map]
    dsimp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hq_chi : chiFourReal q = -1 := by
      unfold chiFourReal
      have hq2 : q % 2 ≠ 0 := by omega
      simp [hq2, hq3]
    have hpair : chiFourReal (q ^ (a + 1)) + chiFourReal (q ^ (a + 2)) = 0 := by
      rw [show q ^ (a + 2) = q ^ (a + 1) * q by ring,
        chiFourReal_mul_and_period_four_sum.1, hq_chi]
      ring
    rw [hpair, add_zero]

private lemma mod_four_eq_one_of_forall_primeFactors :
    ∀ d : ℕ, d ≠ 0 → (∀ p ∈ d.primeFactors, p % 4 = 1) → d % 4 = 1 := by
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
      have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqdvd, hd0⟩
      have hq4 : q % 4 = 1 := hpf q hq_mem
      set t := d / q
      have ht_lt : t < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hqP.one_lt
      have hqt : q * t = d := Nat.mul_div_cancel' hqdvd
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hqt
        exact hd0 hqt.symm
      have ht_pf : ∀ p ∈ t.primeFactors, p % 4 = 1 := by
        intro p hp
        rcases Nat.mem_primeFactors.mp hp with ⟨hpP, hpt, _⟩
        exact hpf p (Nat.mem_primeFactors.mpr ⟨hpP, dvd_trans hpt (hqt ▸ dvd_mul_left t q), hd0⟩)
      have ht4 : t % 4 = 1 := ih t ht_lt ht0 ht_pf
      rw [← hqt, Nat.mul_mod, hq4, ht4]

/-- **T184.2 (Exact Möbius-Square Elimination of All `3 (mod 4)` Prime Factors)**:
For every odd `m ≥ 1` with `m ≤ M^2`, summing `μ(k) * J(m / k^2)` over `k ∈ threeModFourSqfreeSet M`
with `k^2 ∣ m` evaluates to `τ(m)` if all prime factors of `m` are `≡ 1 (mod 4)`, and `0` otherwise. -/
theorem sum_sq_dvd_moebius_three_mod_four_jacobiTwoSqDivSum_eq {m M : ℕ}
    (hodd : Odd m) (hm1 : 1 ≤ m) (hmM : m ≤ M ^ 2) :
    (∑ k ∈ (threeModFourSqfreeSet M).filter (fun k ↦ k ^ 2 ∣ m),
      (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)) =
    if (∀ p ∈ m.primeFactors, p % 4 = 1) then (m.divisors.card : ℝ) else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hM1 : 1 ≤ M := by
    by_contra hlt
    have hM0 : M = 0 := by omega
    rw [hM0] at hmM
    omega
  split_ifs with h1
  · have hfilt : (threeModFourSqfreeSet M).filter (fun k ↦ k ^ 2 ∣ m) = {1} := by
      ext k
      simp only [Finset.mem_filter, threeModFourSqfreeSet, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨hk1, _⟩, _, hk_pf⟩, hk2_dvd⟩
        by_contra hk_ne1
        set q := k.minFac
        have hqP : q.Prime := Nat.minFac_prime (by omega)
        have hqk : q ∣ k := Nat.minFac_dvd k
        have hq_k : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hqP, hqk, by omega⟩
        have hq3 : q % 4 = 3 := hk_pf q hq_k
        have hq_m : q ∈ m.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨hqP, ?_, hm0⟩
          exact dvd_trans hqk (dvd_trans (by rw [sq]; exact dvd_mul_left k k) hk2_dvd)
        have hq1 : q % 4 = 1 := h1 q hq_m
        omega
      · rintro rfl
        refine ⟨⟨⟨le_rfl, hM1⟩, squarefree_one, ?_⟩, one_dvd m⟩
        simp
    rw [hfilt, Finset.sum_singleton]
    have hmu1 : ArithmeticFunction.moebius 1 = 1 := by simp
    rw [hmu1]
    simp only [Int.cast_one, one_pow, Nat.div_one, one_mul]
    unfold jacobiTwoSqDivSum
    have hchi1 : ∀ d ∈ m.divisors, chiFourReal d = 1 := by
      intro d hd
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := fun h0 ↦ hm0 (zero_dvd_iff.mp (h0 ▸ hdm))
      have hd_pf : ∀ p ∈ d.primeFactors, p % 4 = 1 := by
        intro p hp
        rcases Nat.mem_primeFactors.mp hp with ⟨hpP, hpd, _⟩
        exact h1 p (Nat.mem_primeFactors.mpr ⟨hpP, dvd_trans hpd hdm, hm0⟩)
      have hd4 : d % 4 = 1 := mod_four_eq_one_of_forall_primeFactors d hd0 hd_pf
      unfold chiFourReal
      have hd2 : d % 2 ≠ 0 := by omega
      simp [hd2, hd4]
    rw [Finset.sum_congr rfl hchi1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · push Not at h1
    obtain ⟨q, hq_mem, hq_ne1⟩ := h1
    rcases Nat.mem_primeFactors.mp hq_mem with ⟨hqP, hqdvd, _⟩
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqdvd
      rcases hqdvd with ⟨t, ht⟩
      rw [Nat.odd_iff] at hodd
      omega
    have hq_odd : q % 2 = 1 := hqP.eq_two_or_odd.resolve_left hq_ne2
    have hq3 : q % 4 = 3 := by omega
    by_cases hq2_dvd : q ^ 2 ∣ m
    · set S := (threeModFourSqfreeSet M).filter (fun k ↦ k ^ 2 ∣ m)
      have hsplit :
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
          rcases Finset.mem_filter.mp hk with ⟨hkS, hq_ndvd⟩
          rcases Finset.mem_filter.mp hkS with ⟨hk3, hk2_dvd⟩
          rcases Finset.mem_filter.mp hk3 with ⟨hkI, hk_sqf, hk_pf⟩
          rcases Finset.mem_Icc.mp hkI with ⟨hk1, _⟩
          have hcop : Nat.Coprime q k := hqP.coprime_iff_not_dvd.mpr hq_ndvd
          have hcop2 : Nat.Coprime (q ^ 2) (k ^ 2) := hcop.pow 2 2
          have hqk2_dvd : (q * k) ^ 2 ∣ m := by
            rw [mul_pow]
            exact hcop2.mul_dvd_of_dvd_of_dvd hq2_dvd hk2_dvd
          have hqk_le_M : q * k ≤ M := by
            have hle_m : (q * k) ^ 2 ≤ m := Nat.le_of_dvd hm1 hqk2_dvd
            have hle_M2 : (q * k) ^ 2 ≤ M ^ 2 := le_trans hle_m hmM
            by_contra hgt
            have hlt : M < q * k := by omega
            have hpow : M ^ 2 < (q * k) ^ 2 := by nlinarith
            omega
          have hqk_sqf : Squarefree (q * k) :=
            (Nat.squarefree_mul hcop).mpr ⟨hqP.squarefree, hk_sqf⟩
          have hqk_pf : ∀ p ∈ (q * k).primeFactors, p % 4 = 3 := by
            intro p hp
            rcases Nat.mem_primeFactors.mp hp with ⟨hpP, hpdvd, _⟩
            rcases hpP.dvd_mul.mp hpdvd with hpq | hpk
            · rw [(Nat.prime_dvd_prime_iff_eq hpP hqP).mp hpq]
              exact hq3
            · exact hk_pf p (Nat.mem_primeFactors.mpr ⟨hpP, hpk, by omega⟩)
          have hqk_ge1 : 1 ≤ q * k := by
            have hq1 : 1 ≤ q := hqP.one_lt.le
            nlinarith
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqk_ge1, hqk_le_M⟩, hqk_sqf, hqk_pf⟩,
                hqk2_dvd⟩,
              dvd_mul_right q k⟩
        · intro k₁ _ k₂ _ heq
          exact Nat.mul_left_cancel hqP.pos heq
        · intro k₁ hk₁
          rcases Finset.mem_filter.mp hk₁ with ⟨hk₁S, hq_dvd_k₁⟩
          rcases Finset.mem_filter.mp hk₁S with ⟨hk₁3, hk₁2_dvd⟩
          rcases Finset.mem_filter.mp hk₁3 with ⟨hk₁I, hk₁_sqf, hk₁_pf⟩
          rcases Finset.mem_Icc.mp hk₁I with ⟨hk₁1, hk₁M⟩
          set k₀ := k₁ / q
          have hqk0 : q * k₀ = k₁ := Nat.mul_div_cancel' hq_dvd_k₁
          have hk₀1 : 1 ≤ k₀ := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, mul_zero] at hqk0
            exact absurd (hqk0 ▸ hk₁1) (by omega)
          have hk₀M : k₀ ≤ M := le_trans (Nat.div_le_self k₁ q) hk₁M
          have hk₀_sqf : Squarefree k₀ := Squarefree.of_mul_right (hqk0 ▸ hk₁_sqf)
          have hk₀_pf : ∀ p ∈ k₀.primeFactors, p % 4 = 3 := by
            intro p hp
            rcases Nat.mem_primeFactors.mp hp with ⟨hpP, hpdvd, _⟩
            exact hk₁_pf p (Nat.mem_primeFactors.mpr
              ⟨hpP, dvd_trans hpdvd (hqk0 ▸ dvd_mul_left k₀ q), by omega⟩)
          have hk₀2_dvd : k₀ ^ 2 ∣ m :=
            dvd_trans (pow_dvd_pow_of_dvd (hqk0 ▸ dvd_mul_left k₀ q) 2) hk₁2_dvd
          have hq_ndvd_k₀ : ¬ q ∣ k₀ := by
            intro hdvd
            have hqq : q * q ∣ k₁ := by
              rw [← hqk0]
              exact Nat.mul_dvd_mul_left q hdvd
            exact hqP.not_isUnit (hk₁_sqf q hqq)
          refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀1, hk₀M⟩, hk₀_sqf, hk₀_pf⟩, hk₀2_dvd⟩,
            hq_ndvd_k₀⟩, hqk0⟩
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hkS, hq_ndvd⟩
          rcases Finset.mem_filter.mp hkS with ⟨hk3, hk2_dvd⟩
          rcases Finset.mem_filter.mp hk3 with ⟨hkI, _, _⟩
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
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
            exact jacobiTwoSqDivSum_mul_sq_three_mod_four_eq t hqP hq3
          rw [hmu_eq, ← hJ_eq]
          push_cast
          ring
      rw [hsplit, hbij, neg_add_cancel]
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases Finset.mem_filter.mp hk with ⟨_, hk2_dvd⟩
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

private noncomputable def pureOneModFourTerm (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ Squarefree k ∧ (∀ q ∈ k.primeFactors, q % 4 = 3) then
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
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
    · exfalso; exact h ⟨le_rfl, squarefree_one, by simp⟩
  have hterm3 : pureOneModFourTerm 3 = -1 / 9 := by
    have h3 : (3 : ℕ).Prime := by norm_num
    have hpf : ∀ q ∈ (3 : ℕ).primeFactors, q % 4 = 3 := by
      intro q hq
      rw [h3.primeFactors, Finset.mem_singleton] at hq
      omega
    have hmu : ArithmeticFunction.moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime h3
    unfold pureOneModFourTerm
    split_ifs with h
    · rw [hmu]; norm_num
    · exfalso; exact h ⟨by norm_num, h3.squarefree, hpf⟩
  have hterm7 : pureOneModFourTerm 7 = -1 / 49 := by
    have h7 : (7 : ℕ).Prime := by norm_num
    have hpf : ∀ q ∈ (7 : ℕ).primeFactors, q % 4 = 3 := by
      intro q hq
      rw [h7.primeFactors, Finset.mem_singleton] at hq
      omega
    have hmu : ArithmeticFunction.moebius 7 = -1 := ArithmeticFunction.moebius_apply_prime h7
    unfold pureOneModFourTerm
    split_ifs with h
    · rw [hmu]; norm_num
    · exfalso; exact h ⟨by norm_num, h7.squarefree, hpf⟩
  have hterm_even : ∀ m : ℕ, 1 ≤ m → 2 ∣ m → pureOneModFourTerm m = 0 := by
    intro m hm h2
    have hnot : ¬ (∀ q ∈ m.primeFactors, q % 4 = 3) := by
      intro h
      have h2_mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
      have := h 2 h2_mem
      omega
    unfold pureOneModFourTerm
    split_ifs with h
    · exfalso; exact hnot h.2.2
    · rfl
  have hterm5 : pureOneModFourTerm 5 = 0 := by
    have h5 : (5 : ℕ).Prime := by norm_num
    have hnot : ¬ (∀ q ∈ (5 : ℕ).primeFactors, q % 4 = 3) := by
      intro h
      have h5_mem : 5 ∈ (5 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨h5, dvd_rfl, by omega⟩
      have := h 5 h5_mem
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
        have h0 : a = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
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

/-- **T184.3 (Unconditional `O(p_n^{95/192})` Short-Interval Pure-`ℳ₁` Divisor Asymptotic)**:
Proves `1 / 4 < pureOneModFourDivisorConst < π / 8` (`≈ 0.33619`) and evaluates the short-interval divisor sum
over integers supported purely on `1 (mod 4)` primes with unconditional polynomial error `O(p_n^{95/192}) = o(H)`. -/
theorem exists_pure_one_mod_four_divisor_short_interval_asymptotic :
    (1 / 4 < pureOneModFourDivisorConst ∧ pureOneModFourDivisorConst < Real.pi / 8) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ ∀ p ∈ m.primeFactors, p % 4 = 1),
        (m.divisors.card : ℝ)) -
        pureOneModFourDivisorConst * (andricaSpan n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (95 / 192 : ℝ) := by
  refine ⟨pureOneModFourConst_bounds, ?_⟩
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
      (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1), (m.divisors.card : ℝ)
    have hS_nonneg : 0 ≤ S_pure := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hS_le : S_pure ≤ (H : ℝ) * (U : ℝ) := by
      have hsub1 : (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1) ⊆ counterexampleInterval n :=
        Finset.filter_subset _ _
      have hcard_I : (counterexampleInterval n).card = H := by
        change (Finset.Ioc p U).card = H
        rw [Nat.card_Ioc, hU_eq]
        omega
      have hterm_le : ∀ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1),
          (m.divisors.card : ℝ) ≤ (U : ℝ) := by
        intro m hm
        have hmI := (Finset.mem_filter.mp hm).1
        rw [counterexampleInterval, Finset.mem_Ioc] at hmI
        have hcd : m.divisors.card ≤ m := Nat.card_divisors_le_self m
        exact_mod_cast (hcd.trans hmI.2)
      calc S_pure ≤ ∑ _m ∈ (counterexampleInterval n).filter
            (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1), (U : ℝ) :=
          Finset.sum_le_sum hterm_le
        _ = (((counterexampleInterval n).filter
            (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1)).card : ℝ) * (U : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((counterexampleInterval n).card : ℝ) * (U : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub1) (Nat.cast_nonneg _)
        _ = (H : ℝ) * (U : ℝ) := by rw [hcard_I]
    have hconst_pos : 0 < pureOneModFourDivisorConst := by
      linarith only [pureOneModFourConst_bounds.1]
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
    have hp7 : 7 ≤ p := by omega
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
      have h1 : K₀ ^ 2 < U := by
        have hH1 : 1 ≤ H := by dsimp [H]; unfold andricaSpan; omega
        have hpU : p < U := by omega
        nlinarith only [h10_K₀2_le_p, hpU]
      by_contra hge
      have hle : M ≤ K₀ := by omega
      have hpow : M ^ 2 ≤ K₀ ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    -- Rewrite S_pure using T184.2 and swap sums
    set I_odd := (counterexampleInterval n).filter Odd
    set S_pure := ∑ m ∈ (counterexampleInterval n).filter
      (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1), (m.divisors.card : ℝ)
    have hS_pure_eq1 :
        S_pure = ∑ m ∈ I_odd,
          (if (∀ q ∈ m.primeFactors, q % 4 = 1) then (m.divisors.card : ℝ) else 0) := by
      have hfilt : (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1) =
          I_odd.filter (fun m ↦ ∀ q ∈ m.primeFactors, q % 4 = 1) := by
        ext m
        simp only [I_odd, Finset.mem_filter, and_assoc]
      rw [show S_pure = ∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1), (m.divisors.card : ℝ) from rfl,
        hfilt, Finset.sum_filter]
    have hS_pure_eq2 :
        S_pure = ∑ k ∈ threeModFourSqfreeSet M,
          (ArithmeticFunction.moebius k : ℝ) *
            ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2) := by
      rw [hS_pure_eq1]
      have hinner : ∀ m ∈ I_odd,
          (if (∀ q ∈ m.primeFactors, q % 4 = 1) then (m.divisors.card : ℝ) else 0) =
            ∑ k ∈ threeModFourSqfreeSet M,
              (if k ^ 2 ∣ m then
                (ArithmeticFunction.moebius k : ℝ) * jacobiTwoSqDivSum (m / k ^ 2)
              else 0) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hodd_m⟩
        rw [counterexampleInterval, Finset.mem_Ioc] at hmI
        have hm1 : 1 ≤ m := by omega
        have hmM : m ≤ M ^ 2 := by omega
        rw [← sum_sq_dvd_moebius_three_mod_four_jacobiTwoSqDivSum_eq hodd_m hm1 hmM,
          Finset.sum_filter]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
    -- Split at K₀
    set T_small := (threeModFourSqfreeSet M).filter (fun k ↦ k ≤ K₀)
    set T_large := (threeModFourSqfreeSet M).filter (fun k ↦ ¬ k ≤ K₀)
    set S_small := ∑ k ∈ T_small,
      (ArithmeticFunction.moebius k : ℝ) *
        ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)
    set S_large := ∑ k ∈ T_large,
      (ArithmeticFunction.moebius k : ℝ) *
        ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)
    have hsplit_k : S_pure = S_small + S_large := by
      rw [hS_pure_eq2]
      exact (Finset.sum_filter_add_sum_filter_not (threeModFourSqfreeSet M) (fun k ↦ k ≤ K₀) _).symm
    -- Main term M_small
    set M_small : ℝ := (Real.pi / 8) * (H : ℝ) * ∑ k ∈ Finset.Icc 1 K₀, pureOneModFourTerm k
    have hM_small_eq :
        M_small = ∑ k ∈ T_small,
          (ArithmeticFunction.moebius k : ℝ) * ((Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2) := by
      have hT_eq : T_small = (Finset.Icc 1 K₀).filter
          (fun k ↦ Squarefree k ∧ ∀ q ∈ k.primeFactors, q % 4 = 3) := by
        ext k
        simp only [T_small, threeModFourSqfreeSet, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hk1, _⟩, hsqf, hpf⟩, hkK₀⟩
          exact ⟨⟨hk1, hkK₀⟩, hsqf, hpf⟩
        · rintro ⟨⟨hk1, hkK₀⟩, hsqf, hpf⟩
          exact ⟨⟨⟨hk1, hkK₀.trans hK₀_lt_M.le⟩, hsqf, hpf⟩, hkK₀⟩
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
    -- Bound |S_small - M_small|
    have hS_small_err :
        |S_small - M_small| ≤ (48 * C₀ + 1) * (p : ℝ) ^ (95 / 192 : ℝ) := by
      have hterm_err : ∀ k ∈ T_small,
          |(∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m), jacobiTwoSqDivSum (m / k ^ 2)) -
              (Real.pi / 8) * (H : ℝ) / (k : ℝ) ^ 2| ≤
            2 * C₀ * (p : ℝ) ^ (23 / 48 : ℝ) * (k : ℝ) ^ (-23 / 24 : ℝ) + 1 := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hk3, hk_le_K₀⟩
        rcases Finset.mem_filter.mp hk3 with ⟨hkI, hk_sqf, hk_pf⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, _⟩
        have hk_odd : Odd k := by
          rw [Nat.odd_iff]
          by_contra heven
          have h2_dvd : 2 ∣ k := ⟨k / 2, by omega⟩
          have h2_mem : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, by omega⟩
          have := hk_pf 2 h2_mem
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
            rcases Finset.mem_filter.mp hm with ⟨hm_odd, hk2_dvd⟩
            rcases Finset.mem_filter.mp hm_odd with ⟨hmI, hodd_m⟩
            rw [counterexampleInterval, Finset.mem_Ioc] at hmI
            have hm_eq : k ^ 2 * (m / k ^ 2) = m := Nat.mul_div_cancel' hk2_dvd
            have hodd_r : Odd (m / k ^ 2) := by
              have hmul_odd : Odd (k ^ 2 * (m / k ^ 2)) := by rw [hm_eq]; exact hodd_m
              exact (Nat.odd_mul.mp hmul_odd).2
            have hL_lt : L < m / k ^ 2 := by
              refine (Nat.div_lt_iff_lt_mul hk2_pos).mpr ?_
              rw [mul_comm, hm_eq]
              exact hmI.1
            have hr_le : m / k ^ 2 ≤ U' := by
              refine (Nat.le_div_iff_mul_le hk2_pos).mpr ?_
              rw [mul_comm, hm_eq]
              exact hmI.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hL_lt, hr_le⟩, hodd_r⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            have hdvd1 := (Finset.mem_filter.mp hm₁).2
            have hdvd2 := (Finset.mem_filter.mp hm₂).2
            rw [← Nat.mul_div_cancel' hdvd1, ← Nat.mul_div_cancel' hdvd2, heq]
          · intro r hr
            rcases Finset.mem_filter.mp hr with ⟨hrI, hodd_r⟩
            rcases Finset.mem_Ioc.mp hrI with ⟨hL_lt, hr_le⟩
            refine ⟨k ^ 2 * r, ?_, Nat.mul_div_right r hk2_pos⟩
            have hpm : p < k ^ 2 * r := by
              rw [mul_comm]
              exact (Nat.div_lt_iff_lt_mul hk2_pos).mp hL_lt
            have hmU : k ^ 2 * r ≤ U := by
              rw [mul_comm]
              exact (Nat.le_div_iff_mul_le hk2_pos).mp hr_le
            have hodd_m : Odd (k ^ 2 * r) := hk2_odd.mul hodd_r
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, hodd_m⟩, dvd_mul_right (k ^ 2) r⟩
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
            rw [Nat.div_div_eq_div_mul, mul_comm (k ^ 2) 2]
          have hU2_eq : U' / 2 = (p + H) / (2 * k ^ 2) := by
            dsimp [U']
            rw [← hU_eq, Nat.div_div_eq_div_mul, mul_comm (k ^ 2) 2]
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
          rw [hk_sq, div_eq_mul_inv, show (-23 / 24 : ℝ) = -(23 / 24) by norm_num,
            ← Real.rpow_neg hk_pos.le]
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
        rcases Finset.mem_filter.mp hk with ⟨hk3, hk_le⟩
        rcases Finset.mem_filter.mp hk3 with ⟨hkI, _⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1, hk_le⟩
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
    -- Bound |M_small - pureOneModFourDivisorConst * H|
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
          rw [show (-3 / 8 : ℝ) = -(3 / 8) by norm_num, Real.rpow_neg hp_pos.le,
            mul_comm, ← div_eq_mul_inv]
        have h2 : (1 : ℝ) ≤ (2 * (K₀ : ℝ)) / (p : ℝ) ^ (3 / 8 : ℝ) :=
          (one_le_div (by positivity)).mpr hrpow_le_2K₀
        have h3 : (2 * (K₀ : ℝ)) / (p : ℝ) ^ (3 / 8 : ℝ) = 2 * ((K₀ : ℝ) / (p : ℝ) ^ (3 / 8 : ℝ)) := by ring
        linarith only [h1, h2, h3]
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
        _ ≤ 6 * (p : ℝ) ^ (95 / 192 : ℝ) := by linarith only [h18_le]
    -- Bound |S_large|
    have hS_large_err : |S_large| ≤ 8 * (p : ℝ) ^ (95 / 192 : ℝ) := by
      set R₀ := U / (K₀ + 1) ^ 2
      set P_large := T_large.sigma (fun k ↦ I_odd.filter (fun m ↦ k ^ 2 ∣ m))
      have hS_large_bd1 :
          |S_large| ≤ ∑ x ∈ P_large, 2 * Real.sqrt ((x.2 / x.1 ^ 2 : ℕ) : ℝ) := by
        have hsigma :
            ∑ k ∈ T_large, ∑ m ∈ I_odd.filter (fun m ↦ k ^ 2 ∣ m),
                2 * Real.sqrt ((m / k ^ 2 : ℕ) : ℝ) =
              ∑ x ∈ P_large, 2 * Real.sqrt ((x.2 / x.1 ^ 2 : ℕ) : ℝ) :=
          Finset.sum_sigma' T_large (fun k ↦ I_odd.filter (fun m ↦ k ^ 2 ∣ m))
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
          rcases Finset.mem_filter.mp hm with ⟨hm_odd, hk2_dvd⟩
          have hmI := (Finset.mem_filter.mp hm_odd).1
          rw [counterexampleInterval, Finset.mem_Ioc] at hmI
          have hr1 : 1 ≤ m / k ^ 2 := by
            rcases Finset.mem_filter.mp hk with ⟨hk3, _⟩
            rcases Finset.mem_filter.mp hk3 with ⟨hkI, _⟩
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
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
        rcases Finset.mem_filter.mp hx₁_m with ⟨hx₁_odd, hx₁_dvd⟩
        rcases Finset.mem_filter.mp hx₂_m with ⟨hx₂_odd, hx₂_dvd⟩
        have hm₁I := (Finset.mem_filter.mp hx₁_odd).1
        have hm₂I := (Finset.mem_filter.mp hx₂_odd).1
        have hk₁I := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁_T).1).1
        have hk₂I := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂_T).1).1
        have hk₁1 : 1 ≤ x₁.1 := (Finset.mem_Icc.mp hk₁I).1
        have hk₂1 : 1 ≤ x₂.1 := (Finset.mem_Icc.mp hk₂I).1
        set r := x₁.2 / x₁.1 ^ 2
        have hm₁_eq : r * x₁.1 ^ 2 = x₁.2 := by
          rw [mul_comm]
          exact Nat.mul_div_cancel' hx₁_dvd
        have hm₂_eq : r * x₂.1 ^ 2 = x₂.2 := by
          rw [heq, mul_comm]
          exact Nat.mul_div_cancel' hx₂_dvd
        have hm₁_mem : r * x₁.1 ^ 2 ∈ counterexampleInterval n := hm₁_eq ▸ hm₁I
        have hm₂_mem : r * x₂.1 ^ 2 ∈ counterexampleInterval n := hm₂_eq ▸ hm₂I
        have hr1 : 1 ≤ r := by
          rw [counterexampleInterval, Finset.mem_Ioc] at hm₁I
          have := Nat.le_of_dvd (by omega) hx₁_dvd
          exact (Nat.le_div_iff_mul_le (pow_pos hk₁1 2)).mpr (by linarith)
        have hk_eq : x₁.1 = x₂.1 := by
          by_cases hr_one : r = 1
          · rw [hr_one, one_mul] at hm₁_mem hm₂_mem
            have hsq1 := (sqrt_succ_sq_mem_and_unique_sq n).2 (x₁.1 ^ 2) hm₁_mem ⟨x₁.1, by ring⟩
            have hsq2 := (sqrt_succ_sq_mem_and_unique_sq n).2 (x₂.1 ^ 2) hm₂_mem ⟨x₂.1, by ring⟩
            have hsq_eq : x₁.1 ^ 2 = x₂.1 ^ 2 := hsq1.trans hsq2.symm
            nlinarith only [hsq_eq]
          · have hr2 : 2 ≤ r := by omega
            have hm₁_leU : r * x₁.1 ^ 2 ≤ U := (Finset.mem_Ioc.mp hm₁_mem).2
            have hm₂_leU : r * x₂.1 ^ 2 ≤ U := (Finset.mem_Ioc.mp hm₂_mem).2
            have hk₁_lt : x₁.1 ^ 2 < p := by nlinarith only [hr2, hm₁_leU, hU_lt_2p]
            have hk₂_lt : x₂.1 ^ 2 < p := by nlinarith only [hr2, hm₂_leU, hU_lt_2p]
            have hk₁_le_s : x₁.1 ≤ Nat.sqrt p + 1 := by
              have hlt : x₁.1 < Nat.sqrt p + 1 := by
                have hp_lt := Nat.lt_succ_sqrt' p
                nlinarith only [hk₁_lt, hp_lt]
              omega
            have hk₂_le_s : x₂.1 ≤ Nat.sqrt p + 1 := by
              have hlt : x₂.1 < Nat.sqrt p + 1 := by
                have hp_lt := Nat.lt_succ_sqrt' p
                nlinarith only [hk₂_lt, hp_lt]
              omega
            have hcard := card_mul_sq_mem_counterexampleInterval_le_one (n := n) (k := r) hp7 hr2
            exact Finset.card_le_one.mp hcard x₁.1
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₁1, hk₁_le_s⟩, hm₁_mem⟩)
              x₂.1
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₂1, hk₂_le_s⟩, hm₂_mem⟩)
        have hm_eq : x₁.2 = x₂.2 := by rw [← hm₁_eq, ← hm₂_eq, hk_eq]
        cases x₁; cases x₂
        dsimp at hk_eq hm_eq
        subst hk_eq; subst hm_eq
        rfl
      have himg_sub : P_large.image (fun x : Σ _ : ℕ, ℕ ↦ (x.2 / x.1 ^ 2 : ℕ)) ⊆ Finset.Icc 1 R₀ := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
        rcases Finset.mem_sigma.mp hx with ⟨hx_T, hx_m⟩
        rcases Finset.mem_filter.mp hx_T with ⟨hx_3, hx_gt⟩
        rcases Finset.mem_filter.mp hx_m with ⟨hx_odd, hx_dvd⟩
        have hmI := (Finset.mem_filter.mp hx_odd).1
        rw [counterexampleInterval, Finset.mem_Ioc] at hmI
        have hk1 : 1 ≤ x.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx_3).1).1
        have hk_ge : K₀ + 1 ≤ x.1 := by omega
        have hk2_ge : (K₀ + 1) ^ 2 ≤ x.1 ^ 2 := Nat.pow_le_pow_left hk_ge 2
        have hr1 : 1 ≤ x.2 / x.1 ^ 2 := by
          have := Nat.le_of_dvd (by omega) hx_dvd
          exact (Nat.le_div_iff_mul_le (pow_pos hk1 2)).mpr (by linarith)
        have hr_le : x.2 / x.1 ^ 2 ≤ R₀ :=
          le_trans (Nat.div_le_div_right hmI.2) (Nat.div_le_div_left hk2_ge (by positivity))
        exact Finset.mem_Icc.mpr ⟨hr1, hr_le⟩
      have hsum_img :
          ∑ x ∈ P_large, 2 * Real.sqrt ((x.2 / x.1 ^ 2 : ℕ) : ℝ) =
            ∑ r ∈ P_large.image (fun x : Σ _ : ℕ, ℕ ↦ (x.2 / x.1 ^ 2 : ℕ)), 2 * Real.sqrt ((r : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun r : ℕ ↦ 2 * Real.sqrt (r : ℝ))
          (fun x₁ hx₁ x₂ hx₂ heq ↦ hinj x₁ hx₁ x₂ hx₂ heq)).symm
      have hsum_Icc :
          ∑ r ∈ P_large.image (fun x : Σ _ : ℕ, ℕ ↦ (x.2 / x.1 ^ 2 : ℕ)), 2 * Real.sqrt ((r : ℕ) : ℝ) ≤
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
              rw [show (p : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-3 / 4 : ℝ) by
                  rw [Real.rpow_one],
                ← Real.rpow_add hp_pos]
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
          have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
          rw [Real.sqrt_sq (by norm_num)] at this
          exact this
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
    -- Combine all three error terms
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

/-- **T184.4 (Pure-`ℳ₁` Buchstab Semiprime Endgame Gateway `3Z''` — Zero `3 (mod 4)` Contamination)**:
Upgrades `Gateway 3Z'` (`T173.4`) by eliminating `S_{ram 3 mod 4}` completely: bounding pure-`ℳ₁` smooth
divisor counts plus `4 ×` pure-`(1, 1 mod 4)` balanced semiprimes below `(pureOneModFourDivisorConst - ε) * H`
unconditionally forces a `1 (mod 4)` prime in `I_n` (`AndricaAt n`). -/
theorem exists_pure_one_mod_four_buchstab_gateway
    {ε : ℝ} (hε : 0 < ε) (d : ℕ → ℕ)
    (hd_three : ∀ n : ℕ, 3 ≤ d n)
    (hd_le : ∀ n : ℕ, d n ≤ nthPrime n + 1)
    (hcube : ∀ n : ℕ, counterexampleUpper n < (d n) ^ 3) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ (∀ p ∈ m.primeFactors, p % 4 = 1) ∧ m.minFac < d n),
        (m.divisors.card : ℝ)) +
      4 * (((Finset.Icc (d n) (counterexampleUpper n)).biUnion (fun q₁ ↦
        if q₁.Prime ∧ q₁ % 4 = 1 then
          ((Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).image (fun q₂ ↦ (q₁, q₂))
        else ∅)).card : ℝ) ≤
        (pureOneModFourDivisorConst - ε) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  have _ := hd_le
  obtain ⟨C, hC_pos, hasymp⟩ := exists_pure_one_mod_four_divisor_short_interval_asymptotic.2
  set B : ℝ := max 1 ((C + 3) / ε)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_ge_ratio : (C + 3) / ε ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith only [hB_ge1]
  refine ⟨Nat.ceil (B ^ (192 : ℕ)), fun n hn ↦ ?_⟩
  intro hbound
  set p := nthPrime n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hp1_R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hN0_le_p : Nat.ceil (B ^ (192 : ℕ)) ≤ p :=
    le_trans hn (by linarith [Nat.add_two_le_nth_prime n])
  have hB192_le_p : B ^ (192 : ℕ) ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil (B ^ (192 : ℕ))) (by exact_mod_cast hN0_le_p)
  have hB_le_rpow : B ≤ (p : ℝ) ^ (1 / 192 : ℝ) := by
    have h1 : (B ^ (192 : ℕ)) ^ (1 / 192 : ℝ) ≤ (p : ℝ) ^ (1 / 192 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hB192_le_p (by norm_num)
    have h2 : (B ^ (192 : ℕ)) ^ (1 / 192 : ℝ) = B := by
      rw [← Real.rpow_natCast B 192, ← Real.rpow_mul hB_pos.le]
      norm_num
    linarith only [h1, h2]
  have hC3_le : C + 3 ≤ ε * (p : ℝ) ^ (1 / 192 : ℝ) := by
    have h1 : (C + 3) / ε ≤ (p : ℝ) ^ (1 / 192 : ℝ) := le_trans hB_ge_ratio hB_le_rpow
    exact (div_le_iff₀' hε).mp h1
  have hrpow95_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (95 / 192 : ℝ) :=
    Real.one_le_rpow hp1_R (by norm_num)
  have hrpow95_pos : 0 < (p : ℝ) ^ (95 / 192 : ℝ) := by linarith only [hrpow95_ge1]
  have herr_le : C * (p : ℝ) ^ (95 / 192 : ℝ) + 3 ≤ ε * Real.sqrt (p : ℝ) := by
    have h1 : C * (p : ℝ) ^ (95 / 192 : ℝ) + 3 ≤ (C + 3) * (p : ℝ) ^ (95 / 192 : ℝ) := by
      linarith only [hrpow95_ge1]
    have h2 : (C + 3) * (p : ℝ) ^ (95 / 192 : ℝ) ≤
        (ε * (p : ℝ) ^ (1 / 192 : ℝ)) * (p : ℝ) ^ (95 / 192 : ℝ) :=
      mul_le_mul_of_nonneg_right hC3_le hrpow95_pos.le
    have h3 : (ε * (p : ℝ) ^ (1 / 192 : ℝ)) * (p : ℝ) ^ (95 / 192 : ℝ) =
        ε * ((p : ℝ) ^ (1 / 192 : ℝ) * (p : ℝ) ^ (95 / 192 : ℝ)) := by ring
    have h4 : (p : ℝ) ^ (1 / 192 : ℝ) * (p : ℝ) ^ (95 / 192 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
      norm_num
    rw [h4] at h3
    linarith only [h1, h2, h3]
  have hspan_gt : 2 * Real.sqrt (p : ℝ) < (andricaSpan n : ℝ) := by
    have hdef : andricaSpan n = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hdef]
    push_cast
    linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))]
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have herr_lt : C * (p : ℝ) ^ (95 / 192 : ℝ) + 3 < ε * (andricaSpan n : ℝ) := by
    have h1 : ε * (2 * Real.sqrt (p : ℝ)) < ε * (andricaSpan n : ℝ) :=
      mul_lt_mul_of_pos_left hspan_gt hε
    have h2 : ε * Real.sqrt (p : ℝ) < ε * (2 * Real.sqrt (p : ℝ)) := by
      have : 0 < ε * Real.sqrt (p : ℝ) := mul_pos hε hsqrt_pos
      linarith only [this]
    linarith only [herr_le, h1, h2]
  have hasymp_lb :
      pureOneModFourDivisorConst * (andricaSpan n : ℝ) - C * (p : ℝ) ^ (95 / 192 : ℝ) ≤
        ∑ m ∈ (counterexampleInterval n).filter
            (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1),
          (m.divisors.card : ℝ) := by
    have h := (abs_le.mp (hasymp n)).1
    dsimp only [p]
    linarith only [h]
  set M1_set := (counterexampleInterval n).filter
    (fun m ↦ Odd m ∧ ∀ q ∈ m.primeFactors, q % 4 = 1)
  set M1_smooth := (counterexampleInterval n).filter
    (fun m ↦ Odd m ∧ (∀ q ∈ m.primeFactors, q % 4 = 1) ∧ m.minFac < d n)
  set M1_rough := M1_set.filter (fun m ↦ d n ≤ m.minFac)
  have hsplit1 :
      (∑ m ∈ M1_set, (m.divisors.card : ℝ)) =
        (∑ m ∈ M1_smooth, (m.divisors.card : ℝ)) +
          (∑ m ∈ M1_rough, (m.divisors.card : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not M1_set (fun m ↦ m.minFac < d n)
      (fun m ↦ (m.divisors.card : ℝ))).symm
    have hsm : M1_set.filter (fun m ↦ m.minFac < d n) = M1_smooth := by
      ext m
      simp only [M1_set, M1_smooth, Finset.mem_filter, and_assoc]
    have hrg : M1_set.filter (fun m ↦ ¬ m.minFac < d n) = M1_rough := by
      ext m
      simp only [M1_set, M1_rough, Finset.mem_filter, not_lt]
    rw [hsm, hrg] at h1
    exact h1
  set sqA := (Nat.sqrt p + 1) ^ 2
  set R1 := M1_rough.filter (fun m ↦ m ≠ sqA)
  have hsplit2 :
      (∑ m ∈ M1_rough, (m.divisors.card : ℝ)) =
        (∑ m ∈ R1, (m.divisors.card : ℝ)) +
          (∑ m ∈ M1_rough.filter (fun m ↦ ¬ m ≠ sqA), (m.divisors.card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not M1_rough (fun m ↦ m ≠ sqA)
      (fun m ↦ (m.divisors.card : ℝ))).symm
  have hsq_le3 : (∑ m ∈ M1_rough.filter (fun m ↦ ¬ m ≠ sqA), (m.divisors.card : ℝ)) ≤ 3 := by
    by_cases hsq_mem : sqA ∈ M1_rough
    · have hfilt_sing : M1_rough.filter (fun m ↦ ¬ m ≠ sqA) = {sqA} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton, not_not]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨hsq_mem, rfl⟩
      rw [hfilt_sing, Finset.sum_singleton]
      have hmem := Finset.mem_filter.mp hsq_mem
      have hmI := (Finset.mem_filter.mp hmem.1).1
      have hrough := hmem.2
      have hmU : sqA ≤ counterexampleUpper n := (Finset.mem_Ioc.mp hmI).2
      set A := Nat.sqrt p + 1
      have hs1 : 1 ≤ Nat.sqrt p := Nat.le_sqrt'.mpr (by omega)
      have hA2 : 2 ≤ A := by omega
      have hA_prime : A.Prime := by
        by_contra hnp
        have hAminP : A.minFac.Prime := Nat.minFac_prime (by omega)
        have hAmin_dvd : A.minFac ∣ sqA :=
          dvd_trans (Nat.minFac_dvd A) (by rw [show sqA = A * A from by ring]; exact dvd_mul_right A A)
        have hAmin_ge : d n ≤ A.minFac :=
          le_trans hrough (Nat.minFac_le_of_dvd hAminP.two_le hAmin_dvd)
        have hAmin_sq : A.minFac ^ 2 ≤ A := Nat.minFac_sq_le_self (by omega) hnp
        have hdn_sq_le_A : (d n) ^ 2 ≤ A := le_trans (Nat.pow_le_pow_left hAmin_ge 2) hAmin_sq
        have hdn4_le_sqA : (d n) ^ 4 ≤ sqA := by
          have : (d n) ^ 4 = ((d n) ^ 2) ^ 2 := by ring
          rw [this]
          exact Nat.pow_le_pow_left hdn_sq_le_A 2
        have hdn3_lt : (d n) ^ 3 < (d n) ^ 4 := by
          have hd3 := hd_three n
          have hd3_pos : 0 < (d n) ^ 3 := pow_pos (by omega) 3
          nlinarith only [hd3_pos, hd3]
        have := hcube n
        omega
      have hcard_div : sqA.divisors.card = 3 := by
        show (A ^ 2).divisors.card = 3
        rw [Nat.divisors_prime_pow hA_prime 2, Finset.card_map, Finset.card_range]
      exact_mod_cast hcard_div.le
    · have hfilt_empty : M1_rough.filter (fun m ↦ ¬ m ≠ sqA) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.notMem_empty, not_not, iff_false]
        rintro ⟨hm, rfl⟩
        exact hsq_mem hm
      rw [hfilt_empty, Finset.sum_empty]
      norm_num
  by_contra hnot
  set Ppairs := (Finset.Icc (d n) (counterexampleUpper n)).biUnion (fun q₁ ↦
    if q₁.Prime ∧ q₁ % 4 = 1 then
      ((Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
        (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).image (fun q₂ ↦ (q₁, q₂))
    else ∅)
  have hR1_eval : ∀ m ∈ R1,
      (m.divisors.card : ℝ) = 4 ∧ (m.minFac, m / m.minFac) ∈ Ppairs := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_rg, hnsq⟩
    rcases Finset.mem_filter.mp hm_rg with ⟨hm_M1, hrough⟩
    rcases Finset.mem_filter.mp hm_M1 with ⟨hmI, _, hm_pf⟩
    have hm_np : ¬ m.Prime := not_prime_of_mem_counterexampleInterval hnot hmI
    have hlen : m.primeFactorsList.length ≤ 2 :=
      primeFactorsList_length_le_two_of_cube_gt hmI (hcube n) hrough
    have hmI' := Finset.mem_Ioc.mp hmI
    have hm0 : m ≠ 0 := by omega
    have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
    match hL : m.primeFactorsList with
    | [] =>
      rw [hL, List.prod_nil] at hprod
      omega
    | [q] =>
      have hq_mem : q ∈ m.primeFactorsList := by simp [hL]
      have hqP : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
      rw [hL, List.prod_singleton] at hprod
      exact False.elim (hm_np (hprod ▸ hqP))
    | [a, b] =>
      have ha_mem : a ∈ m.primeFactorsList := by simp [hL]
      have hb_mem : b ∈ m.primeFactorsList := by simp [hL]
      have haP : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
      have hbP : b.Prime := Nat.prime_of_mem_primeFactorsList hb_mem
      have hab_eq : a * b = m := by
        rw [hL] at hprod
        simpa using hprod
      have hab_ne : a ≠ b := by
        intro heq
        apply hnsq
        refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hmI ?_
        exact ⟨b, by rw [← hab_eq, heq]⟩
      have hcop : Nat.Coprime a b := (Nat.coprime_primes haP hbP).mpr hab_ne
      have hcard_m : m.divisors.card = 4 := by
        rw [← hab_eq, hcop.card_divisors_mul, haP.divisors, hbP.divisors,
          Finset.card_pair haP.ne_one.symm, Finset.card_pair hbP.ne_one.symm]
      set q₁ := m.minFac
      set q₂ := m / q₁
      have hq₁P : q₁.Prime := Nat.minFac_prime (by omega)
      have hq₁_dvd : q₁ ∣ m := Nat.minFac_dvd m
      have hq₁q₂ : q₁ * q₂ = m := Nat.mul_div_cancel' hq₁_dvd
      have hq₁_eq : q₁ = a ∨ q₁ = b := by
        rcases hq₁P.dvd_mul.mp (hab_eq.symm ▸ hq₁_dvd) with hqa | hqb
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq₁P haP).mp hqa)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq₁P hbP).mp hqb)
      have hq₂P : q₂.Prime := by
        rcases hq₁_eq with rfl | rfl
        · have : q₂ = b := by
            rw [← hab_eq] at hq₁q₂
            exact Nat.mul_left_cancel hq₁P.pos hq₁q₂
          rw [this]; exact hbP
        · have : q₂ = a := by
            rw [← hab_eq] at hq₁q₂
            have : q₁ * q₂ = q₁ * a := by linarith only [hq₁q₂]
            exact Nat.mul_left_cancel hq₁P.pos this
          rw [this]; exact haP
      have hq₁_lt_q₂ : q₁ < q₂ := by
        have hle : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂P.two_le (hq₁q₂ ▸ dvd_mul_left q₂ q₁)
        have hne : q₁ ≠ q₂ := by
          intro heq
          apply hnsq
          refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hmI ?_
          exact ⟨q₂, by rw [← hq₁q₂, heq]⟩
        omega
      have hq₁_pf : q₁ ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₁P, hq₁_dvd, hm0⟩
      have hq₂_pf : q₂ ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq₂P, hq₁q₂ ▸ dvd_mul_left q₂ q₁, hm0⟩
      have hq₁4 : q₁ % 4 = 1 := hm_pf q₁ hq₁_pf
      have hq₂4 : q₂ % 4 = 1 := hm_pf q₂ hq₂_pf
      have hq₁_le_U : q₁ ≤ counterexampleUpper n :=
        le_trans (Nat.le_of_dvd (by omega) hq₁_dvd) hmI'.2
      have hp_div_lt : nthPrime n / q₁ < q₂ := by
        refine (Nat.div_lt_iff_lt_mul hq₁P.pos).mpr ?_
        rw [mul_comm, hq₁q₂]
        exact hmI'.1
      have hq₂_le_div : q₂ ≤ counterexampleUpper n / q₁ := by
        refine (Nat.le_div_iff_mul_le hq₁P.pos).mpr ?_
        rw [mul_comm, hq₁q₂]
        exact hmI'.2
      have hmem_P : (q₁, q₂) ∈ Ppairs := by
        refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_Icc.mpr ⟨hrough, hq₁_le_U⟩, ?_⟩
        simp only [hq₁P, hq₁4, and_self, ↓reduceIte]
        exact Finset.mem_image.mpr
          ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hq₁_lt_q₂ hp_div_lt, hq₂_le_div⟩,
            hq₂P, hq₂4⟩, rfl⟩
      exact ⟨by exact_mod_cast hcard_m, hmem_P⟩
    | _ :: _ :: _ :: _ =>
      simp [hL] at hlen
  have hR1_card_le : R1.card ≤ Ppairs.card := by
    refine Finset.card_le_card_of_injOn (fun m ↦ (m.minFac, m / m.minFac))
      (fun m hm ↦ (hR1_eval m hm).2) ?_
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : m₁.minFac = m₂.minFac := congrArg Prod.fst heq
    have h2 : m₁ / m₁.minFac = m₂ / m₂.minFac := congrArg Prod.snd heq
    have hp1_eq : m₁.minFac * (m₁ / m₁.minFac) = m₁ := Nat.mul_div_cancel' (Nat.minFac_dvd m₁)
    have hp2_eq : m₂.minFac * (m₂ / m₂.minFac) = m₂ := Nat.mul_div_cancel' (Nat.minFac_dvd m₂)
    rw [← hp1_eq, ← hp2_eq]
    exact congrArg₂ (· * ·) h1 h2
  have hR1_sum_le : (∑ m ∈ R1, (m.divisors.card : ℝ)) ≤ 4 * (Ppairs.card : ℝ) := by
    calc (∑ m ∈ R1, (m.divisors.card : ℝ))
        = ∑ _m ∈ R1, (4 : ℝ) := Finset.sum_congr rfl fun m hm ↦ (hR1_eval m hm).1
      _ = 4 * (R1.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 4 * (Ppairs.card : ℝ) := by
          gcongr
  linarith only [hasymp_lb, hsplit1, hsplit2, hsq_le3, hR1_sum_le, hbound, herr_lt]

end Andrica
