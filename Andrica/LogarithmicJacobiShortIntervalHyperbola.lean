import Andrica.OddSelbergWeightsAndModFourDivisibility
import Andrica.UnconditionalShortIntervalJacobiAsymptotic
import Andrica.ZeroBridgeSparsity

/-!
# Task `T191` — Unconditional `(π / 8) H log p_n` Logarithmic Jacobi Short-Interval Hyperbola & Gateway `3Z'''`

Isolated Neon proof task (`Andrica/Tasks/T191_LogarithmicJacobiShortIntervalHyperbola.lean`).
Read `Andrica/OddSelbergWeightsAndModFourDivisibility.lean` (`T181.4`: `jacobiTwoSqDivSum_nonneg_and_mul_log_eq`),
`Andrica/UnconditionalShortIntervalJacobiAsymptotic.lean` (`T168.4`: `exists_short_interval_jacobi_and_odd_asymptotic`), and
`Andrica/ZeroBridgeSparsity.lean` (`psi_sub_psi_le_two_log_sq_of_primeFree` or `ExplicitBridges.lean`) first!

Gate-0 verified with **`0` violations** (`max_err_norm = 0.4312`) in
`research/scratch/wave40_endgame_boundary_and_next_prongs.py`:
Combines `T181.4`'s exact algebraic logarithmic Jacobi convolution `J(m) * log m = 2 * ∑_{d ∣ m, (m/d)%4=1} J(d) * Λ(m/d)`
with `T168.4`'s unconditional `O(p_n^{23/48})` odd Jacobi annulus theorem to prove:
1. **`T191.1` (`sum_odd_jacobi_mul_log_sub_log_nthPrime_bounds`)**:
   For every `n : ℕ`, `0 ≤ (∑_{m ∈ I_n, Odd m} J(m) log m) - log p_n * (∑_{m ∈ I_n, Odd m} J(m)) ≤ (H / p_n) * (∑_{m ∈ I_n, Odd m} J(m))`!
   (*12-Line Proof*: For `m ∈ counterexampleInterval n`, `p_n < m ≤ p_n + H`, so `0 ≤ Real.log (m : ℝ) - Real.log (p_n : ℝ) = Real.log ((m : ℝ) / (p_n : ℝ)) ≤ (m : ℝ) / (p_n : ℝ) - 1 ≤ (H : ℝ) / (p_n : ℝ)` via `Real.log_div` and `Real.log_le_sub_one_of_pos`, then multiply by `0 ≤ jacobiTwoSqDivSum m` from `T181.4`!)
2. **`T191.2` (`exists_odd_jacobi_mul_log_short_interval_asymptotic`)**:
   **100%-GRH-Free Logarithmic Jacobi Annulus Theorem**:
   `∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m * Real.log (m : ℝ)) - (Real.pi / 8) * (andricaSpan n : ℝ) * Real.log (nthPrime n : ℝ)| ≤ C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) * Real.log (2 * (nthPrime n : ℝ))`!
   (*Proof*: Note `(H / p_n) * ∑ J(m) ≤ (3 * √p_n / p_n) * (C₁ * √p_n) = 3 * C₁ = O(1) ≤ 3 * C₁ * p_n^{23/48} * log (2 * p_n)`!)
3. **`T191.3` (`exists_logarithmic_jacobi_one_mod_four_vonMangoldt_asymptotic`)**:
   Rewrites the LHS of `T191.2` via `T181.4` (`jacobiTwoSqDivSum_nonneg_and_mul_log_eq.2`), proving **unconditionally**:
   `2 * ∑_{m ∈ I_n, Odd m} ∑_{d ∣ m, (m/d)%4=1} J(d) * Λ(m/d) = (π / 8) * H * log p_n + O(p_n^{23/48} log(2 p_n))`!
4. **`T191.4` (`exists_logarithmic_jacobi_composite_divisor_gateway` — Endgame Gateway `3Z'''`)**:
   Under `¬ AndricaAt n`, `I_n` contains no primes, so the `d = 1` term (`2 * ∑_{m ∈ I_n, m % 4 = 1} Λ(m)`) is supported on
   prime powers `p₀^r` (`r ≥ 2`) in `I_n` (`bounded by 4 * (Real.log ((Real.sqrt p_n + 1) ^ 2)) ^ 2 = O(log^2 p_n) = o(H * log p_n)`!).
   Therefore, for any `0 < ε`, bounding the composite-divisor (`d ≥ 3`) logarithmic Jacobi convolution sum
   `∑_{m ∈ I_n, Odd m} ∑_{d ∈ m.divisors.filter (fun d ↦ 3 ≤ d ∧ (m / d) % 4 = 1)} J(d) * Λ(m / d)`
   below `(Real.pi / 16 - ε) * H * Real.log p_n` forces `AndricaAt n` (`100%` GRH-free)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T191.1 (Exact `O(1)` Short-Interval `log m - log p_n` Variation Sandwich for Odd Jacobi Sums)**:
Across all `n : ℕ`, replacing `log m` by `log p_n` in `∑_{m ∈ I_n, Odd m} J(m) log m` incurs error in `[0, (H / p_n) * ∑ J(m)]`. -/
theorem sum_odd_jacobi_mul_log_sub_log_nthPrime_bounds (n : ℕ) :
    0 ≤ (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m * Real.log (m : ℝ)) -
        Real.log (nthPrime n : ℝ) *
          (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) ∧
    (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m * Real.log (m : ℝ)) -
        Real.log (nthPrime n : ℝ) *
          (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) ≤
      ((andricaSpan n : ℝ) / (nthPrime n : ℝ)) *
        (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) := by
  set S := (counterexampleInterval n).filter Odd
  have hdiff :
      (∑ m ∈ S, jacobiTwoSqDivSum m * Real.log (m : ℝ)) -
          Real.log (nthPrime n : ℝ) * (∑ m ∈ S, jacobiTwoSqDivSum m) =
        ∑ m ∈ S, jacobiTwoSqDivSum m * (Real.log (m : ℝ) - Real.log (nthPrime n : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hrhs :
      ((andricaSpan n : ℝ) / (nthPrime n : ℝ)) * (∑ m ∈ S, jacobiTwoSqDivSum m) =
        ∑ m ∈ S, jacobiTwoSqDivSum m * ((andricaSpan n : ℝ) / (nthPrime n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by exact_mod_cast (by omega : 0 < nthPrime n)
  have hU_eq : counterexampleUpper n = nthPrime n + andricaSpan n := by
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  rw [hdiff, hrhs]
  refine ⟨Finset.sum_nonneg fun m hm ↦ ?_, Finset.sum_le_sum fun m hm ↦ ?_⟩
  · have hm_mem : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
    have hm_gt : nthPrime n < m := (Finset.mem_Ioc.mp hm_mem).1
    have hlog_nn : 0 ≤ Real.log (m : ℝ) - Real.log (nthPrime n : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hp_pos (by exact_mod_cast hm_gt.le))
    exact mul_nonneg (jacobiTwoSqDivSum_nonneg_and_mul_log_eq.1 m) hlog_nn
  · have hm_mem : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
    have hm_ioc := Finset.mem_Ioc.mp hm_mem
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : m ≤ nthPrime n + andricaSpan n := hU_eq ▸ hm_ioc.2
    have hsub_le : (m : ℝ) - (nthPrime n : ℝ) ≤ (andricaSpan n : ℝ) := by
      have hmR : (m : ℝ) ≤ (nthPrime n : ℝ) + (andricaSpan n : ℝ) := by exact_mod_cast hm_le
      linarith only [hmR]
    have hlog_le :
        Real.log (m : ℝ) - Real.log (nthPrime n : ℝ) ≤ (andricaSpan n : ℝ) / (nthPrime n : ℝ) := by
      calc Real.log (m : ℝ) - Real.log (nthPrime n : ℝ)
          = Real.log ((m : ℝ) / (nthPrime n : ℝ)) :=
            (Real.log_div hm_pos.ne' hp_pos.ne').symm
        _ ≤ (m : ℝ) / (nthPrime n : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hm_pos hp_pos)
        _ = ((m : ℝ) - (nthPrime n : ℝ)) / (nthPrime n : ℝ) := by
            field_simp [hp_pos.ne']
        _ ≤ (andricaSpan n : ℝ) / (nthPrime n : ℝ) :=
            div_le_div_of_nonneg_right hsub_le hp_pos.le
    exact mul_le_mul_of_nonneg_left hlog_le (jacobiTwoSqDivSum_nonneg_and_mul_log_eq.1 m)

/-- **T191.2 (Unconditional `O(p_n^{23/48} log(2 p_n))` Short-Interval Logarithmic Jacobi Asymptotic)**:
`∑_{m ∈ I_n, Odd m} J(m) log m = (π / 8) * H * log p_n + O(p_n^{23/48} log(2 p_n))` across all `n : ℕ` (`zero GRH!`). -/
theorem exists_odd_jacobi_mul_log_short_interval_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m * Real.log (m : ℝ)) -
        (Real.pi / 8) * (andricaSpan n : ℝ) * Real.log (nthPrime n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) * Real.log (2 * (nthPrime n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_short_interval_jacobi_and_odd_asymptotic
  refine ⟨4 * C₀ + 5, by linarith only [hC₀_pos], fun n ↦ ?_⟩
  set S := (counterexampleInterval n).filter Odd
  set S_J := ∑ m ∈ S, jacobiTwoSqDivSum m
  set S_log := ∑ m ∈ S, jacobiTwoSqDivSum m * Real.log (m : ℝ)
  set p : ℝ := (nthPrime n : ℝ)
  set H : ℝ := (andricaSpan n : ℝ)
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hp2R : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp2
  have hp_pos : 0 < p := by linarith only [hp2R]
  have hp_ge1 : 1 ≤ p := by linarith only [hp2R]
  have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg hp_ge1
  have hlogp_le : Real.log p ≤ Real.log (2 * p) := Real.log_le_log hp_pos (by linarith only [hp_pos])
  have hlog2p_ge1 : 1 ≤ Real.log (2 * p) := by
    have h4_le : (4 : ℝ) ≤ 2 * p := by linarith only [hp2R]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h1 : 1 ≤ Real.log 4 := by linarith only [hlog4, Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) h4_le)
  have hprpow_ge1 : 1 ≤ p ^ (23 / 48 : ℝ) := Real.one_le_rpow hp_ge1 (by norm_num)
  have hprpow_le_sqrt : p ^ (23 / 48 : ℝ) ≤ Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
  have h1_le_sqrt : 1 ≤ Real.sqrt p :=
    Real.le_sqrt_of_sq_le (by linarith only [hp_ge1])
  have hH_le : H ≤ 3 * Real.sqrt p := by
    have hfl : (⌊2 * Real.sqrt p⌋₊ : ℝ) ≤ 2 * Real.sqrt p := Nat.floor_le (by positivity)
    have hH_eq : H = 1 + (⌊2 * Real.sqrt p⌋₊ : ℝ) := by
      dsimp [H]
      unfold andricaSpan
      push_cast
      rfl
    linarith only [hfl, hH_eq, h1_le_sqrt]
  have hJ_asym : |S_J - (Real.pi / 8) * H| ≤ C₀ * p ^ (23 / 48 : ℝ) := (hC₀ n).2
  have hSJ_le : S_J ≤ (3 * Real.pi / 8 + C₀) * Real.sqrt p := by
    have habs := (abs_le.mp hJ_asym).2
    have hpi_nn : 0 ≤ Real.pi / 8 := by positivity [Real.pi_pos]
    have h1 : (Real.pi / 8) * H ≤ (Real.pi / 8) * (3 * Real.sqrt p) :=
      mul_le_mul_of_nonneg_left hH_le hpi_nn
    have h2 : C₀ * p ^ (23 / 48 : ℝ) ≤ C₀ * Real.sqrt p :=
      mul_le_mul_of_nonneg_left hprpow_le_sqrt hC₀_pos.le
    linarith only [habs, h1, h2]
  have hSJ_nn : 0 ≤ S_J := Finset.sum_nonneg fun m _ ↦ jacobiTwoSqDivSum_nonneg_and_mul_log_eq.1 m
  have hsand := sum_odd_jacobi_mul_log_sub_log_nthPrime_bounds n
  have hterm1 : |S_log - Real.log p * S_J| ≤ (3 * C₀ + 5) * p ^ (23 / 48 : ℝ) * Real.log (2 * p) := by
    have habs_le : |S_log - Real.log p * S_J| ≤ (H / p) * S_J := by
      rw [abs_of_nonneg hsand.1]
      exact hsand.2
    have hmul_le : (H / p) * S_J ≤ (3 * Real.sqrt p / p) * ((3 * Real.pi / 8 + C₀) * Real.sqrt p) :=
      mul_le_mul (div_le_div_of_nonneg_right hH_le hp_pos.le) hSJ_le hSJ_nn (by positivity)
    have hprod_eq : (3 * Real.sqrt p / p) * ((3 * Real.pi / 8 + C₀) * Real.sqrt p) =
        3 * (3 * Real.pi / 8 + C₀) := by
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
      calc (3 * Real.sqrt p / p) * ((3 * Real.pi / 8 + C₀) * Real.sqrt p)
          = 3 * (3 * Real.pi / 8 + C₀) * ((Real.sqrt p * Real.sqrt p) / p) := by ring
        _ = 3 * (3 * Real.pi / 8 + C₀) * (p / p) := by rw [hsq]
        _ = 3 * (3 * Real.pi / 8 + C₀) := by rw [div_self hp_pos.ne', mul_one]
    have hconst_le : 3 * (3 * Real.pi / 8 + C₀) ≤ 3 * C₀ + 5 := by
      linarith only [Real.pi_lt_four]
    have h1_le_tail : 1 ≤ p ^ (23 / 48 : ℝ) * Real.log (2 * p) :=
      one_le_mul_of_one_le_of_one_le hprpow_ge1 hlog2p_ge1
    have h35_nn : 0 ≤ 3 * C₀ + 5 := by linarith only [hC₀_pos]
    calc |S_log - Real.log p * S_J|
        ≤ (H / p) * S_J := habs_le
      _ ≤ 3 * (3 * Real.pi / 8 + C₀) := hprod_eq ▸ hmul_le
      _ ≤ 3 * C₀ + 5 := hconst_le
      _ = (3 * C₀ + 5) * 1 := by ring
      _ ≤ (3 * C₀ + 5) * (p ^ (23 / 48 : ℝ) * Real.log (2 * p)) :=
          mul_le_mul_of_nonneg_left h1_le_tail h35_nn
      _ = (3 * C₀ + 5) * p ^ (23 / 48 : ℝ) * Real.log (2 * p) := by ring
  have hterm2 : |Real.log p * (S_J - (Real.pi / 8) * H)| ≤
      C₀ * p ^ (23 / 48 : ℝ) * Real.log (2 * p) := by
    rw [abs_mul, abs_of_nonneg hlogp_nn]
    calc Real.log p * |S_J - (Real.pi / 8) * H|
        ≤ Real.log (2 * p) * (C₀ * p ^ (23 / 48 : ℝ)) :=
          mul_le_mul hlogp_le hJ_asym (abs_nonneg _) (by positivity)
      _ = C₀ * p ^ (23 / 48 : ℝ) * Real.log (2 * p) := by ring
  have hrearr : S_log - (Real.pi / 8) * H * Real.log p =
      (S_log - Real.log p * S_J) + Real.log p * (S_J - (Real.pi / 8) * H) := by ring
  rw [hrearr]
  calc |(S_log - Real.log p * S_J) + Real.log p * (S_J - (Real.pi / 8) * H)|
      ≤ |S_log - Real.log p * S_J| + |Real.log p * (S_J - (Real.pi / 8) * H)| := abs_add_le _ _
    _ ≤ (3 * C₀ + 5) * p ^ (23 / 48 : ℝ) * Real.log (2 * p) +
        C₀ * p ^ (23 / 48 : ℝ) * Real.log (2 * p) := add_le_add hterm1 hterm2
    _ = (4 * C₀ + 5) * p ^ (23 / 48 : ℝ) * Real.log (2 * p) := by ring

/-- **T191.3 (Unconditional `(π / 8) * H * log p_n` Logarithmic Jacobi `1 (mod 4)` Von Mangoldt Convolution Theorem)**:
Combines `T181.4` and `T191.2` across all `n : ℕ` (`100%` GRH-free). -/
theorem exists_logarithmic_jacobi_one_mod_four_vonMangoldt_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(2 * ∑ m ∈ (counterexampleInterval n).filter Odd,
          ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
            jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d)) -
        (Real.pi / 8) * (andricaSpan n : ℝ) * Real.log (nthPrime n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) * Real.log (2 * (nthPrime n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_odd_jacobi_mul_log_short_interval_asymptotic
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have heq :
      2 * ∑ m ∈ (counterexampleInterval n).filter Odd,
          ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
            jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d) =
        ∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m * Real.log (m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact (jacobiTwoSqDivSum_nonneg_and_mul_log_eq.2 m (Finset.mem_filter.mp hm).2).symm
  rw [heq]
  exact hC n

private lemma sum_Ioc_vonMangoldt_le_of_not_andricaAt {n : ℕ} (hnot : ¬ AndricaAt n) :
    ∑ m ∈ counterexampleInterval n, ArithmeticFunction.vonMangoldt m ≤
      27 * (Real.log (nthPrime n : ℝ)) ^ 2 := by
  set p : ℕ := nthPrime n
  set U : ℕ := counterexampleUpper n
  set U₁ : ℕ := U - 1
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
  have hp_le_U₁ : p ≤ U₁ := by omega
  have hU_succ : U = U₁ + 1 := by omega
  have hU_gt_p : p < U := by omega
  have hsplit : Finset.Ioc p U = insert U (Finset.Ioc p U₁) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hU_not : U ∉ Finset.Ioc p U₁ := by
    simp only [Finset.mem_Ioc]
    omega
  have hsum_split :
      ∑ m ∈ counterexampleInterval n, ArithmeticFunction.vonMangoldt m =
        ArithmeticFunction.vonMangoldt U + ∑ m ∈ Finset.Ioc p U₁, ArithmeticFunction.vonMangoldt m := by
    change ∑ m ∈ Finset.Ioc p U, ArithmeticFunction.vonMangoldt m = _
    rw [hsplit, Finset.sum_insert hU_not]
  have hpsi_diff :
      ∑ m ∈ Finset.Ioc p U₁, ArithmeticFunction.vonMangoldt m =
        Chebyshev.psi (U₁ : ℝ) - Chebyshev.psi (p : ℝ) := by
    have hIoc : Finset.Ioc 0 U₁ = Finset.Ioc 0 p ∪ Finset.Ioc p U₁ := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ioc 0 p) (Finset.Ioc p U₁) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Ioc] at hm1 hm2
      omega
    have hpsi_U₁ : Chebyshev.psi (U₁ : ℝ) = ∑ m ∈ Finset.Ioc 0 U₁, ArithmeticFunction.vonMangoldt m := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast]
    have hpsi_p : Chebyshev.psi (p : ℝ) = ∑ m ∈ Finset.Ioc 0 p, ArithmeticFunction.vonMangoldt m := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast]
    rw [hpsi_U₁, hpsi_p, hIoc, Finset.sum_union hdisj, add_sub_cancel_left]
  have htheta_eq : Chebyshev.theta (U₁ : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hIoc : Finset.Ioc 0 U₁ = Finset.Ioc 0 p ∪ Finset.Ioc p U₁ := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ioc 0 p) (Finset.Ioc p U₁) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Ioc] at hm1 hm2
      omega
    have hth_U₁ : Chebyshev.theta (U₁ : ℝ) =
        ∑ q ∈ (Finset.Ioc 0 U₁).filter Nat.Prime, Real.log (q : ℝ) := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast]
    have hth_p : Chebyshev.theta (p : ℝ) =
        ∑ q ∈ (Finset.Ioc 0 p).filter Nat.Prime, Real.log (q : ℝ) := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast]
    have htail : ∑ q ∈ (Finset.Ioc p U₁).filter Nat.Prime, Real.log (q : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq
      have hq_mem : q ∈ counterexampleInterval n := by
        rw [counterexampleInterval, Finset.mem_Ioc]
        exact ⟨hq.1.1, by omega⟩
      exact absurd hq.2 (not_prime_of_mem_counterexampleInterval hnot hq_mem)
    rw [hth_U₁, hth_p, hIoc, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj), htail, add_zero]
  have hgap : (U₁ : ℝ) - (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hU₁_eq : U₁ = p + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := by omega
    rw [hU₁_eq, Nat.cast_add, add_sub_cancel_left]
    exact Nat.floor_le (by positivity)
  have hpsi_le := (psi_sub_psi_le_two_log_sq_of_primeFree (by exact_mod_cast hp2)
    (by exact_mod_cast hp_le_U₁) hgap htheta_eq).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU₁_pos : (0 : ℝ) < (U₁ : ℝ) := by exact_mod_cast (by omega : 0 < U₁)
  have hU_le_4p : U ≤ 4 * p := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hp_pos.le, by nlinarith only [hp2R]⟩
    have hfl_le : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * (p : ℝ) :=
      (Nat.floor_le (by positivity)).trans (by linarith only [hsqrt_le])
    have hfl_nat : ⌊2 * Real.sqrt (p : ℝ)⌋₊ ≤ 2 * p := by exact_mod_cast hfl_le
    omega
  have h4p_le_p3 : (U : ℝ) ≤ (p : ℝ) ^ (3 : ℕ) := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hUR : (U : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast hU_le_4p
    have hp2_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp2R]
    calc (U : ℝ) ≤ 4 * (p : ℝ) := hUR
      _ ≤ (p : ℝ) ^ 2 * (p : ℝ) := mul_le_mul_of_nonneg_right hp2_sq hp_pos.le
      _ = (p : ℝ) ^ (3 : ℕ) := by ring
  have hU_ge4 : (4 : ℝ) ≤ (U : ℝ) := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith only [hp2R])
    have h2_fl : 2 ≤ ⌊2 * Real.sqrt (p : ℝ)⌋₊ :=
      Nat.le_floor (by push_cast; linarith only [h1_sqrt])
    exact_mod_cast (by omega : 4 ≤ U)
  have hlogU_ge1 : 1 ≤ Real.log (U : ℝ) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h1 : 1 ≤ Real.log 4 := by linarith only [hlog4, Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) hU_ge4)
  have hlogU_le_3p : Real.log (U : ℝ) ≤ 3 * Real.log (p : ℝ) := by
    calc Real.log (U : ℝ) ≤ Real.log ((p : ℝ) ^ (3 : ℕ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < U)) h4p_le_p3
      _ = 3 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogU₁_le_U : Real.log (U₁ : ℝ) ≤ Real.log (U : ℝ) :=
    Real.log_le_log hU₁_pos (by exact_mod_cast (by omega : U₁ ≤ U))
  have hlogU₁_nn : 0 ≤ Real.log (U₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U₁))
  have hlog_sq_le : (Real.log (U₁ : ℝ)) ^ 2 ≤ (Real.log (U : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogU₁_nn hlogU₁_le_U 2
  have hlogU_le_sq : Real.log (U : ℝ) ≤ (Real.log (U : ℝ)) ^ 2 := by
    nlinarith only [hlogU_ge1]
  have hlogU_sq_le_p : (Real.log (U : ℝ)) ^ 2 ≤ 9 * (Real.log (p : ℝ)) ^ 2 := by
    have h1 : (Real.log (U : ℝ)) ^ 2 ≤ (3 * Real.log (p : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hlogU_ge1]) hlogU_le_3p 2
    linarith only [h1]
  have hlamU : ArithmeticFunction.vonMangoldt U ≤ Real.log (U : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  rw [hsum_split, hpsi_diff]
  linarith only [hpsi_le, hlamU, hlog_sq_le, hlogU_le_sq, hlogU_sq_le_p]

/-- **T191.4 (Endgame Gateway `3Z'''` — Composite-Divisor `d ≥ 3` Logarithmic Jacobi Hyperbola Gateway)**:
For any `0 < ε`, bounding the `d ≥ 3` odd Jacobi `1 (mod 4)` von Mangoldt convolution sum by
`(π / 16 - ε) * H * log p_n` forces `AndricaAt n` (`100%` GRH-free). -/
theorem exists_logarithmic_jacobi_composite_divisor_gateway {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ m ∈ (counterexampleInterval n).filter Odd,
        ∑ d ∈ m.divisors.filter (fun d ↦ 3 ≤ d ∧ (m / d) % 4 = 1),
          jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d)) ≤
        (Real.pi / 16 - ε) * (andricaSpan n : ℝ) * Real.log (nthPrime n : ℝ) →
      AndricaAt n := by
  obtain ⟨C, hC_pos, hC⟩ := exists_logarithmic_jacobi_one_mod_four_vonMangoldt_asymptotic
  set B : ℝ := (2592 + 2 * C) / (4 * ε)
  refine ⟨Nat.ceil (B ^ (48 : ℕ)) + 1, fun n hn hcomp ↦ ?_⟩
  by_contra hnot
  set p : ℝ := (nthPrime n : ℝ)
  set H : ℝ := (andricaSpan n : ℝ)
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hp2R : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp2
  have hp_pos : 0 < p := by linarith only [hp2R]
  have hp_ge1 : 1 ≤ p := by linarith only [hp2R]
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith only [hp2R])
  have hsplit_sum :
      ∑ m ∈ (counterexampleInterval n).filter Odd,
          ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
            jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d) =
        (∑ m ∈ (counterexampleInterval n).filter Odd,
          if m % 4 = 1 then ArithmeticFunction.vonMangoldt m else 0) +
        (∑ m ∈ (counterexampleInterval n).filter Odd,
          ∑ d ∈ m.divisors.filter (fun d ↦ 3 ≤ d ∧ (m / d) % 4 = 1),
            jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_odd : Odd m := (Finset.mem_filter.mp hm).2
    have hm_ne : m ≠ 0 := by rcases hm_odd with ⟨k, rfl⟩; omega
    have h1_mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm_ne
    have hJ1 : jacobiTwoSqDivSum 1 = 1 := by simp [jacobiTwoSqDivSum, chiFourReal]
    rw [Finset.sum_filter, ← Finset.add_sum_erase m.divisors _ h1_mem]
    simp only [Nat.div_one, hJ1, one_mul]
    congr 1
    conv_rhs => rw [Finset.sum_filter, ← Finset.add_sum_erase m.divisors _ h1_mem]
    have h1_zero : (if 3 ≤ (1 : ℕ) ∧ (m / 1) % 4 = 1 then
        jacobiTwoSqDivSum 1 * ArithmeticFunction.vonMangoldt (m / 1) else 0) = 0 := by
      simp
    rw [h1_zero, zero_add]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_mem := Finset.mem_erase.mp hd
    have hd_ne1 : d ≠ 1 := hd_mem.1
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd_mem.2
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem.2
    have hd_odd : Odd d := hm_odd.of_dvd_nat hd_dvd
    have hd3 : 3 ≤ d := by
      rcases hd_odd with ⟨k, rfl⟩
      omega
    simp [hd3]
  have hd1_le :
      ∑ m ∈ (counterexampleInterval n).filter Odd,
          (if m % 4 = 1 then ArithmeticFunction.vonMangoldt m else 0) ≤
        27 * (Real.log p) ^ 2 := by
    have h1 :
        ∑ m ∈ (counterexampleInterval n).filter Odd,
            (if m % 4 = 1 then ArithmeticFunction.vonMangoldt m else 0) ≤
          ∑ m ∈ (counterexampleInterval n).filter Odd, ArithmeticFunction.vonMangoldt m := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    have h2 :
        ∑ m ∈ (counterexampleInterval n).filter Odd, ArithmeticFunction.vonMangoldt m ≤
          ∑ m ∈ counterexampleInterval n, ArithmeticFunction.vonMangoldt m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    exact h1.trans (h2.trans (sum_Ioc_vonMangoldt_le_of_not_andricaAt hnot))
  have hlower :
      (Real.pi / 8) * H * Real.log p - C * p ^ (23 / 48 : ℝ) * Real.log (2 * p) ≤
        2 * ∑ m ∈ (counterexampleInterval n).filter Odd,
          ∑ d ∈ m.divisors.filter (fun d ↦ (m / d) % 4 = 1),
            jacobiTwoSqDivSum d * ArithmeticFunction.vonMangoldt (m / d) := by
    have habs := (abs_le.mp (hC n)).1
    linarith only [habs]
  have hcomb :
      2 * ε * H * Real.log p ≤
        54 * (Real.log p) ^ 2 + C * p ^ (23 / 48 : ℝ) * Real.log (2 * p) := by
    rw [hsplit_sum] at hlower
    linarith only [hlower, hd1_le, hcomp]
  have hlog2p_le : Real.log (2 * p) ≤ 2 * Real.log p := by
    rw [Real.log_mul (by norm_num) hp_pos.ne']
    have hlog2_le : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2R
    linarith only [hlog2_le]
  have hH_ge : 2 * Real.sqrt p ≤ H := by
    have hlt : 2 * Real.sqrt p < (⌊2 * Real.sqrt p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hH_eq : H = 1 + (⌊2 * Real.sqrt p⌋₊ : ℝ) := by
      dsimp [H]
      unfold andricaSpan
      push_cast
      rfl
    linarith only [hlt, hH_eq]
  have hLHS : 4 * ε * Real.sqrt p * Real.log p ≤ 2 * ε * H * Real.log p := by
    have h2ε_nn : 0 ≤ 2 * ε * Real.log p := by positivity
    calc 4 * ε * Real.sqrt p * Real.log p
        = (2 * Real.sqrt p) * (2 * ε * Real.log p) := by ring
      _ ≤ H * (2 * ε * Real.log p) := mul_le_mul_of_nonneg_right hH_ge h2ε_nn
      _ = 2 * ε * H * Real.log p := by ring
  have hRHS :
      54 * (Real.log p) ^ 2 + C * p ^ (23 / 48 : ℝ) * Real.log (2 * p) ≤
        (54 * Real.log p + 2 * C * p ^ (23 / 48 : ℝ)) * Real.log p := by
    have h1 : C * p ^ (23 / 48 : ℝ) * Real.log (2 * p) ≤
        C * p ^ (23 / 48 : ℝ) * (2 * Real.log p) :=
      mul_le_mul_of_nonneg_left hlog2p_le (by positivity)
    linarith only [h1]
  have hdiv_log : 4 * ε * Real.sqrt p ≤ 54 * Real.log p + 2 * C * p ^ (23 / 48 : ℝ) := by
    have hle : 4 * ε * Real.sqrt p * Real.log p ≤
        (54 * Real.log p + 2 * C * p ^ (23 / 48 : ℝ)) * Real.log p :=
      hLHS.trans (hcomb.trans hRHS)
    exact le_of_mul_le_mul_right hle hlogp_pos
  have hlogp_rpow : Real.log p ≤ 48 * p ^ (1 / 48 : ℝ) := by
    have hp_eq : (p ^ (1 / 48 : ℝ)) ^ (48 : ℕ) = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    have hlog_eq : Real.log p = 48 * Real.log (p ^ (1 / 48 : ℝ)) := by
      conv_lhs => rw [← hp_eq]
      rw [Real.log_pow]
      norm_num
    have hlog_le : Real.log (p ^ (1 / 48 : ℝ)) ≤ p ^ (1 / 48 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith only [hlog_eq, hlog_le]
  have hrpow_mono : p ^ (1 / 48 : ℝ) ≤ p ^ (23 / 48 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
  have hsqrt_bound : 4 * ε * Real.sqrt p ≤ (2592 + 2 * C) * p ^ (23 / 48 : ℝ) := by
    linarith only [hdiv_log, hlogp_rpow, hrpow_mono]
  have hsqrt_split : Real.sqrt p = p ^ (23 / 48 : ℝ) * p ^ (1 / 48 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    norm_num
  have hrpow23_pos : 0 < p ^ (23 / 48 : ℝ) := by positivity
  have hrpow148_le : 4 * ε * p ^ (1 / 48 : ℝ) ≤ 2592 + 2 * C := by
    rw [hsqrt_split] at hsqrt_bound
    have h1 : (4 * ε * p ^ (1 / 48 : ℝ)) * p ^ (23 / 48 : ℝ) ≤
        (2592 + 2 * C) * p ^ (23 / 48 : ℝ) := by
      linarith only [hsqrt_bound]
    exact le_of_mul_le_mul_right h1 hrpow23_pos
  have hrpow_le_B : p ^ (1 / 48 : ℝ) ≤ B := by
    dsimp [B]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hrpow148_le]
  have hp_le_B48 : p ≤ B ^ (48 : ℕ) := by
    have hp_eq : (p ^ (1 / 48 : ℝ)) ^ (48 : ℕ) = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [← hp_eq]
    exact pow_le_pow_left₀ (by positivity) hrpow_le_B 48
  have hn_lt_p : Nat.ceil (B ^ (48 : ℕ)) + 1 ≤ nthPrime n := by
    have hn_p : n + 2 ≤ nthPrime n := Nat.add_two_le_nth_prime n
    omega
  have hB48_lt_p : B ^ (48 : ℕ) < p := by
    have hceil : B ^ (48 : ℕ) ≤ (Nat.ceil (B ^ (48 : ℕ)) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (B ^ (48 : ℕ)) + 1 : ℕ) : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn_lt_p
    push_cast at hcast
    linarith only [hceil, hcast]
  linarith only [hp_le_B48, hB48_lt_p]

end Andrica
