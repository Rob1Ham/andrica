import Andrica.ShortIntervalKernel
import Andrica.ExplicitBridges
import Andrica.RH
import Andrica.PhaseTransition
import Andrica.Verified
import Andrica.ZeroBridgeDischarge

/-!
# Track F — Short-Interval Perron Shift, Two-Regime Kernel Bridges & `O(√x log² x)` Short Intervals (`T36`)

Connects the differenced Perron kernel (`Andrica.ShortIntervalKernel`) and zero-bridge `PerronPsiLogSqBound`
(`Andrica.ZeroBridgeDischarge`) to short-interval `ψ` and prime-gap bounds under solved GRH:
1. `abs_psi_add_sub_psi_le_of_perronPsiLogSqBound` & `exists_shortInterval_psi_log_sq_of_solvedGRH`:
   Zero-bridge short-interval bound `|ψ(x + h) - ψ x - h| ≤ C * √x * (log (2 * x))^2`.
2. `eventually_primeGap_le_sqrt_mul_log_sq_of_perronPsi` & `eventually_primeGap_le_sqrt_mul_log_sq_of_solvedGRH`:
   Zero-bridge Cramér–von Koch prime-gap bound `primeGap n ≤ C * √p_n * (log p_n)^2`.
3. `perron_short_interval_shift_of_grh`, `norm_diff_perronIntegrand_at_opt_shift_le`, and
   `shortIntervalPsiBridge_of_opt_shift_integral`: Residue-free differenced contour shift and optimal
   `σ = 1 / 2 + (log x)⁻¹` reduction for `ShortIntervalPsiBridge`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T36a (Short-Interval `ψ` Bound from `PerronPsiLogSqBound`)**: Any `PerronPsiLogSqBound A`
(`0 ≤ A`) immediately implies the short-interval bound
`|ψ(x + h) - ψ x - h| ≤ 3 * A * √x * (log (2 * x))^2` for all `x ≥ 250,000` and `0 ≤ h ≤ x`. -/
theorem abs_psi_add_sub_psi_le_of_perronPsiLogSqBound
    [hGRH : Fact DirichletLNonvanishingRightOfHalf] {A : ℝ} (hA : 0 ≤ A)
    (hPerron : PerronPsiLogSqBound A) {x h : ℝ}
    (hx : 250000 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
    |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
      3 * A * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
  have hdiff : Chebyshev.psi (x + h) - Chebyshev.psi x - h =
      (Chebyshev.psi (x + h) - (x + h)) - (Chebyshev.psi x - x) := by ring
  have hx_pos : 0 < x := by linarith
  have hxh_ge : 250000 ≤ x + h := by linarith
  have h1 := hPerron hGRH.out (x + h) hxh_ge
  have h2 := hPerron hGRH.out x hx
  have hsqrt_xh : Real.sqrt (x + h) ≤ 2 * Real.sqrt x := by
    have hle4x : x + h ≤ 2 ^ 2 * x := by linarith
    have hsq4x : Real.sqrt (2 ^ 2 * x) = 2 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt hle4x).trans_eq hsq4x
  have hlog_x_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_xh_nonneg : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  have hlog_x_le : Real.log x ≤ Real.log (2 * x) :=
    Real.log_le_log hx_pos (by linarith)
  have hlog_xh_le : Real.log (x + h) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_x_sq : (Real.log x) ^ 2 ≤ (Real.log (2 * x)) ^ 2 := by nlinarith
  have hlog_xh_sq : (Real.log (x + h)) ^ 2 ≤ (Real.log (2 * x)) ^ 2 := by nlinarith
  have hterm1 : A * Real.sqrt (x + h) * (Real.log (x + h)) ^ 2 ≤
      A * (2 * Real.sqrt x) * (Real.log (2 * x)) ^ 2 := by
    have hsqrt_xh_nonneg : 0 ≤ Real.sqrt (x + h) := Real.sqrt_nonneg _
    have hlog2x_sq_nonneg : 0 ≤ (Real.log (2 * x)) ^ 2 := sq_nonneg _
    calc
      A * Real.sqrt (x + h) * (Real.log (x + h)) ^ 2
        ≤ A * Real.sqrt (x + h) * (Real.log (2 * x)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_xh_sq (mul_nonneg hA hsqrt_xh_nonneg)
      _ ≤ A * (2 * Real.sqrt x) * (Real.log (2 * x)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_xh hA) hlog2x_sq_nonneg
  have hterm2 : A * Real.sqrt x * (Real.log x) ^ 2 ≤
      A * Real.sqrt x * (Real.log (2 * x)) ^ 2 :=
    mul_le_mul_of_nonneg_left hlog_x_sq (mul_nonneg hA (Real.sqrt_nonneg x))
  calc
    |Chebyshev.psi (x + h) - Chebyshev.psi x - h|
      = |(Chebyshev.psi (x + h) - (x + h)) - (Chebyshev.psi x - x)| := by rw [hdiff]
    _ ≤ |Chebyshev.psi (x + h) - (x + h)| + |Chebyshev.psi x - x| := abs_sub _ _
    _ ≤ A * Real.sqrt (x + h) * (Real.log (x + h)) ^ 2 +
          A * Real.sqrt x * (Real.log x) ^ 2 := add_le_add h1 h2
    _ ≤ A * (2 * Real.sqrt x) * (Real.log (2 * x)) ^ 2 +
          A * Real.sqrt x * (Real.log (2 * x)) ^ 2 := add_le_add hterm1 hterm2
    _ = 3 * A * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by ring

/-- **T36b (Prime-Gap `O(√p_n log² p_n)` Bound from `PerronPsiLogSqBound`)**: Under solved GRH,
any `PerronPsiLogSqBound A` (`0 ≤ A`) yields an explicit `C > 0` such that
`(primeGap n : ℝ) ≤ C * √p_n * (log p_n)^2` eventually (and in fact for all `n ≥ N₀`). -/
theorem eventually_primeGap_le_sqrt_mul_log_sq_of_perronPsi
    [Fact DirichletLNonvanishingRightOfHalf] {A : ℝ} (hA : 0 ≤ A)
    (hPerron : PerronPsiLogSqBound A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (primeGap n : ℝ) ≤ C * Real.sqrt (nthPrime n : ℝ) * (Real.log (nthPrime n : ℝ)) ^ 2 := by
  set K : ℝ := 4 * (A + 1)
  have hK_pos : 0 < K := by dsimp [K]; linarith
  refine ⟨3 * K, by positivity, ?_⟩
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlog_rpow :
      Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hlog_sq_div_sqrt :
      Filter.Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    simpa [sq] using hlog_rpow.mul hlog_rpow
  have h_ev_ge : ∀ᶠ n : ℕ in Filter.atTop, (250000 : ℝ) ≤ (nthPrime n : ℝ) :=
    hp_atTop.eventually (Filter.eventually_ge_atTop 250000)
  have h_ev_small : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 < K⁻¹ :=
    (hp_atTop.eventually (hlog_sq_div_sqrt.eventually (gt_mem_nhds (inv_pos.mpr hK_pos))))
  filter_upwards [h_ev_ge, h_ev_small] with n hn_ge hn_small
  set p : ℝ := (nthPrime n : ℝ)
  have hp_pos : 0 < p := by linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hlog_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hpow_sq : (p ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hK_log_le : K * (Real.log p) ^ 2 ≤ Real.sqrt p := by
    have hdiv_lt : (Real.log p) ^ 2 / Real.sqrt p < K⁻¹ := by
      rw [← hpow_sq, ← div_pow]
      exact hn_small
    have h1 : (Real.log p) ^ 2 < K⁻¹ * Real.sqrt p := (div_lt_iff₀ hsqrt_pos).mp hdiv_lt
    have h2 : K * (Real.log p) ^ 2 < K * (K⁻¹ * Real.sqrt p) := mul_lt_mul_of_pos_left h1 hK_pos
    rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at h2
    exact h2.le
  set L : ℝ := K * (Real.log p) ^ 2
  set y : ℝ := (Real.sqrt p + L) ^ 2
  have hL_pos : 0 < L := mul_pos hK_pos (sq_pos_of_pos hlog_pos)
  have hsqrt_y : Real.sqrt y = Real.sqrt p + L :=
    Real.sqrt_sq (by linarith [hsqrt_pos, hL_pos])
  have hsqrt_p_ge : 500 ≤ Real.sqrt p := by
    have h500 : (500 : ℝ) ^ 2 ≤ p := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt h500
  have hsqrt_y_lt_p : Real.sqrt y < p := by
    have h1 : Real.sqrt y ≤ 2 * Real.sqrt p := by linarith
    have h2 : 2 * Real.sqrt p < Real.sqrt p * Real.sqrt p := by nlinarith
    rw [Real.mul_self_sqrt hp_pos.le] at h2
    linarith
  have hy_lt_psq : y < p ^ 2 := by
    have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg y]
  have hp_lt_y : p < y := by
    have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith
  have hy_ge : 250000 ≤ y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_y_lt : Real.log y < 2 * Real.log p := by
    calc
      Real.log y < Real.log (p ^ 2) := Real.log_lt_log (by linarith) hy_lt_psq
      _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
  have hlog_y_sq_lt : (Real.log y) ^ 2 < 4 * (Real.log p) ^ 2 := by nlinarith
  have herr : ∀ x : ℝ, 250000 ≤ x →
      |Chebyshev.theta x - x| ≤ (A + 1) * Real.sqrt x * (Real.log x) ^ 2 :=
    fun x hx ↦ abs_theta_sub_le_add_one_of_perron_psi hx
      (hPerron (inferInstance : Fact DirichletLNonvanishingRightOfHalf).out x hx)
  have herr_p : Chebyshev.theta p - p ≤ (A + 1) * Real.sqrt p * (Real.log p) ^ 2 :=
    (abs_le.mp (herr p hn_ge)).2
  have herr_y : -((A + 1) * Real.sqrt y * (Real.log y) ^ 2) ≤ Chebyshev.theta y - y :=
    (abs_le.mp (herr y hy_ge)).1
  have hEy : (A + 1) * Real.sqrt y * (Real.log y) ^ 2 <
      4 * (A + 1) * Real.sqrt p * (Real.log p) ^ 2 + 4 * (A + 1) * K * (Real.log p) ^ 4 := by
    have hA1_pos : 0 < A + 1 := by linarith
    have hsqrt_y_pos : 0 < Real.sqrt y := by linarith
    have h1 : (A + 1) * Real.sqrt y * (Real.log y) ^ 2 <
        (A + 1) * Real.sqrt y * (4 * (Real.log p) ^ 2) :=
      mul_lt_mul_of_pos_left hlog_y_sq_lt (mul_pos hA1_pos hsqrt_y_pos)
    have h2 : (A + 1) * Real.sqrt y * (4 * (Real.log p) ^ 2) =
        4 * (A + 1) * Real.sqrt p * (Real.log p) ^ 2 + 4 * (A + 1) * K * (Real.log p) ^ 4 := by
      rw [hsqrt_y]
      dsimp [L]
      ring
    linarith
  have hy_sub_p : y - p =
      8 * (A + 1) * Real.sqrt p * (Real.log p) ^ 2 + 4 * (A + 1) * K * (Real.log p) ^ 4 := by
    dsimp [y, L]
    have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
    have hK1 : 2 * K = 8 * (A + 1) := by dsimp [K]; ring
    have hK2 : K ^ 2 = 4 * (A + 1) * K := by dsimp [K]; ring
    calc
      (Real.sqrt p + K * (Real.log p) ^ 2) ^ 2 - p
        = (Real.sqrt p) ^ 2 - p + (2 * K) * Real.sqrt p * (Real.log p) ^ 2 +
            K ^ 2 * (Real.log p) ^ 4 := by ring
      _ = 8 * (A + 1) * Real.sqrt p * (Real.log p) ^ 2 +
            4 * (A + 1) * K * (Real.log p) ^ 4 := by
          rw [hsq, sub_self, zero_add, hK1, hK2]
  have htheta : Chebyshev.theta p < Chebyshev.theta y := by
    have hpos1 : 0 < (A + 1) * Real.sqrt p * (Real.log p) ^ 2 := by positivity
    linarith
  obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
  have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
  have hsucc_le_y : (nthPrime (n + 1) : ℝ) ≤ y :=
    (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
  have hgap_le : (primeGap n : ℝ) ≤ y - p := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
    linarith
  have hK4_le : 4 * (A + 1) * K * (Real.log p) ^ 4 ≤ K * Real.sqrt p * (Real.log p) ^ 2 := by
    have hK2_eq : 4 * (A + 1) * K = K ^ 2 := by dsimp [K]; ring
    rw [hK2_eq]
    calc
      K ^ 2 * (Real.log p) ^ 4
        = K * (K * (Real.log p) ^ 2) * (Real.log p) ^ 2 := by ring
      _ ≤ K * Real.sqrt p * (Real.log p) ^ 2 := by
          gcongr
  have h8_eq : 8 * (A + 1) = 2 * K := by dsimp [K]; ring
  rw [h8_eq] at hy_sub_p
  linarith

/-- **T36c (Residue-Free Differenced Short-Interval Perron Shift Under GRH)**: Subtracting
`perron_vertical_shift_of_grh` (`T22d`) at `x + h` and `x` (`0 < x`, `0 ≤ h`) shifts the
short-interval Perron integral from `Re s = σ₂` down to `Re s = σ₁` (`1 / 2 < σ₁ ≤ σ₂`) with zero
interior residues. -/
theorem perron_short_interval_shift_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x h σ₁ σ₂ T : ℝ}
    (hx : 0 < x) (hh : 0 ≤ h) (hσ₁ : 1 / 2 < σ₁) (hσ : σ₁ ≤ σ₂) (hT : 0 ≤ T) :
    Complex.I •
        (∫ y : ℝ in (-T)..T,
          (perronIntegrand χ (x + h) ((σ₂ : ℂ) + (y : ℂ) * Complex.I) -
            perronIntegrand χ x ((σ₂ : ℂ) + (y : ℂ) * Complex.I))) =
      Complex.I •
          (∫ y : ℝ in (-T)..T,
            (perronIntegrand χ (x + h) ((σ₁ : ℂ) + (y : ℂ) * Complex.I) -
              perronIntegrand χ x ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) +
        (∫ u : ℝ in σ₁..σ₂,
          (perronIntegrand χ (x + h) ((u : ℂ) + (T : ℂ) * Complex.I) -
            perronIntegrand χ x ((u : ℂ) + (T : ℂ) * Complex.I))) -
        (∫ u : ℝ in σ₁..σ₂,
          (perronIntegrand χ (x + h) ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) -
            perronIntegrand χ x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) := by
  have hxh : 0 < x + h := by linarith
  have hσ₂ : 1 / 2 < σ₂ := lt_of_lt_of_le hσ₁ hσ
  have hcont_vert : ∀ {z σ : ℝ}, 0 < z → 1 / 2 < σ →
      IntervalIntegrable
        (fun y : ℝ ↦ perronIntegrand χ z ((σ : ℂ) + (y : ℂ) * Complex.I))
        MeasureTheory.volume (-T) T := by
    intro z σ hz hσ_gt
    refine Continuous.intervalIntegrable ?_ (-T) T
    have hc_perron : ContinuousOn (perronIntegrand χ z) {s : ℂ | 1 / 2 < s.re} :=
      (differentiableOn_perronIntegrand_rightOfHalf χ hz).continuousOn
    refine hc_perron.comp_continuous (by fun_prop) fun y ↦ ?_
    change 1 / 2 < ((σ : ℂ) + (y : ℂ) * Complex.I).re
    simpa using hσ_gt
  have hcont_horiz : ∀ {z : ℝ} (c : ℝ), 0 < z →
      IntervalIntegrable
        (fun u : ℝ ↦ perronIntegrand χ z ((u : ℂ) + (c : ℂ) * Complex.I))
        MeasureTheory.volume σ₁ σ₂ := by
    intro z c hz
    refine ContinuousOn.intervalIntegrable ?_
    have hc_perron : ContinuousOn (perronIntegrand χ z) {s : ℂ | 1 / 2 < s.re} :=
      (differentiableOn_perronIntegrand_rightOfHalf χ hz).continuousOn
    refine hc_perron.comp (Continuous.continuousOn (by fun_prop)) fun u hu ↦ ?_
    rw [Set.uIcc_of_le hσ] at hu
    change 1 / 2 < ((u : ℂ) + (c : ℂ) * Complex.I).re
    simpa using lt_of_lt_of_le hσ₁ hu.1
  rw [intervalIntegral.integral_sub (hcont_vert hxh hσ₂) (hcont_vert hx hσ₂),
    intervalIntegral.integral_sub (hcont_vert hxh hσ₁) (hcont_vert hx hσ₁),
    intervalIntegral.integral_sub (hcont_horiz T hxh) (hcont_horiz T hx),
    intervalIntegral.integral_sub (hcont_horiz (-T) hxh) (hcont_horiz (-T) hx),
    smul_sub, smul_sub]
  have h1 := perron_vertical_shift_of_grh χ hxh hσ₁ hσ hT
  have h2 := perron_vertical_shift_of_grh χ hx hσ₁ hσ hT
  linear_combination h1 - h2

/-- **T36d (Optimal-Shift Differenced Perron Integrand Majorant via `T34c`)**: Along the optimal
shifted line `σ = 1 / 2 + (log x)⁻¹` (`x ≥ 8`, `0 ≤ h ≤ x`, so `0 ≤ σ ≤ 1` and `(x + h)^σ ≤ 2 * e * √x`),
`norm_shortIntervalKernel_le_min` (`T34c`) suppresses low frequencies `|t| ≤ x / h` cleanly: -/
theorem norm_diff_perronIntegrand_at_opt_shift_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {x h : ℝ} (hx : 8 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) (t : ℝ) :
    let σ : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹
    ‖perronIntegrand χ (x + h) ((σ : ℂ) + (t : ℂ) * Complex.I) -
        perronIntegrand χ x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖logDeriv (entireL χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        min (Real.exp 1 * h / Real.sqrt x)
          (4 * Real.exp 1 * Real.sqrt x / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) := by
  intro σ
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hlog_ge_2 : 2 ≤ Real.log x := by
    have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ x := by norm_num at *; linarith
    have hlog3 : ((3 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
      Real.le_log_of_pow_le (by norm_num) hpow
    have h2 := Real.log_two_gt_d9
    norm_num at hlog3
    linarith
  have hs_re : s.re = σ := by simp [s]
  have hσ0 : 0 ≤ s.re := by
    rw [hs_re]
    dsimp [σ]
    positivity
  have hσ1 : s.re ≤ 1 := by
    rw [hs_re]
    dsimp [σ]
    have hinv : (Real.log x)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlog_ge_2
    linarith
  have hfac : perronIntegrand χ (x + h) s - perronIntegrand χ x s =
      (-logDeriv (entireL χ) s) * ((((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) / s) := by
    unfold perronIntegrand
    ring
  rw [hfac, norm_mul, norm_neg]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hmin := norm_shortIntervalKernel_le_min hx_pos hh0 hσ0 hσ1
  rw [hs_re] at hmin
  refine hmin.trans (min_le_min ?_ ?_)
  · have hrpow_eq : x ^ σ = Real.exp 1 * Real.sqrt x := rpow_half_add_inv_log hx1
    have hsub1 : x ^ (σ - 1) = x ^ σ / x := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one]
    have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    refine le_of_eq ?_
    calc
      h * x ^ (σ - 1)
        = h * ((Real.exp 1 * Real.sqrt x) / x) := by rw [hsub1, hrpow_eq]
      _ = h * ((Real.exp 1 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x)) := by rw [hsqrt_sq]
      _ = Real.exp 1 * h / Real.sqrt x := by field_simp [hsqrt_ne]
  · refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
    have hσ_nonneg : 0 ≤ σ := by dsimp [σ]; positivity
    have hσ_le1 : σ ≤ 1 := by simpa [hs_re] using hσ1
    have hxh_rpow : (x + h) ^ σ ≤ (2 * x) ^ σ :=
      Real.rpow_le_rpow (by linarith) (by linarith) hσ_nonneg
    have h2x_rpow : (2 * x) ^ σ = (2 : ℝ) ^ σ * x ^ σ :=
      Real.mul_rpow (by norm_num) hx_pos.le
    have h2_rpow : (2 : ℝ) ^ σ ≤ 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hσ_le1
    have hx_rpow : x ^ σ = Real.exp 1 * Real.sqrt x := rpow_half_add_inv_log hx1
    have hprod_nonneg : 0 ≤ Real.exp 1 * Real.sqrt x := by positivity
    calc
      2 * (x + h) ^ σ
        ≤ 2 * ((2 : ℝ) ^ σ * x ^ σ) := by linarith [hxh_rpow, h2x_rpow]
      _ = 2 * ((2 : ℝ) ^ σ * (Real.exp 1 * Real.sqrt x)) := by rw [hx_rpow]
      _ ≤ 2 * (2 * (Real.exp 1 * Real.sqrt x)) := by gcongr
      _ = 4 * Real.exp 1 * Real.sqrt x := by ring

/-- **T36e (Reduction of `ShortIntervalPsiBridge` to Optimal-Shift Differenced Perron Bound)**:
Whenever `RiemannHypothesis` implies that `ψ(x + h) - ψ x - h` is approximated within
`c₁ * √x * log x` by a truncated vertical integral along `σ = 1 / 2 + (log x)⁻¹` whose `logDeriv`
pairing against the `T36d` two-regime kernel is bounded by `c₂ * √x * log x`,
`ShortIntervalPsiBridge (c₁ + c₂)` holds! -/
theorem shortIntervalPsiBridge_of_opt_shift_integral {c₁ c₂ : ℝ}
    (hApprox : RiemannHypothesis → ∀ x h : ℝ, 250000 ≤ x → 0 < h → h ≤ x →
      ∃ T : ℝ, 0 ≤ T ∧
        |(Chebyshev.psi (x + h) - Chebyshev.psi x - h) -
            ((1 / (2 * Real.pi)) *
              (∫ t : ℝ in (-T)..T,
                (perronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                    ((((1 / 2 : ℝ) + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
                  perronIntegrand (1 : DirichletCharacter ℂ 1) x
                    ((((1 / 2 : ℝ) + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re| ≤
          c₁ * Real.sqrt x * Real.log x ∧
        (1 / (2 * Real.pi)) *
            (∫ t : ℝ in (-T)..T,
              ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                  ((((1 / 2 : ℝ) + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                min (Real.exp 1 * h / Real.sqrt x)
                  (4 * Real.exp 1 * Real.sqrt x /
                    ‖((((1 / 2 : ℝ) + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)) ≤
          c₂ * Real.sqrt x * Real.log x) :
    ShortIntervalPsiBridge (c₁ + c₂) := by
  intro hRH x h hx hh0 hhx
  obtain ⟨T, hT, h1, h2⟩ := hApprox hRH x h hx hh0 hhx
  set σ : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹
  let diff : ℝ → ℂ := fun t ↦
    perronIntegrand (1 : DirichletCharacter ℂ 1) (x + h) ((σ : ℂ) + (t : ℂ) * Complex.I) -
      perronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (t : ℂ) * Complex.I)
  let maj : ℝ → ℝ := fun t ↦
    ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
      min (Real.exp 1 * h / Real.sqrt x)
        (4 * Real.exp 1 * Real.sqrt x / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖)
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith [inv_pos.mpr hlog_pos]
  have hentire_ne : ∀ s : ℂ, 1 / 2 < s.re → entireL (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
    intro s hs
    simp only [entireL, ↓reduceIte]
    rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
    · dsimp [DirichletCharacter.LFunctionTrivChar₁]
      rw [Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero_of_ne hs1) ?_
      simpa [DirichletCharacter.LFunction_modOne_eq] using
        riemannZeta_ne_zero_of_half_lt_re hRH hs hs1
  have hcont_logDeriv : ContinuousOn (logDeriv (entireL (1 : DirichletCharacter ℂ 1)))
      {s : ℂ | 1 / 2 < s.re} := by
    have hlog : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s
      exact logDeriv_apply _ s
    rw [hlog]
    exact ((analyticOnNhd_entireL (1 : DirichletCharacter ℂ 1) _).deriv.div
      (analyticOnNhd_entireL (1 : DirichletCharacter ℂ 1) _) hentire_ne).continuousOn
  have hcont_line : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hline_mem : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ {s : ℂ | 1 / 2 < s.re} := by
    intro t
    change 1 / 2 < ((σ : ℂ) + (t : ℂ) * Complex.I).re
    simpa using hσ_gt
  have hline_ne : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t ht
    have hre := congr_arg Complex.re ht
    simp at hre
    linarith
  have hcont_perron : ∀ y : ℝ, 0 < y →
      Continuous (fun t : ℝ ↦
        perronIntegrand (1 : DirichletCharacter ℂ 1) y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro y hy
    have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ (y : ℂ) ^ s / s) {s : ℂ | 1 / 2 < s.re} := by
      intro s hs
      have hs_ne : s ≠ 0 := by
        intro h0
        rw [h0] at hs
        change 1 / 2 < (0 : ℂ).re at hs
        rw [Complex.zero_re] at hs
        linarith
      exact ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).div
        differentiableAt_id hs_ne).differentiableWithinAt
    have hperron_cont : ContinuousOn (perronIntegrand (1 : DirichletCharacter ℂ 1) y)
        {s : ℂ | 1 / 2 < s.re} :=
      hcont_logDeriv.neg.mul h2.continuousOn
    exact hperron_cont.comp_continuous hcont_line hline_mem
  have hcont_norm_diff : Continuous (fun t : ℝ ↦ ‖diff t‖) := by
    dsimp [diff]
    exact ((hcont_perron (x + h) (by linarith)).sub (hcont_perron x hx_pos)).norm
  have hcont_maj : Continuous maj := by
    dsimp [maj]
    refine (hcont_logDeriv.comp_continuous hcont_line hline_mem).norm.mul ?_
    refine continuous_const.min ?_
    exact continuous_const.div hcont_line.norm fun t ↦ norm_ne_zero_iff.mpr (hline_ne t)
  have hT_le : -T ≤ T := neg_le_self hT
  have h_re_le :
      |((1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)).re| ≤
        (1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, maj t) := by
    have hpi_nonneg : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
    have hcoef_eq : (1 / (2 * Real.pi) : ℂ) = (((1 / (2 * Real.pi) : ℝ)) : ℂ) := by
      push_cast
      rfl
    calc
      |((1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)).re|
        ≤ ‖(1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)‖ := Complex.abs_re_le_norm _
      _ = ‖(((1 / (2 * Real.pi) : ℝ)) : ℂ)‖ * ‖∫ t : ℝ in (-T)..T, diff t‖ := by
          rw [hcoef_eq, norm_mul]
      _ = (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (-T)..T, diff t‖ := by
          rw [Complex.norm_of_nonneg hpi_nonneg]
      _ ≤ (1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, ‖diff t‖) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hT_le)
            hpi_nonneg
      _ ≤ (1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, maj t) := by
          refine mul_le_mul_of_nonneg_left ?_ hpi_nonneg
          refine intervalIntegral.integral_mono_on hT_le
            (hcont_norm_diff.intervalIntegrable (-T) T)
            (hcont_maj.intervalIntegrable (-T) T) fun t _ ↦ ?_
          exact norm_diff_perronIntegrand_at_opt_shift_le (1 : DirichletCharacter ℂ 1)
            (by linarith) hh0.le hhx t
  have h_tri :
      |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
        |(Chebyshev.psi (x + h) - Chebyshev.psi x - h) -
            ((1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)).re| +
          |((1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)).re| := by
    have := abs_add_le
      ((Chebyshev.psi (x + h) - Chebyshev.psi x - h) -
        ((1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)).re)
      (((1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)).re)
    simpa only [sub_add_cancel] using this
  have h1' :
      |(Chebyshev.psi (x + h) - Chebyshev.psi x - h) -
          ((1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, diff t)).re| ≤
        c₁ * Real.sqrt x * Real.log x := h1
  have h2' : (1 / (2 * Real.pi)) * (∫ t : ℝ in (-T)..T, maj t) ≤
      c₂ * Real.sqrt x * Real.log x := h2
  linarith

/-- **T36f (Zero-Bridge Short-Interval `O(√x log² x)` `ψ` Bound Under Solved GRH)**:
Instantiates `abs_psi_add_sub_psi_le_of_perronPsiLogSqBound` with `exists_perronPsiLogSqBound`. -/
theorem exists_shortInterval_psi_log_sq_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, 250000 ≤ x → 0 ≤ h → h ≤ x →
      |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
        C * Real.sqrt x * (Real.log (2 * x)) ^ 2 := by
  obtain ⟨A, hA, hPerron⟩ := exists_perronPsiLogSqBound
  refine ⟨3 * A, by positivity, fun x h hx hh0 hhx ↦ ?_⟩
  exact abs_psi_add_sub_psi_le_of_perronPsiLogSqBound hA hPerron hx hh0 hhx

/-- **T36g (Zero-Bridge `O(√p_n log² p_n)` Prime-Gap Bound Under Solved GRH)**:
Instantiates `eventually_primeGap_le_sqrt_mul_log_sq_of_perronPsi` with `exists_perronPsiLogSqBound`. -/
theorem eventually_primeGap_le_sqrt_mul_log_sq_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (primeGap n : ℝ) ≤ C * Real.sqrt (nthPrime n : ℝ) * (Real.log (nthPrime n : ℝ)) ^ 2 := by
  obtain ⟨A, hA, hPerron⟩ := exists_perronPsiLogSqBound
  exact eventually_primeGap_le_sqrt_mul_log_sq_of_perronPsi hA hPerron

end Andrica
