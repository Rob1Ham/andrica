import Andrica.Asymptotic
import Andrica.Verified
import Andrica.ExplicitBridges
import Andrica.PhaseTransition

/-!
# Task `T37` — All-`n` `O(log⁴ p_n)` Andrica Bound & Sub-`1/2` Smarandache–Andrica From `ψ` `log⁴` Error

Goal: Prove all 4 target `theorem`s below with **zero `sorry`s** and **zero `native_decide`**,
keeping every target theorem signature byte-for-byte unchanged.

Key shortcut for `T37a`:
- Below `nthPrime n < 1,000,000`: use `andricaAt_of_nthPrime_lt_1000000` (`≤ 1 ≤ max 1 ...`).
- Above `1,000,000 ≤ nthPrime n`: set `p = (nthPrime n : ℝ)`, `K = 4 * (C + 1)`, `L = K * (Real.log p) ^ 4`.
  * If `Real.sqrt p ≤ L`: by Bertrand (`andricaDiff_lt_sqrt_two_sub_one_mul n` from `Andrica/Asymptotic.lean`),
    `andricaDiff n < (Real.sqrt 2 - 1) * Real.sqrt p < Real.sqrt p ≤ L ≤ max 1 L` in 3 lines!
  * If `L < Real.sqrt p`: set `y = (Real.sqrt p + L) ^ 2`. Then `Real.sqrt y = Real.sqrt p + L < 2 * Real.sqrt p < p`
    (since `1,000,000 ≤ p` implies `1000 ≤ √p`), so `y < p ^ 2`, hence `Real.log y < 2 * Real.log p`
    and `(Real.log y) ^ 4 < 16 * (Real.log p) ^ 4`! Wait: check the factor `16` vs `4`!
    With `(Real.log y) ^ 4 < 16 * (Real.log p) ^ 4`, `E(y) = (C + 1) * √y * (log y)^4 < 16 * (C + 1) * (√p + L) * (log p)^4 = 16*(C+1)*√p*(log p)^4 + 16*(C+1)*L*(log p)^4`,
    whereas `y - p = 2 * L * √p + L ^ 2`. Taking **`K = 16 * (C + 1)`** gives `2 * K = 32 * (C + 1) > 17 * (C + 1)`
    and `K ^ 2 = 16 * (C + 1) * K`! Everything cancels cleanly with `K = 16 * (C + 1)`!
-/

namespace Andrica

set_option linter.concreteInstances false

private lemma three_mul_log_four_add_four_le_eighteen_t37 :
    3 * (Real.log 4 + 4) ≤ 18 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma abs_theta_sub_le_add_one_of_psi_log_pow_four {C x : ℝ} (hx : 250000 ≤ x)
    (hpsi : |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4) :
    |Chebyshev.theta x - x| ≤ (C + 1) * Real.sqrt x * (Real.log x) ^ 4 := by
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
  have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
    Real.le_log_of_pow_le (by norm_num) hpow
  have hlog_gt : 4.8 < Real.log x := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlog_sq : 18 ≤ (Real.log x) ^ 2 := by nlinarith
  have hlog_pow4 : 18 ≤ (Real.log x) ^ 4 := by
    have hpow4 : (Real.log x) ^ 4 = ((Real.log x) ^ 2) ^ 2 := by ring
    nlinarith
  have hconst : 3 * (Real.log 4 + 4) ≤ (Real.log x) ^ 4 :=
    three_mul_log_four_add_four_le_eighteen_t37.trans hlog_pow4
  have hmul : 3 * (Real.log 4 + 4) * Real.sqrt x ≤ Real.sqrt x * (Real.log x) ^ 4 := by
    have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have habs := abs_theta_sub_le_of_abs_psi_sub_le hpsi
  linarith

/-- **T37a (All-`n` Polylogarithmic Andrica Root-Gap Bound from `ψ` `O(√x log⁴ x)` Error)**:
For **every** constant `C ≥ 0`, if `|Chebyshev.psi x - x| ≤ C * √x * (log x)^4` holds for all
`x ≥ 250,000`, then combining `abs_theta_sub_le_of_abs_psi_sub_le`, `andricaAt_of_nthPrime_lt_1000000`,
and `andricaDiff_lt_sqrt_two_sub_one_mul` yields for **all `n : ℕ`** (`zero` cutoff!):
`andricaDiff n ≤ max 1 (16 * (C + 1) * (Real.log (nthPrime n : ℝ)) ^ 4)`. -/
theorem andricaDiff_le_all_n_of_psi_log_pow_four {C : ℝ} (hC : 0 ≤ C)
    (hpsi : ∀ x : ℝ, 250000 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4)
    (n : ℕ) :
    andricaDiff n ≤ max 1 (16 * (C + 1) * (Real.log (nthPrime n : ℝ)) ^ 4) := by
  rcases lt_or_ge (nthPrime n) 1000000 with hlt | hge
  · exact (andricaAt_of_nthPrime_lt_1000000 hlt).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    set p : ℝ := (nthPrime n : ℝ)
    have hp_ge : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hge
    have hp_pos : 0 < p := by linarith
    have hlog_p_pos : 0 < Real.log p := Real.log_pos (by linarith)
    set K : ℝ := 16 * (C + 1)
    have hK_pos : 0 < K := by dsimp [K]; linarith
    set L : ℝ := K * (Real.log p) ^ 4
    have hL_pos : 0 < L := mul_pos hK_pos (pow_pos hlog_p_pos 4)
    rcases le_or_gt (Real.sqrt p) L with hsqrt_le_L | hL_lt_sqrt
    · have hbert := andricaDiff_lt_sqrt_two_sub_one_mul n
      have hsqrt2_lt : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hsqrt_p_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
      have hmul : (Real.sqrt 2 - 1) * Real.sqrt p ≤ Real.sqrt p := by nlinarith
      exact (hbert.le.trans hmul).trans hsqrt_le_L
    · set y : ℝ := (Real.sqrt p + L) ^ 2
      have hsqrt_y : Real.sqrt y = Real.sqrt p + L :=
        Real.sqrt_sq (by linarith [Real.sqrt_nonneg p, hL_pos])
      have hsqrt_y_lt : Real.sqrt y < 2 * Real.sqrt p := by linarith
      have hy_lt_4p : y < 4 * p := by
        have hsqy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by positivity)
        have hsqp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
        nlinarith [Real.sqrt_nonneg y]
      have hy_lt_psq : y < p ^ 2 := by nlinarith
      have hp_lt_y : p < y := by
        have hsqp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
        nlinarith [Real.sqrt_pos.mpr hp_pos]
      have hp_ge250k : 250000 ≤ p := by linarith
      have hy_ge250k : 250000 ≤ y := by linarith
      have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
      have hlog_y_lt : Real.log y < 2 * Real.log p := by
        calc
          Real.log y < Real.log (p ^ 2) := Real.log_lt_log (by linarith) hy_lt_psq
          _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
      have hlog_y_sq_lt : (Real.log y) ^ 2 < 4 * (Real.log p) ^ 2 := by nlinarith
      have hlog_y_pow4_lt : (Real.log y) ^ 4 < 16 * (Real.log p) ^ 4 := by
        have hsq_y_nonneg : 0 ≤ (Real.log y) ^ 2 := sq_nonneg _
        have hsq_p_nonneg : 0 ≤ (Real.log p) ^ 2 := sq_nonneg _
        calc
          (Real.log y) ^ 4 = ((Real.log y) ^ 2) ^ 2 := by ring
          _ < (4 * (Real.log p) ^ 2) ^ 2 := by nlinarith
          _ = 16 * (Real.log p) ^ 4 := by ring
      have herr : ∀ x : ℝ, 250000 ≤ x →
          |Chebyshev.theta x - x| ≤ (C + 1) * Real.sqrt x * (Real.log x) ^ 4 :=
        fun x hx ↦ abs_theta_sub_le_add_one_of_psi_log_pow_four hx (hpsi x hx)
      have herr_p : Chebyshev.theta p - p ≤ (C + 1) * Real.sqrt p * (Real.log p) ^ 4 :=
        (abs_le.mp (herr p hp_ge250k)).2
      have herr_y : -((C + 1) * Real.sqrt y * (Real.log y) ^ 4) ≤ Chebyshev.theta y - y :=
        (abs_le.mp (herr y hy_ge250k)).1
      have hEy : (C + 1) * Real.sqrt y * (Real.log y) ^ 4 <
          16 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 + 16 * (C + 1) * K * (Real.log p) ^ 8 := by
        have hC1_pos : 0 < C + 1 := by linarith
        have hsqrt_y_pos : 0 < Real.sqrt y := by linarith [Real.sqrt_pos.mpr hp_pos, hL_pos]
        have h1 : (C + 1) * Real.sqrt y * (Real.log y) ^ 4 <
            (C + 1) * Real.sqrt y * (16 * (Real.log p) ^ 4) :=
          mul_lt_mul_of_pos_left hlog_y_pow4_lt (mul_pos hC1_pos hsqrt_y_pos)
        have h2 : (C + 1) * Real.sqrt y * (16 * (Real.log p) ^ 4) =
            16 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 +
              16 * (C + 1) * K * (Real.log p) ^ 8 := by
          rw [hsqrt_y]
          dsimp [L]
          ring
        linarith
      have hy_sub_p : y - p =
          32 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 + 16 * (C + 1) * K * (Real.log p) ^ 8 := by
        dsimp [y, L]
        have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
        have hK1 : 2 * K = 32 * (C + 1) := by dsimp [K]; ring
        have hK2 : K ^ 2 = 16 * (C + 1) * K := by dsimp [K]; ring
        calc
          (Real.sqrt p + K * (Real.log p) ^ 4) ^ 2 - p
            = (Real.sqrt p) ^ 2 - p + (2 * K) * Real.sqrt p * (Real.log p) ^ 4 +
                K ^ 2 * (Real.log p) ^ 8 := by ring
          _ = 32 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 +
                16 * (C + 1) * K * (Real.log p) ^ 8 := by
              rw [hsq, sub_self, zero_add, hK1, hK2]
      have htheta : Chebyshev.theta p < Chebyshev.theta y := by
        have hC1_pos : 0 < C + 1 := by linarith
        have hpos1 : 0 < (C + 1) * Real.sqrt p * (Real.log p) ^ 4 := by positivity
        linarith
      obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
      have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
      have hsucc_le : nthPrime (n + 1) ≤ q :=
        (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
      have hsucc_le_y : (nthPrime (n + 1) : ℝ) ≤ y :=
        (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
      have hsqrt_le : Real.sqrt (nthPrime (n + 1) : ℝ) ≤ Real.sqrt p + L := by
        simpa [hsqrt_y] using Real.sqrt_le_sqrt hsucc_le_y
      unfold andricaDiff
      linarith

/-- **T37b (Prime-Gap Bound from `andricaDiff` Bound)**:
Whenever `andricaDiff n ≤ B` (`0 ≤ B`), `primeGap n ≤ 2 * B * √p_n + B ^ 2`. -/
theorem primeGap_le_of_andricaDiff_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hd : andricaDiff n ≤ B) :
    (primeGap n : ℝ) ≤ 2 * B * Real.sqrt (nthPrime n : ℝ) + B ^ 2 := by
  let _ := hB
  have hsqrt_le : Real.sqrt (nthPrime (n + 1) : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) + B := by
    unfold andricaDiff at hd
    linarith
  have hsq_le : (Real.sqrt (nthPrime (n + 1) : ℝ)) ^ 2 ≤ (Real.sqrt (nthPrime n : ℝ) + B) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (nthPrime (n + 1) : ℝ) := Real.sqrt_nonneg _
    nlinarith
  rw [Real.sq_sqrt (Nat.cast_nonneg _), add_sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq_le
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  linarith

/-- **T37c (Sub-`1/2` Smarandache–Andrica Limit from `ψ` `O(√x log⁴ x)` Error)**:
If `|Chebyshev.psi x - x| ≤ C * √x * (log x)^4` (`C ≥ 0`) on `x ≥ 250,000`, then for **every**
real exponent `0 < α < 1 / 2`, `p_{n+1}^α - p_n^α → 0` as `n → ∞`
(using `rpow_sub_rpow_le_of_pos`, `andricaDiff_le_all_n_of_psi_log_pow_four`, `primeGap_le_of_andricaDiff_le`,
and `isLittleO_log_rpow_atTop`). -/
theorem tendsto_smarandacheDiff_zero_of_psi_log_pow_four {C α : ℝ} (hC : 0 ≤ C)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (hpsi : ∀ x : ℝ, 250000 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4) :
    Filter.Tendsto (smarandacheDiff α) Filter.atTop (nhds 0) := by
  have h_nonneg : ∀ n : ℕ, 0 ≤ smarandacheDiff α n := fun n ↦
    sub_nonneg.mpr
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (nthPrime_lt_succ n).le) hα0.le)
  set K : ℝ := 16 * (C + 1)
  have hK_pos : 0 < K := by dsimp [K]; linarith
  set δ₁ : ℝ := 1 / 2 - α
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  set δ₂ : ℝ := 1 - α
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlog_rpow1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (δ₁ / 4)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero
  have hlog_rpow2 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (δ₂ / 8)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero
  have h_term1 :
      Filter.Tendsto
        (fun n : ℕ ↦ 2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4))
        Filter.atTop (nhds 0) := by
    have hpow := (hlog_rpow1.comp hp_atTop).pow 4
    rw [zero_pow (by norm_num)] at hpow
    simpa [mul_zero] using hpow.const_mul (2 * α * K)
  have h_term2 :
      Filter.Tendsto
        (fun n : ℕ ↦ α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8))
        Filter.atTop (nhds 0) := by
    have hpow := (hlog_rpow2.comp hp_atTop).pow 8
    rw [zero_pow (by norm_num)] at hpow
    simpa [mul_zero] using hpow.const_mul (α * K ^ 2)
  have h_upper :
      Filter.Tendsto
        (fun n : ℕ ↦
          2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4) +
            α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8))
        Filter.atTop (nhds 0) := by
    simpa [add_zero] using h_term1.add h_term2
  refine squeeze_zero' (Filter.Eventually.of_forall h_nonneg) ?_ h_upper
  filter_upwards [Filter.eventually_ge_atTop 1000000] with n hn
  have hp_ge : (1000000 : ℝ) ≤ (nthPrime n : ℝ) := by
    have hn_le : 1000000 ≤ nthPrime n :=
      hn.trans (Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n))
    exact_mod_cast hn_le
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by linarith
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ (nthPrime n : ℝ) := by norm_num at *; linarith
  have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (nthPrime n : ℝ) :=
    Real.le_log_of_pow_le (by norm_num) hpow
  have hlog_gt : 4.8 < Real.log (nthPrime n : ℝ) := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlog_sq : 1 ≤ (Real.log (nthPrime n : ℝ)) ^ 2 := by nlinarith
  have hlog_pow4_ge : 1 ≤ (Real.log (nthPrime n : ℝ)) ^ 4 := by
    have hpow4 : (Real.log (nthPrime n : ℝ)) ^ 4 = ((Real.log (nthPrime n : ℝ)) ^ 2) ^ 2 := by ring
    nlinarith
  have hB_ge_one : 1 ≤ K * (Real.log (nthPrime n : ℝ)) ^ 4 := by
    have h16 : 16 ≤ K := by dsimp [K]; linarith
    nlinarith
  have hand : andricaDiff n ≤ K * (Real.log (nthPrime n : ℝ)) ^ 4 :=
    (andricaDiff_le_all_n_of_psi_log_pow_four hC hpsi n).trans_eq (max_eq_right hB_ge_one)
  have hgap : (primeGap n : ℝ) ≤
      2 * (K * (Real.log (nthPrime n : ℝ)) ^ 4) * Real.sqrt (nthPrime n : ℝ) +
        (K * (Real.log (nthPrime n : ℝ)) ^ 4) ^ 2 :=
    primeGap_le_of_andricaDiff_le (by linarith) hand
  have hle : (nthPrime n : ℝ) ≤ (nthPrime (n + 1) : ℝ) :=
    Nat.cast_le.mpr (nthPrime_lt_succ n).le
  have hmvt := rpow_sub_rpow_le_of_pos hp_pos hle hα0 (by linarith)
  have hgap_eq : (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) = (primeGap n : ℝ) := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  have hcoef : 0 ≤ α * (nthPrime n : ℝ) ^ (α - 1) := by positivity
  have hmul :
      α * (nthPrime n : ℝ) ^ (α - 1) * (primeGap n : ℝ) ≤
        α * (nthPrime n : ℝ) ^ (α - 1) *
          (2 * (K * (Real.log (nthPrime n : ℝ)) ^ 4) * Real.sqrt (nthPrime n : ℝ) +
            (K * (Real.log (nthPrime n : ℝ)) ^ 4) ^ 2) :=
    mul_le_mul_of_nonneg_left hgap hcoef
  have hrpow_half :
      (nthPrime n : ℝ) ^ (α - 1) * Real.sqrt (nthPrime n : ℝ) =
        (nthPrime n : ℝ) ^ (α - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    congr 1
    ring
  have hrpow_1 : (nthPrime n : ℝ) ^ (α - 1 / 2) = ((nthPrime n : ℝ) ^ (δ₁ / 4)) ^ (-4 : ℝ) := by
    rw [← Real.rpow_mul hp_pos.le]
    congr 1
    dsimp [δ₁]
    ring
  have hrpow_2 : (nthPrime n : ℝ) ^ (α - 1) = ((nthPrime n : ℝ) ^ (δ₂ / 8)) ^ (-8 : ℝ) := by
    rw [← Real.rpow_mul hp_pos.le]
    congr 1
    dsimp [δ₂]
    ring
  have hterm1_eq :
      2 * α * K * (nthPrime n : ℝ) ^ (α - 1 / 2) * (Real.log (nthPrime n : ℝ)) ^ 4 =
        2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4) := by
    rw [hrpow_1, Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, div_eq_mul_inv]
    ring
  have hterm2_eq :
      α * K ^ 2 * (nthPrime n : ℝ) ^ (α - 1) * (Real.log (nthPrime n : ℝ)) ^ 8 =
        α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8) := by
    rw [hrpow_2, Real.rpow_neg (by positivity), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, div_eq_mul_inv]
    ring
  calc
    smarandacheDiff α n
      = (nthPrime (n + 1) : ℝ) ^ α - (nthPrime n : ℝ) ^ α := rfl
    _ ≤ α * (nthPrime n : ℝ) ^ (α - 1) * ((nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ)) := hmvt
    _ = α * (nthPrime n : ℝ) ^ (α - 1) * (primeGap n : ℝ) := by rw [hgap_eq]
    _ ≤ α * (nthPrime n : ℝ) ^ (α - 1) *
          (2 * (K * (Real.log (nthPrime n : ℝ)) ^ 4) * Real.sqrt (nthPrime n : ℝ) +
            (K * (Real.log (nthPrime n : ℝ)) ^ 4) ^ 2) := hmul
    _ = 2 * α * K * ((nthPrime n : ℝ) ^ (α - 1) * Real.sqrt (nthPrime n : ℝ)) *
            (Real.log (nthPrime n : ℝ)) ^ 4 +
          α * K ^ 2 * (nthPrime n : ℝ) ^ (α - 1) * (Real.log (nthPrime n : ℝ)) ^ 8 := by ring
    _ = 2 * α * K * (nthPrime n : ℝ) ^ (α - 1 / 2) * (Real.log (nthPrime n : ℝ)) ^ 4 +
          α * K ^ 2 * (nthPrime n : ℝ) ^ (α - 1) * (Real.log (nthPrime n : ℝ)) ^ 8 := by
        rw [hrpow_half]
    _ = 2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4) +
          α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8) := by
        rw [hterm1_eq, hterm2_eq]

/-- **T37d (Generalized Andrica `< ε` Eventually for Every `0 < α < 1 / 2`)**:
Under the hypotheses of `tendsto_smarandacheDiff_zero_of_psi_log_pow_four`, for every `0 < α < 1 / 2`
and every `ε > 0` (in particular `ε = 1`), `p_{n+1}^α - p_n^α < ε` holds for all sufficiently large `n`. -/
theorem eventually_smarandacheDiff_lt_of_psi_log_pow_four {C α ε : ℝ} (hC : 0 ≤ C)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hε : 0 < ε)
    (hpsi : ∀ x : ℝ, 250000 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4) :
    ∀ᶠ n : ℕ in Filter.atTop, smarandacheDiff α n < ε := by
  exact (tendsto_smarandacheDiff_zero_of_psi_log_pow_four hC hα0 hαhalf hpsi).eventually
    (gt_mem_nhds hε)

end Andrica
