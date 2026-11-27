import Andrica.Equivalences
import Andrica.Verified
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Task `T15` — Schoenfeld Explicit RH `θ(x)` Error + `100k` Ladder All-`n` Bound (`Track F`)

Prove both theorems below without `sorry`, `axiom`, or `native_decide`, keeping their exact
signatures unchanged. Consult `research/mathlib_kb/07_rh_grh_lfunctions.md` (Section 3) first!
-/

namespace Andrica

/-- **Schoenfeld's (1976) Explicit RH Chebyshev Bound**: Under `RiemannHypothesis`,
for all `x ≥ 599`, `|θ(x) - x| ≤ (1 / (8 * π)) * √x * (log x)^2`. -/
def SchoenfeldThetaBridge : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 599 ≤ x →
    |Chebyshev.theta x - x| ≤ (1 / (8 * Real.pi)) * Real.sqrt x * (Real.log x) ^ 2

/-- **T15a**: Above `nthPrime n ≥ 100,000`, Schoenfeld's explicit RH Chebyshev `θ` bound implies
`andricaDiff n ≤ (1 / 4) * (log p_n)^2` via `Chebyshev.exists_prime_of_theta_lt` at
`y = (√p_n + (1 / 4) * (log p_n)^2)^2`. -/
theorem andricaDiff_le_quarter_log_sq_of_schoenfeld_ge_100k
    (herr : ∀ x : ℝ, 599 ≤ x →
      |Chebyshev.theta x - x| ≤ (1 / (8 * Real.pi)) * Real.sqrt x * (Real.log x) ^ 2)
    {n : ℕ} (hn : 100000 ≤ nthPrime n) :
    andricaDiff n ≤ (1 / 4) * (Real.log (nthPrime n : ℝ)) ^ 2 := by
  set p : ℝ := (nthPrime n : ℝ)
  have hp_ge : (100000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hp_599 : 599 ≤ p := by linarith
  set L : ℝ := (1 / 4) * (Real.log p) ^ 2
  set y : ℝ := (Real.sqrt p + L) ^ 2
  set q4 : ℝ := Real.sqrt (Real.sqrt p)
  have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
  have hq4_sq : q4 ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
  have hq4_pow4 : q4 ^ 4 = p := by
    calc
      q4 ^ 4 = (q4 ^ 2) ^ 2 := by ring
      _ = (Real.sqrt p) ^ 2 := by rw [hq4_sq]
      _ = p := Real.sq_sqrt hp_pos.le
  have hlog_p_eq : Real.log p = 4 * Real.log q4 := by
    rw [← hq4_pow4, Real.log_pow]
    norm_num
  have hlog_q4_lt : Real.log q4 < q4 :=
    (Real.log_le_sub_one_of_pos hq4_pos).trans_lt (by linarith)
  have hlog_p_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlog_p_lt : Real.log p < 4 * q4 := by linarith
  have hlog_p_sq_lt : (Real.log p) ^ 2 < 16 * Real.sqrt p := by
    calc
      (Real.log p) ^ 2 < (4 * q4) ^ 2 := by nlinarith
      _ = 16 * q4 ^ 2 := by ring
      _ = 16 * Real.sqrt p := by rw [hq4_sq]
  have hL_pos : 0 < L := mul_pos (by norm_num) (sq_pos_of_pos hlog_p_pos)
  have hL_lt : L < 4 * Real.sqrt p := by
    dsimp [L]
    linarith
  have hsqrt_p_gt : 316 < Real.sqrt p :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hsqrt_y : Real.sqrt y = Real.sqrt p + L :=
    Real.sqrt_sq (by linarith [Real.sqrt_nonneg p, hL_pos])
  have hsqrt_y_lt_p : Real.sqrt y < p := by
    have h1 : Real.sqrt y < 5 * Real.sqrt p := by linarith
    have h2 : 5 * Real.sqrt p < Real.sqrt p * Real.sqrt p := by nlinarith
    rw [Real.mul_self_sqrt hp_pos.le] at h2
    linarith
  have hy_lt_psq : y < p ^ 2 := by
    have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg y]
  have hp_lt_y : p < y := by
    have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith [Real.sqrt_pos.mpr hp_pos]
  have hy_599 : 599 ≤ y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_y_lt : Real.log y < 2 * Real.log p := by
    calc
      Real.log y < Real.log (p ^ 2) := Real.log_lt_log (by linarith) hy_lt_psq
      _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
  have hlog_y_sq_lt : (Real.log y) ^ 2 < 4 * (Real.log p) ^ 2 := by
    nlinarith
  have hpi : 1 / (8 * Real.pi) < 1 / 24 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.pi_gt_three])
  have herr_p : Chebyshev.theta p - p ≤ (1 / (8 * Real.pi)) * Real.sqrt p * (Real.log p) ^ 2 :=
    (abs_le.mp (herr p hp_599)).2
  have herr_y : -((1 / (8 * Real.pi)) * Real.sqrt y * (Real.log y) ^ 2) ≤ Chebyshev.theta y - y :=
    (abs_le.mp (herr y hy_599)).1
  have hEp : (1 / (8 * Real.pi)) * Real.sqrt p * (Real.log p) ^ 2 <
      (1 / 24) * Real.sqrt p * (Real.log p) ^ 2 := by
    have hpos : 0 < Real.sqrt p * (Real.log p) ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr hp_pos) (sq_pos_of_pos hlog_p_pos)
    nlinarith
  have hEy : (1 / (8 * Real.pi)) * Real.sqrt y * (Real.log y) ^ 2 <
      (4 / 24) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 24) * (Real.log p) ^ 4 := by
    have h1 : (1 / (8 * Real.pi)) * Real.sqrt y * (Real.log y) ^ 2 <
        (1 / 24) * Real.sqrt y * (Real.log y) ^ 2 := by
      have hpos : 0 < Real.sqrt y * (Real.log y) ^ 2 :=
        mul_pos (by linarith [Real.sqrt_pos.mpr hp_pos, hL_pos]) (sq_pos_of_pos hlog_y_pos)
      nlinarith
    have h2 : (1 / 24) * Real.sqrt y * (Real.log y) ^ 2 <
        (1 / 24) * Real.sqrt y * (4 * (Real.log p) ^ 2) := by
      have hpos : 0 < Real.sqrt y := by linarith [Real.sqrt_pos.mpr hp_pos, hL_pos]
      nlinarith
    have h3 : (1 / 24) * Real.sqrt y * (4 * (Real.log p) ^ 2) =
        (4 / 24) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 24) * (Real.log p) ^ 4 := by
      rw [hsqrt_y]
      dsimp [L]
      ring
    linarith
  have hy_sub_p : y - p = (1 / 2) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 16) * (Real.log p) ^ 4 := by
    dsimp [y, L]
    have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
    calc
      (Real.sqrt p + (1 / 4) * (Real.log p) ^ 2) ^ 2 - p
        = (Real.sqrt p) ^ 2 + (1 / 2) * Real.sqrt p * (Real.log p) ^ 2 +
            (1 / 16) * (Real.log p) ^ 4 - p := by ring
      _ = (1 / 2) * Real.sqrt p * (Real.log p) ^ 2 + (1 / 16) * (Real.log p) ^ 4 := by
            rw [hsq]; ring
  have htheta : Chebyshev.theta p < Chebyshev.theta y := by
    have hpos1 : 0 < Real.sqrt p * (Real.log p) ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr hp_pos) (sq_pos_of_pos hlog_p_pos)
    have hpos2 : 0 < (Real.log p) ^ 4 := pow_pos hlog_p_pos 4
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

/-- **T15b**: Combining `RiemannHypothesis` + `SchoenfeldThetaBridge` with our kernel-verified
`andricaAt_of_nthPrime_lt_100000` sparse prime ladder yields an explicit all-`n` (`∀ n : ℕ`,
zero cutoff) upper bound `andricaDiff n ≤ max 1 ((1 / 4) * (log p_n)^2)`. -/
theorem andricaDiff_le_max_one_quarter_log_sq_of_rh
    (hRH : RiemannHypothesis) (hSch : SchoenfeldThetaBridge) (n : ℕ) :
    andricaDiff n ≤ max 1 ((1 / 4) * (Real.log (nthPrime n : ℝ)) ^ 2) := by
  rcases lt_or_ge (nthPrime n) 100000 with hlt | hge
  · exact (andricaAt_of_nthPrime_lt_100000 hlt).le.trans (le_max_left _ _)
  · exact (andricaDiff_le_quarter_log_sq_of_schoenfeld_ge_100k (hSch hRH) hge).trans
      (le_max_right _ _)

end Andrica
