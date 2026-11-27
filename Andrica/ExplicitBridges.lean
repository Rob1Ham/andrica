import Andrica.RH
import Andrica.PerronContour
import Andrica.SmoothedPerron
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Track F — Explicit `ψ ↔ θ` Transfer & Perron-to-Andrica Bridge Discharges (`T23`, `F05`)

Connects Perron's natural output function `Chebyshev.psi` (`ψ(x) = ∑_{n ≤ x} Λ(n)`) directly to
`Chebyshev.theta` (`θ(x)`), `SchoenfeldThetaBridge`, `CramerGapBridge`, and all-`n` Andrica bounds
under `[Fact DirichletLNonvanishingRightOfHalf]`:
1. `psi_sub_theta_le_explicit` & `abs_theta_sub_le_of_abs_psi_sub_le`: Explicit unconditional
   prime-power transfer `0 ≤ ψ x - θ x ≤ 3 * (log 4 + 4) * √x` for all `x : ℝ`.
2. `schoenfeldThetaBridge_of_perron_psi`: Discharges `SchoenfeldThetaBridge` (`Andrica/RH.lean`)
   from Schoenfeld's Perron `ψ` bound.
3. `andricaDiff_le_all_n_of_perron_psi_grh`: Proves that **any** truncated GRH Perron `ψ` bound
   `|ψ x - x| ≤ A * √x * (log x)^2` (`0 ≤ A ≤ 4`, `x ≥ 250,000`) + our `250,000` ladder yields an
   explicit **all-`n` (`∀ n : ℕ`, zero cutoff)** bound `andricaDiff n ≤ max 1 (4 * (A + 1) * (log p_n)^2)`!
4. `exists_cramerGapBridge_of_shortInterval_psi` & `eventually_andricaDiff_lt_log_of_shortInterval_psi_grh`:
   Discharges `CramerGapBridge` (`Andrica/RH.lean`) with an explicit closed-form `N₀` from Selberg's
   short-interval Perron `ψ` bound `|ψ(x + h) - ψ x - h| ≤ c₀ * √x * log x` for **any** `c₀ ≥ 0`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T23a**: Explicit unconditional Chebyshev prime-power bound
`ψ x - θ x ≤ 3 * (log 4 + 4) * √x` for every `x : ℝ`. -/
theorem psi_sub_theta_le_explicit (x : ℝ) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by
  rcases le_total x 1 with h | h
  · rw [Chebyshev.theta_eq_zero_of_le_one h, Chebyshev.psi_eq_zero_of_le_one h, sub_self]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  · have hbound (n : ℕ) (hn : 2 ≤ n) :
        Chebyshev.psi (x ^ (1 / (n : ℝ))) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      grw [Chebyshev.psi_le_const_mul_self (by positivity), Real.sqrt_eq_rpow x]
      gcongr
      norm_cast
    linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,
      hbound 2 (le_refl _), hbound 3 (by simp), hbound 5 (by simp)]

/-- **T23b**: Any Perron error bound `|ψ x - x| ≤ E` transfers to `θ` with explicit `O(√x)` cost
`3 * (log 4 + 4) * √x`. -/
theorem abs_theta_sub_le_of_abs_psi_sub_le {x E : ℝ}
    (hpsi : |Chebyshev.psi x - x| ≤ E) :
    |Chebyshev.theta x - x| ≤ E + 3 * (Real.log 4 + 4) * Real.sqrt x := by
  have h1 := abs_le.mp hpsi
  have h2 := Chebyshev.theta_le_psi x
  have h3 := psi_sub_theta_le_explicit x
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcost : 0 ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **T23c**: Discharges `SchoenfeldThetaBridge` (`Andrica/RH.lean`) directly from Schoenfeld's
sharpened Perron `ψ` error bound on `x ≥ 599`. -/
theorem schoenfeldThetaBridge_of_perron_psi
    (hpsi : RiemannHypothesis → ∀ x : ℝ, 599 ≤ x →
      |Chebyshev.psi x - x| ≤
        (1 / (8 * Real.pi)) * Real.sqrt x * (Real.log x) ^ 2 -
          3 * (Real.log 4 + 4) * Real.sqrt x) :
    SchoenfeldThetaBridge := by
  intro hRH x hx
  linarith [abs_theta_sub_le_of_abs_psi_sub_le (hpsi hRH x hx)]

/-- General GRH Perron `ψ` error predicate with arbitrary constant `A` above `250,000`. -/
def PerronPsiLogSqBound (A : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf → ∀ x : ℝ, 250000 ≤ x →
    |Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2

private lemma three_mul_log_four_add_four_le_eighteen :
    3 * (Real.log 4 + 4) ≤ 18 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Helper: Above `x ≥ 250,000`, `3 * (log 4 + 4) ≤ (log x)^2`, so `|ψ x - x| ≤ A * √x * (log x)^2`
implies `|θ x - x| ≤ (A + 1) * √x * (log x)^2`. -/
theorem abs_theta_sub_le_add_one_of_perron_psi {A x : ℝ} (hx : 250000 ≤ x)
    (hpsi : |Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2) :
    |Chebyshev.theta x - x| ≤ (A + 1) * Real.sqrt x * (Real.log x) ^ 2 := by
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
  have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
    Real.le_log_of_pow_le (by norm_num) hpow
  have hlog_gt : 4.8 < Real.log x := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlog_sq : 18 ≤ (Real.log x) ^ 2 := by nlinarith
  have hconst : 3 * (Real.log 4 + 4) ≤ (Real.log x) ^ 2 :=
    three_mul_log_four_add_four_le_eighteen.trans hlog_sq
  have hmul : 3 * (Real.log 4 + 4) * Real.sqrt x ≤ Real.sqrt x * (Real.log x) ^ 2 := by
    have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have habs := abs_theta_sub_le_of_abs_psi_sub_le hpsi
  linarith

/-- **T23d (General Perron-to-Andrica All-`n` Logarithmic Bound)**: Under solved GRH, **any**
Perron `ψ` bound `PerronPsiLogSqBound A` (`0 ≤ A ≤ 4`) combined with our verified `250,000` ladder
yields `andricaDiff n ≤ max 1 (4 * (A + 1) * (log p_n)^2)` for **every `n : ℕ`**! -/
theorem andricaDiff_le_all_n_of_perron_psi_grh [hGRH : Fact DirichletLNonvanishingRightOfHalf]
    {A : ℝ} (hA0 : 0 ≤ A) (hA4 : A ≤ 4) (hPerron : PerronPsiLogSqBound A) (n : ℕ) :
    andricaDiff n ≤ max 1 (4 * (A + 1) * (Real.log (nthPrime n : ℝ)) ^ 2) := by
  rcases lt_or_ge (nthPrime n) 250000 with hlt | hge
  · exact (andricaAt_of_nthPrime_lt_250000 hlt).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    set p : ℝ := (nthPrime n : ℝ)
    have hp_ge : (250000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hge
    have hp_pos : 0 < p := by linarith
    set K : ℝ := 4 * (A + 1)
    have hK_pos : 0 < K := by dsimp [K]; linarith
    have hK_le : K ≤ 20 := by dsimp [K]; linarith
    set L : ℝ := K * (Real.log p) ^ 2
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
    have hL_pos : 0 < L := mul_pos hK_pos (sq_pos_of_pos hlog_p_pos)
    have hL_lt : L < 320 * Real.sqrt p := by
      dsimp [L]
      nlinarith
    have hsqrt_p_ge : 500 ≤ Real.sqrt p := by
      have h500 : (500 : ℝ) ^ 2 ≤ p := by linarith
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt h500
    have hsqrt_y : Real.sqrt y = Real.sqrt p + L :=
      Real.sqrt_sq (by linarith [Real.sqrt_nonneg p, hL_pos])
    have hsqrt_y_lt_p : Real.sqrt y < p := by
      have h1 : Real.sqrt y < 321 * Real.sqrt p := by linarith
      have h2 : 321 * Real.sqrt p < Real.sqrt p * Real.sqrt p := by nlinarith
      rw [Real.mul_self_sqrt hp_pos.le] at h2
      linarith
    have hy_lt_psq : y < p ^ 2 := by
      have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg y]
    have hp_lt_y : p < y := by
      have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
      nlinarith [Real.sqrt_pos.mpr hp_pos]
    have hy_ge : 250000 ≤ y := by linarith
    have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hlog_y_lt : Real.log y < 2 * Real.log p := by
      calc
        Real.log y < Real.log (p ^ 2) := Real.log_lt_log (by linarith) hy_lt_psq
        _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
    have hlog_y_sq_lt : (Real.log y) ^ 2 < 4 * (Real.log p) ^ 2 := by nlinarith
    have herr : ∀ x : ℝ, 250000 ≤ x →
        |Chebyshev.theta x - x| ≤ (A + 1) * Real.sqrt x * (Real.log x) ^ 2 :=
      fun x hx ↦ abs_theta_sub_le_add_one_of_perron_psi hx (hPerron hGRH.out x hx)
    have herr_p : Chebyshev.theta p - p ≤ (A + 1) * Real.sqrt p * (Real.log p) ^ 2 :=
      (abs_le.mp (herr p hp_ge)).2
    have herr_y : -((A + 1) * Real.sqrt y * (Real.log y) ^ 2) ≤ Chebyshev.theta y - y :=
      (abs_le.mp (herr y hy_ge)).1
    have hEy : (A + 1) * Real.sqrt y * (Real.log y) ^ 2 <
        4 * (A + 1) * Real.sqrt p * (Real.log p) ^ 2 + 4 * (A + 1) * K * (Real.log p) ^ 4 := by
      have hA1_pos : 0 < A + 1 := by linarith
      have hsqrt_y_pos : 0 < Real.sqrt y := by linarith [Real.sqrt_pos.mpr hp_pos, hL_pos]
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
      have hA1_pos : 0 < A + 1 := by linarith
      have hpos1 : 0 < (A + 1) * Real.sqrt p * (Real.log p) ^ 2 := by positivity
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

/-- Selberg's (1943) short-interval Perron `ψ` error predicate under `RiemannHypothesis`. -/
def ShortIntervalPsiBridge (c₀ : ℝ) : Prop :=
  RiemannHypothesis → ∀ x h : ℝ, 250000 ≤ x → 0 < h → h ≤ x →
    |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ c₀ * Real.sqrt x * Real.log x

/-- **T23e (Discharging `CramerGapBridge` from Short-Interval Perron `ψ`)**: For **every** `c₀ ≥ 0`,
`ShortIntervalPsiBridge c₀` implies `∃ N₀ : ℕ, CramerGapBridge (c₀ + 2) N₀`. -/
theorem exists_cramerGapBridge_of_shortInterval_psi {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hshort : ShortIntervalPsiBridge c₀) :
    ∃ N₀ : ℕ, CramerGapBridge (c₀ + 2) N₀ := by
  refine ⟨max (2 ^ 27) (Nat.ceil ((4 * (c₀ + 2)) ^ 4) + 250000), fun hRH n hn ↦ ?_⟩
  set p : ℝ := (nthPrime n : ℝ)
  have hn_ge_p : (n : ℝ) ≤ p := by
    dsimp [p]
    exact_mod_cast Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)
  have h250k : 250000 ≤ p := by
    have h1 : 250000 ≤ max (2 ^ 27) (Nat.ceil ((4 * (c₀ + 2)) ^ 4) + 250000) :=
      le_trans (Nat.le_add_left _ _) (le_max_right _ _)
    have h2 : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
    linarith
  have hp_pos : 0 < p := by linarith
  have h2pow27 : (2 : ℝ) ^ (27 : ℕ) ≤ p := by
    have h1 : 2 ^ 27 ≤ max (2 ^ 27) (Nat.ceil ((4 * (c₀ + 2)) ^ 4) + 250000) := le_max_left _ _
    have h2 : ((2 : ℝ) ^ (27 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
    linarith
  have hlog27 : ((27 : ℕ) : ℝ) * Real.log 2 ≤ Real.log p :=
    Real.le_log_of_pow_le (by norm_num) h2pow27
  have hlog_gt_18 : 18 < Real.log p := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog27
    linarith
  have hlog_pos : 0 < Real.log p := by linarith
  have hceil_le : (4 * (c₀ + 2)) ^ 4 ≤ p := by
    have h1 : Nat.ceil ((4 * (c₀ + 2)) ^ 4) ≤
        max (2 ^ 27) (Nat.ceil ((4 * (c₀ + 2)) ^ 4) + 250000) :=
      le_trans (Nat.le_add_right _ _) (le_max_right _ _)
    have h2 : (Nat.ceil ((4 * (c₀ + 2)) ^ 4) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
    exact (Nat.le_ceil _).trans (h2.trans hn_ge_p)
  set q4 : ℝ := Real.sqrt (Real.sqrt p)
  have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
  have hq4_sq : q4 ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
  have hq4_pow4 : q4 ^ 4 = p := by
    calc
      q4 ^ 4 = (q4 ^ 2) ^ 2 := by ring
      _ = (Real.sqrt p) ^ 2 := by rw [hq4_sq]
      _ = p := Real.sq_sqrt hp_pos.le
  have h4c_le_q4 : 4 * (c₀ + 2) ≤ q4 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq4_pos.le ?_
    simpa [hq4_pow4] using hceil_le
  have hlog_p_lt : Real.log p < 4 * q4 := by
    have hlog_p_eq : Real.log p = 4 * Real.log q4 := by
      rw [← hq4_pow4, Real.log_pow]
      norm_num
    have hlog_q4_lt : Real.log q4 < q4 :=
      (Real.log_le_sub_one_of_pos hq4_pos).trans_lt (by linarith)
    linarith
  set h : ℝ := (c₀ + 2) * Real.sqrt p * Real.log p
  have hh_pos : 0 < h := by
    dsimp [h]
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    positivity
  have hh_le_p : h ≤ p := by
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hc2_pos : 0 < c₀ + 2 := by linarith
    have h1 : (c₀ + 2) * Real.log p < (c₀ + 2) * (4 * q4) :=
      mul_lt_mul_of_pos_left hlog_p_lt hc2_pos
    have h2 : (c₀ + 2) * (4 * q4) ≤ q4 * q4 := by
      calc
        (c₀ + 2) * (4 * q4) = 4 * (c₀ + 2) * q4 := by ring
        _ ≤ q4 * q4 := mul_le_mul_of_nonneg_right h4c_le_q4 hq4_pos.le
    have h3 : (c₀ + 2) * Real.log p < Real.sqrt p := by
      linarith [hq4_sq]
    have h4 : h < Real.sqrt p * Real.sqrt p := by
      calc
        h = Real.sqrt p * ((c₀ + 2) * Real.log p) := by dsimp [h]; ring
        _ < Real.sqrt p * Real.sqrt p := mul_lt_mul_of_pos_left h3 hsqrt_pos
    rw [Real.mul_self_sqrt hp_pos.le] at h4
    exact h4.le
  have hpsi_short : -(c₀ * Real.sqrt p * Real.log p) ≤
      Chebyshev.psi (p + h) - Chebyshev.psi p - h :=
    (abs_le.mp (hshort hRH p h h250k hh_pos hh_le_p)).1
  have hpsi_diff : 2 * Real.sqrt p * Real.log p ≤ Chebyshev.psi (p + h) - Chebyshev.psi p := by
    dsimp [h] at hpsi_short
    linarith
  have htheta_le : Chebyshev.theta p ≤ Chebyshev.psi p := Chebyshev.theta_le_psi p
  have hpsi_sub_theta : Chebyshev.psi (p + h) - Chebyshev.theta (p + h) ≤
      3 * (Real.log 4 + 4) * Real.sqrt (p + h) :=
    psi_sub_theta_le_explicit (p + h)
  have hsqrt_ph : Real.sqrt (p + h) ≤ 2 * Real.sqrt p := by
    have hle4p : p + h ≤ 2 ^ 2 * p := by linarith
    have hsq4p : Real.sqrt (2 ^ 2 * p) = 2 * Real.sqrt p := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt hle4p).trans_eq hsq4p
  have hcost_lt : 3 * (Real.log 4 + 4) * Real.sqrt (p + h) < 2 * Real.sqrt p * Real.log p := by
    have hsqrt_ph_nonneg : 0 ≤ Real.sqrt (p + h) := Real.sqrt_nonneg (p + h)
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have h1 : 3 * (Real.log 4 + 4) * Real.sqrt (p + h) ≤ 18 * Real.sqrt (p + h) :=
      mul_le_mul_of_nonneg_right three_mul_log_four_add_four_le_eighteen hsqrt_ph_nonneg
    have h2 : 18 * Real.sqrt (p + h) ≤ 36 * Real.sqrt p := by linarith
    have h3 : 36 * Real.sqrt p < 2 * Real.sqrt p * Real.log p := by
      calc
        36 * Real.sqrt p = 2 * Real.sqrt p * 18 := by ring
        _ < 2 * Real.sqrt p * Real.log p :=
          mul_lt_mul_of_pos_left hlog_gt_18 (by positivity)
    linarith
  have htheta : Chebyshev.theta p < Chebyshev.theta (p + h) := by linarith
  obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
  have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
  have hsucc_le_ph : (nthPrime (n + 1) : ℝ) ≤ p + h :=
    (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - p := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  linarith

/-- **T23f (End-to-End Short-Interval Perron `ψ` → Logarithmic Andrica Bound under Solved GRH)**:
Composing `exists_cramerGapBridge_of_shortInterval_psi` with `andricaDiff_lt_log_of_grh` yields
`∀ᶠ n in atTop, andricaDiff n < ((c₀ + 2) / 2) * log p_n` for every `c₀ ≥ 0`. -/
theorem eventually_andricaDiff_lt_log_of_shortInterval_psi_grh
    [Fact DirichletLNonvanishingRightOfHalf] {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hshort : ShortIntervalPsiBridge c₀) :
    ∀ᶠ n : ℕ in Filter.atTop,
      andricaDiff n < ((c₀ + 2) / 2) * Real.log (nthPrime n : ℝ) := by
  obtain ⟨N₀, hbridge⟩ := exists_cramerGapBridge_of_shortInterval_psi hc₀ hshort
  exact (Filter.eventually_ge_atTop N₀).mono fun n hn ↦ andricaDiff_lt_log_of_grh hbridge hn

/-- **T28g (Discharging `PerronPsiLogSqBound` from Smoothed Difference Bounds)**: If for every
`x ≥ 250,000` there exists a smoothing width `0 < h ≤ 2 * √x * (log x)^2` such that both forward and
backward `h`-differences of `psiOne y - y^2 / 2` are bounded by `(A - 1) * h * √x * (log x)^2`, then
`PerronPsiLogSqBound A` holds! -/
theorem perronPsiLogSqBound_of_smoothed_diff {A : ℝ}
    (hdiff : DirichletLNonvanishingRightOfHalf → ∀ x : ℝ, 250000 ≤ x →
      ∃ h : ℝ, 0 < h ∧ h ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 ∧
        |(psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)| ≤
          (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 ∧
        |(psiOne x - x ^ 2 / 2) - (psiOne (x - h) - (x - h) ^ 2 / 2)| ≤
          (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2) :
    PerronPsiLogSqBound A := by
  intro hGRH x hx
  obtain ⟨h, hh0, hh_le, hfwd_abs, hbwd_abs⟩ := hdiff hGRH x hx
  have hfwd_bound := (abs_le.mp hfwd_abs).2
  have hbwd_bound := (abs_le.mp hbwd_abs).1
  have hfwd := psi_le_psiOne_forward_diff x hh0
  have hbwd := psiOne_backward_diff_le_psi x hh0
  have hh_half : h / 2 ≤ Real.sqrt x * (Real.log x) ^ 2 := by linarith
  have h_upper : Chebyshev.psi x - x ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : (psiOne (x + h) - psiOne x) / h - x =
        h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      field_simp [hh0.ne']
      ring
    have h2 : ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        (A - 1) * Real.sqrt x * (Real.log x) ^ 2 := by
      rw [div_le_iff₀ hh0]
      linarith
    linarith
  have h_lower : x - Chebyshev.psi x ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : x - (psiOne x - psiOne (x - h)) / h =
        h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      field_simp [hh0.ne']
      ring
    have h2 : ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        (A - 1) * Real.sqrt x * (Real.log x) ^ 2 := by
      rw [div_le_iff₀ hh0]
      linarith
    linarith
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

/-- **T28h (End-to-End Smoothed Perron → All-`n` Logarithmic Andrica Bound)**: Composes
`perronPsiLogSqBound_of_smoothed_diff` with `andricaDiff_le_all_n_of_perron_psi_grh` under solved GRH. -/
theorem andricaDiff_le_all_n_of_smoothed_diff_grh [Fact DirichletLNonvanishingRightOfHalf]
    {A : ℝ} (hA0 : 0 ≤ A) (hA4 : A ≤ 4)
    (hdiff : DirichletLNonvanishingRightOfHalf → ∀ x : ℝ, 250000 ≤ x →
      ∃ h : ℝ, 0 < h ∧ h ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 ∧
        |(psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)| ≤
          (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 ∧
        |(psiOne x - x ^ 2 / 2) - (psiOne (x - h) - (x - h) ^ 2 / 2)| ≤
          (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2)
    (n : ℕ) :
    andricaDiff n ≤ max 1 (4 * (A + 1) * (Real.log (nthPrime n : ℝ)) ^ 2) :=
  andricaDiff_le_all_n_of_perron_psi_grh hA0 hA4 (perronPsiLogSqBound_of_smoothed_diff hdiff) n

end Andrica
