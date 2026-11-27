import Andrica.ExplicitBridges
import Andrica.PrimesInAP
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Track F — GRH Smarandache–Andrica Exponent Phase Transition (`α < 1/2` vs `α = 1/2`, `T30`)

Proves via the real Mean Value Theorem (`Real.rpow`) that under solved GRH + `CramerGapBridge`
(or `ShortIntervalPsiBridge`), for **every strictly sub-`1/2` exponent `0 < α < 1 / 2`**, the
generalized Smarandache–Andrica difference `smarandacheDiff α n = p_{n+1}^α - p_n^α` converges to
`0` as `n → ∞` (hence `< ε` eventually), isolating `α = 1 / 2` as the exact critical exponent
where cancellation beyond triangle-inequality Perron bounds takes over.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Generalized Smarandache–Andrica root-power difference `p_{n+1}^α - p_n^α`
(`smarandacheDiff (1/2) n = andricaDiff n`). -/
noncomputable def smarandacheDiff (α : ℝ) (n : ℕ) : ℝ :=
  (nthPrime (n + 1) : ℝ) ^ α - (nthPrime n : ℝ) ^ α

/-- Specialization at the critical exponent `α = 1 / 2` recovers `andricaDiff n`. -/
theorem smarandacheDiff_half_eq_andricaDiff (n : ℕ) :
    smarandacheDiff (1 / 2) n = andricaDiff n := by
  unfold smarandacheDiff andricaDiff
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

/-- Concave `rpow` Mean Value Theorem inequality: for `0 < a ≤ b` and `0 < α < 1`,
`b ^ α - a ^ α ≤ α * a ^ (α - 1) * (b - a)`. -/
theorem rpow_sub_rpow_le_of_pos {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    b ^ α - a ^ α ≤ α * a ^ (α - 1) * (b - a) := by
  refine (convex_Ici a).image_sub_le_mul_sub_of_deriv_le (f := (· ^ α))
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha.trans_le hx).ne')
    (fun x hx ↦
      (Real.hasDerivAt_rpow_const
        (Or.inl (ha.trans_le (interior_subset hx)).ne')).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [Real.deriv_rpow_const]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha (interior_subset hx) (by linarith)) hα0.le)
    a (Set.mem_Ici.mpr le_rfl) b (Set.mem_Ici.mpr hab) hab

/-- Pointwise Cramér-gap upper bound on `smarandacheDiff α n` (`0 < α < 1`). -/
theorem smarandacheDiff_le_of_cramer_gap {α c : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c)
    (hgap : (primeGap n : ℝ) ≤ c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) :
    smarandacheDiff α n ≤
      α * c * (nthPrime n : ℝ) ^ (α - 1 / 2) * Real.log (nthPrime n : ℝ) := by
  let _ := hc
  have hp : (0 : ℝ) < (nthPrime n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime n)
  have hle : (nthPrime n : ℝ) ≤ (nthPrime (n + 1) : ℝ) :=
    Nat.cast_le.mpr (nthPrime_lt_succ n).le
  have hmvt := rpow_sub_rpow_le_of_pos hp hle hα0 hα1
  have hgap_eq : (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) = (primeGap n : ℝ) := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  have hcoef : 0 ≤ α * (nthPrime n : ℝ) ^ (α - 1) := by positivity
  have hmul :
      α * (nthPrime n : ℝ) ^ (α - 1) * (primeGap n : ℝ) ≤
        α * (nthPrime n : ℝ) ^ (α - 1) *
          (c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) :=
    mul_le_mul_of_nonneg_left hgap hcoef
  have hrpow :
      (nthPrime n : ℝ) ^ (α - 1) * Real.sqrt (nthPrime n : ℝ) =
        (nthPrime n : ℝ) ^ (α - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp]
    congr 1
    ring
  calc
    smarandacheDiff α n
      = (nthPrime (n + 1) : ℝ) ^ α - (nthPrime n : ℝ) ^ α := rfl
    _ ≤ α * (nthPrime n : ℝ) ^ (α - 1) * ((nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ)) := hmvt
    _ = α * (nthPrime n : ℝ) ^ (α - 1) * (primeGap n : ℝ) := by rw [hgap_eq]
    _ ≤ α * (nthPrime n : ℝ) ^ (α - 1) *
          (c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) := hmul
    _ = α * c * ((nthPrime n : ℝ) ^ (α - 1) * Real.sqrt (nthPrime n : ℝ)) *
          Real.log (nthPrime n : ℝ) := by ring
    _ = α * c * (nthPrime n : ℝ) ^ (α - 1 / 2) * Real.log (nthPrime n : ℝ) := by rw [hrpow]

/-- **T30a (GRH Exponent Phase-Transition Theorem)**: Under solved GRH + `CramerGapBridge`, for
**every real exponent `0 < α < 1 / 2`**, `p_{n+1}^α - p_n^α → 0` as `n → ∞`. -/
theorem tendsto_smarandacheDiff_zero_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    {α c : ℝ} {N₀ : ℕ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hc : 0 ≤ c)
    (hbridge : CramerGapBridge c N₀) :
    Filter.Tendsto (smarandacheDiff α) Filter.atTop (nhds 0) := by
  have h_nonneg : ∀ n : ℕ, 0 ≤ smarandacheDiff α n := fun n ↦
    sub_nonneg.mpr
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (nthPrime_lt_succ n).le) hα0.le)
  set δ : ℝ := 1 / 2 - α
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_rpow : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h_upper :
      Filter.Tendsto
        (fun n : ℕ ↦ α * c * (Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ δ))
        Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (hlog_rpow.comp hp_atTop).const_mul (α * c)
  refine squeeze_zero' (Filter.Eventually.of_forall h_nonneg) ?_ h_upper
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  have hgap := hbridge riemannHypothesis n hn
  have hle := smarandacheDiff_le_of_cramer_gap hα0 (by linarith) hc hgap
  have hexp : α - 1 / 2 = -δ := by dsimp [δ]; ring
  have hinv :
      α * c * (nthPrime n : ℝ) ^ (α - 1 / 2) * Real.log (nthPrime n : ℝ) =
        α * c * (Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ δ) := by
    rw [hexp, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    ring
  exact hle.trans_eq hinv

/-- **T30b**: End-to-end corollary from `ShortIntervalPsiBridge` under solved GRH: for every
`0 < α < 1 / 2` and every `ε > 0`, `p_{n+1}^α - p_n^α < ε` holds for all sufficiently large `n`. -/
theorem eventually_smarandacheDiff_lt_of_shortInterval_psi_grh
    [Fact DirichletLNonvanishingRightOfHalf] {α c₀ ε : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hshort : ShortIntervalPsiBridge c₀) :
    ∀ᶠ n : ℕ in Filter.atTop, smarandacheDiff α n < ε := by
  obtain ⟨N₀, hbridge⟩ := exists_cramerGapBridge_of_shortInterval_psi hc₀ hshort
  exact (tendsto_smarandacheDiff_zero_of_grh hα0 hαhalf (by linarith) hbridge).eventually
    (gt_mem_nhds hε)

end Andrica
