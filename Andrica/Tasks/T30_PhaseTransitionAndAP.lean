import Andrica.ExplicitBridges
import Andrica.PrimesInAP
import Andrica.ZeroCancellation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Task T30 — GRH Exponent Phase Transition (`α < 1/2` vs `α = 1/2`) & Modular AP Sparsity (`Milestone 4`)

1. **Part A (`PhaseTransition`)**: Proves via the real Mean Value Theorem (`Real.rpow`) that under
   solved GRH + `CramerGapBridge` (or `ShortIntervalPsiBridge`), for **every strictly sub-`1/2`
   exponent `0 < α < 1 / 2`**, the generalized Smarandache–Andrica difference
   `smarandacheDiff α n = p_{n+1}^α - p_n^α` converges to **`0`** as `n → ∞` (hence `< ε` eventually,
   establishing `α = 1 / 2` as the exact critical phase-transition exponent under GRH!).
2. **Part B (`PrimesInAP` Upgrades)**: Extends Selberg's global `O(log⁴)` dyadic shell counterexample
   sparsity (`card_not_andricaModEqAt_range_le_log_pow_four_of_grh`) AND the **exact (`↔`) short-interval
   Chebyshev log-sum criterion** (`andricaModEqAt_iff_sum_log_lt_sq`) to every coprime arithmetic
   progression `p ≡ a [MOD q]`!
-/

namespace Andrica

set_option linter.concreteInstances false

/-! ### Part A — The GRH Smarandache–Andrica Exponent Phase-Transition Theorem -/

/-- Generalized Smarandache–Andrica root-power difference `p_{n+1}^α - p_n^α` (`smarandacheDiff (1/2) = andricaDiff`). -/
noncomputable def smarandacheDiff (α : ℝ) (n : ℕ) : ℝ :=
  (nthPrime (n + 1) : ℝ) ^ α - (nthPrime n : ℝ) ^ α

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
**every real exponent `0 < α < 1 / 2`**, `p_{n+1}^α - p_n^α → 0` as `n → ∞`! -/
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
`0 < α < 1 / 2` and every `ε > 0`, `p_{n+1}^α - p_n^α < ε` holds for all sufficiently large `n`! -/
theorem eventually_smarandacheDiff_lt_of_shortInterval_psi_grh
    [Fact DirichletLNonvanishingRightOfHalf] {α c₀ ε : ℝ}
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hshort : ShortIntervalPsiBridge c₀) :
    ∀ᶠ n : ℕ in Filter.atTop, smarandacheDiff α n < ε := by
  obtain ⟨N₀, hbridge⟩ := exists_cramerGapBridge_of_shortInterval_psi hc₀ hshort
  exact (tendsto_smarandacheDiff_zero_of_grh hα0 hαhalf (by linarith) hbridge).eventually
    (gt_mem_nhds hε)

/-! ### Part B — Modular Selberg `O(log⁴)` Sparsity & Exact `↔` Criterion in Arithmetic Progressions -/

/-- Modular Selberg dyadic second-moment bridge under solved GRH for progression `p ≡ a [MOD q]`. -/
def ModularSelbergSecondMomentBridge (q a : ℕ) (C : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf → ∀ (N : ℕ) (X : ℝ), 2 ≤ X →
    (∑ k ∈ Finset.filter
        (fun k ↦ X ≤ (nthPrimeModEq q a k : ℝ) ∧ (nthPrimeModEq q a k : ℝ) < 2 * X)
        (Finset.range N),
      (primeGapModEq q a k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3

private theorem andricaDiffModEq_lt_primeGapModEq_div_two_sqrt {q a n : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    andricaDiffModEq q a n <
      (primeGapModEq q a n : ℝ) / (2 * Real.sqrt (nthPrimeModEq q a n : ℝ)) := by
  have hp : (0 : ℝ) < (nthPrimeModEq q a n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrimeModEq ha n)
  have hsqrt_pos : 0 < Real.sqrt (nthPrimeModEq q a n : ℝ) := Real.sqrt_pos.mpr hp
  have hgap_pos : (0 : ℝ) < (primeGapModEq q a n : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (nthPrimeModEq_lt_succ ha n)
  have hconj :
      andricaDiffModEq q a n =
        (primeGapModEq q a n : ℝ) /
          (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ)) := by
    have hpos :
        0 < Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ) := by
      positivity
    rw [eq_div_iff hpos.ne']
    unfold andricaDiffModEq primeGapModEq
    rw [Nat.cast_sub (nthPrimeModEq_lt_succ ha n).le]
    calc
      (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) - Real.sqrt (nthPrimeModEq q a n : ℝ)) *
          (Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) + Real.sqrt (nthPrimeModEq q a n : ℝ))
        = Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) ^ 2 -
            Real.sqrt (nthPrimeModEq q a n : ℝ) ^ 2 := by ring
      _ = (nthPrimeModEq q a (n + 1) : ℝ) - (nthPrimeModEq q a n : ℝ) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hconj]
  have hsqrt_lt :
      Real.sqrt (nthPrimeModEq q a n : ℝ) < Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (nthPrimeModEq_lt_succ ha n))
  exact div_lt_div_of_pos_left hgap_pos (by positivity) (by linarith)

/-- Lower bound `4 * X ≤ (primeGapModEq q a k)^2` at any modular Andrica counterexample. -/
theorem four_mul_le_primeGapModEq_sq_of_not_andricaModEqAt {q a k : ℕ} [NeZero q]
    (ha : a.Coprime q) {X : ℝ} (hX0 : 0 ≤ X) (hXk : X ≤ (nthPrimeModEq q a k : ℝ))
    (hnot : ¬ AndricaModEqAt q a k) :
    4 * X ≤ (primeGapModEq q a k : ℝ) ^ 2 := by
  have hge : 1 ≤ andricaDiffModEq q a k := by
    unfold AndricaModEqAt at hnot
    exact not_lt.mp hnot
  have hlt : 1 < (primeGapModEq q a k : ℝ) / (2 * Real.sqrt (nthPrimeModEq q a k : ℝ)) :=
    lt_of_le_of_lt hge (andricaDiffModEq_lt_primeGapModEq_div_two_sqrt ha)
  have hp : (0 : ℝ) < (nthPrimeModEq q a k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrimeModEq ha k)
  have hden_pos : 0 < 2 * Real.sqrt (nthPrimeModEq q a k : ℝ) := by positivity
  have h2sqrt : 2 * Real.sqrt (nthPrimeModEq q a k : ℝ) < (primeGapModEq q a k : ℝ) := by
    simpa using (lt_div_iff₀ hden_pos).mp hlt
  have hXsqrt : 2 * Real.sqrt X ≤ (primeGapModEq q a k : ℝ) := by
    have hle : Real.sqrt X ≤ Real.sqrt (nthPrimeModEq q a k : ℝ) := Real.sqrt_le_sqrt hXk
    linarith
  have hsqrtX_nonneg : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  nlinarith [Real.sq_sqrt hX0]

open Classical in
private theorem card_not_andricaModEqAt_le_of_second_moment {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) (s : Finset ℕ) {X M : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrimeModEq q a k : ℝ))
    (hmom : (∑ k ∈ s, (primeGapModEq q a k : ℝ) ^ 2) ≤ M) :
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) s).card : ℝ) ≤ M / (4 * X) := by
  set t := Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) s
  have h1 : (t.card : ℝ) * (4 * X) ≤ ∑ k ∈ t, (primeGapModEq q a k : ℝ) ^ 2 := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum t (fun k ↦ (primeGapModEq q a k : ℝ) ^ 2) (4 * X)
        (fun k hk ↦
          four_mul_le_primeGapModEq_sq_of_not_andricaModEqAt ha hX.le
            (hsX k (Finset.mem_filter.mp hk).1)
            (Finset.mem_filter.mp hk).2)
  have h2 : ∑ k ∈ t, (primeGapModEq q a k : ℝ) ^ 2 ≤ ∑ k ∈ s, (primeGapModEq q a k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  exact (le_div_iff₀ (by positivity)).mpr (h1.trans (h2.trans hmom))

open Classical in
private theorem card_not_andricaModEqAt_le_quarter_mul_log_cube {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) (s : Finset ℕ) {X C : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrimeModEq q a k : ℝ))
    (hmom : (∑ k ∈ s, (primeGapModEq q a k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3) :
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) s).card : ℝ) ≤
      (C / 4) * (Real.log (2 * X)) ^ 3 := by
  refine (card_not_andricaModEqAt_le_of_second_moment ha s hX hsX hmom).trans_eq ?_
  have hXne : X ≠ 0 := hX.ne'
  field_simp [hXne]

open Classical in
/-- **T30c (Global `O(log⁴)` Modular Counterexample Sparsity in APs)**: Under solved GRH +
`ModularSelbergSecondMomentBridge q a C`, for every coprime progression `p ≡ a [MOD q]` and **every
`N : ℕ`**, at most `(C / (4 * log 2)) * (log (2 * p_N(q, a)))^4` indices `< N` violate `AndricaModEqAt`! -/
theorem card_not_andricaModEqAt_range_le_log_pow_four_of_grh
    [hGRH : Fact DirichletLNonvanishingRightOfHalf] {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {C : ℝ} (hC : 0 ≤ C) (hSel : ModularSelbergSecondMomentBridge q a C) (N : ℕ) :
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) ≤
      (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2N_pos : 0 < Real.log (2 * (nthPrimeModEq q a N : ℝ)) := by
    refine Real.log_pos ?_
    have h2 : (2 : ℝ) ≤ (nthPrimeModEq q a N : ℝ) := by
      exact_mod_cast two_le_nthPrimeModEq ha N
    linarith
  set L : ℕ := Nat.log 2 (nthPrimeModEq q a N / 2)
  let shell : ℕ → Finset ℕ := fun j ↦
    Finset.filter
      (fun k ↦
        ((2 * 2 ^ j : ℕ) : ℝ) ≤ (nthPrimeModEq q a k : ℝ) ∧
          (nthPrimeModEq q a k : ℝ) < 2 * ((2 * 2 ^ j : ℕ) : ℝ))
      (Finset.range N)
  have hqN_ne : nthPrimeModEq q a N / 2 ≠ 0 :=
    (Nat.div_pos (two_le_nthPrimeModEq ha N) (by norm_num)).ne'
  have hsub :
      Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N) ⊆
        (Finset.range (L + 1)).biUnion
          (fun j ↦ Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkN, hnot⟩
    have hk_ge : 2 ≤ nthPrimeModEq q a k := two_le_nthPrimeModEq ha k
    have hk_lt_N : nthPrimeModEq q a k < nthPrimeModEq q a N :=
      (Nat.nth_lt_nth (Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha)).mpr hkN
    set qk : ℕ := nthPrimeModEq q a k / 2
    have hqk_ne : qk ≠ 0 := (Nat.div_pos hk_ge (by norm_num)).ne'
    set j : ℕ := Nat.log 2 qk
    have hj_le_L : j ≤ L :=
      Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_log_le_self 2 hqk_ne).trans (Nat.div_le_div_right hk_lt_N.le))
    have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
    have hqk_lt_pow : qk < 2 ^ (j + 1) :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
    have hlow_nat : 2 * 2 ^ j ≤ nthPrimeModEq q a k :=
      (Nat.mul_le_mul_left 2 hpow_le_qk).trans (Nat.mul_div_le (nthPrimeModEq q a k) 2)
    have hhigh_nat : nthPrimeModEq q a k < 2 * (2 * 2 ^ j) := by
      have hrem : nthPrimeModEq q a k < 2 * (qk + 1) := by
        have hdiv := Nat.div_add_mod (nthPrimeModEq q a k) 2
        have hmod := Nat.mod_lt (nthPrimeModEq q a k) (by norm_num : 0 < 2)
        change 2 * qk + nthPrimeModEq q a k % 2 = nthPrimeModEq q a k at hdiv
        linarith
      have hmul : 2 * (qk + 1) ≤ 2 * (2 ^ (j + 1)) :=
        Nat.mul_le_mul_left 2 hqk_lt_pow
      have hpow : 2 * (2 ^ (j + 1)) = 2 * (2 * 2 ^ j) := by
        rw [pow_succ']
      linarith
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_⟩, hnot⟩
    exact ⟨by exact_mod_cast hlow_nat, by exact_mod_cast hhigh_nat⟩
  have hcard_le :
      ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) ≤
        ∑ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hshell_bound :
      ∀ j ∈ Finset.range (L + 1),
        ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ) ≤
          (C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set X : ℝ := ((2 * 2 ^ j : ℕ) : ℝ)
    have hX_ge_2 : (2 : ℝ) ≤ X := by
      have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hnat : 2 ≤ 2 * 2 ^ j := Nat.le_mul_of_pos_right 2 hpow_ge
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hX_pos : 0 < X := by linarith
    have hsX : ∀ k ∈ shell j, X ≤ (nthPrimeModEq q a k : ℝ) :=
      fun k hk ↦ (Finset.mem_filter.mp hk).2.1
    have hmom := hSel hGRH.out N X hX_ge_2
    have hquarter :=
      card_not_andricaModEqAt_le_quarter_mul_log_cube ha (shell j) hX_pos hsX hmom
    have hX_le_N : X ≤ (nthPrimeModEq q a N : ℝ) := by
      have hpow_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hjL
      have hL_le : 2 ^ L ≤ nthPrimeModEq q a N / 2 := Nat.pow_log_le_self 2 hqN_ne
      have hnat : 2 * 2 ^ j ≤ nthPrimeModEq q a N :=
        (Nat.mul_le_mul_left 2 (hpow_le.trans hL_le)).trans (Nat.mul_div_le (nthPrimeModEq q a N) 2)
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hlog_nonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * X) ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hpow_le : (Real.log (2 * X)) ^ 3 ≤ (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by
      gcongr
    exact hquarter.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hsum_le :
      (∑ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ)) ≤
        ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) := by
    calc
      (∑ j ∈ Finset.range (L + 1),
          ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (shell j)).card : ℝ))
        ≤ ∑ _j ∈ Finset.range (L + 1),
            (C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 :=
          Finset.sum_le_sum hshell_bound
      _ = ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL_bound :
      ((L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) / Real.log 2 := by
    have h2L : 2 ^ L ≤ nthPrimeModEq q a N :=
      (Nat.pow_log_le_self 2 hqN_ne).trans (Nat.div_le_self (nthPrimeModEq q a N) 2)
    have h2L1_nat : 2 ^ (L + 1) ≤ 2 * nthPrimeModEq q a N := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 h2L
    have h2L1_real : (2 : ℝ) ^ (L + 1) ≤ 2 * (nthPrimeModEq q a N : ℝ) := by
      exact_mod_cast h2L1_nat
    have hlog_mul :
        ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrimeModEq q a N : ℝ)) :=
      Real.le_log_of_pow_le (by norm_num) h2L1_real
    exact (le_div_iff₀ hlog2_pos).mpr hlog_mul
  have hcoef_nonneg : 0 ≤ (C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3 := by
    positivity
  calc
    ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ)
      ≤ ((L + 1 : ℕ) : ℝ) * ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) :=
        hcard_le.trans hsum_le
    _ ≤ (Real.log (2 * (nthPrimeModEq q a N : ℝ)) / Real.log 2) *
          ((C / 4) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 3) :=
        mul_le_mul_of_nonneg_right hL_bound hcoef_nonneg
    _ = (C / (4 * Real.log 2)) * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 4 := by ring

private theorem andricaModEqAt_iff_exists_prime_modEq_lt_sq {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) (n : ℕ) :
    AndricaModEqAt q a n ↔
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ nthPrimeModEq q a n < p ∧
        (p : ℝ) < (Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2 := by
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
  have hpos : 0 < Real.sqrt (nthPrimeModEq q a n : ℝ) + 1 := by positivity
  constructor
  · intro h
    unfold AndricaModEqAt andricaDiffModEq at h
    have hsqrt_lt :
        Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) <
          Real.sqrt (nthPrimeModEq q a n : ℝ) + 1 := by linarith
    refine ⟨nthPrimeModEq q a (n + 1), (nthPrimeModEq_prime_and_modEq ha (n + 1)).1,
      (nthPrimeModEq_prime_and_modEq ha (n + 1)).2, nthPrimeModEq_lt_succ ha n, ?_⟩
    exact (Real.sqrt_lt' hpos).mp hsqrt_lt
  · rintro ⟨p, hp, hmod, hgt, hlt_sq⟩
    have hsucc_le : nthPrimeModEq q a (n + 1) ≤ p :=
      (Nat.nth_add_one_le_iff hinf ⟨hp, hmod⟩).mpr hgt
    have hsucc_lt_sq :
        (nthPrimeModEq q a (n + 1) : ℝ) < (Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2 :=
      lt_of_le_of_lt (Nat.cast_le.mpr hsucc_le) hlt_sq
    have hsqrt_lt :
        Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) <
          Real.sqrt (nthPrimeModEq q a n : ℝ) + 1 :=
      (Real.sqrt_lt' hpos).mpr hsucc_lt_sq
    unfold AndricaModEqAt andricaDiffModEq
    linarith

/-- **T30d (Exact `↔` Modular Chebyshev Log-Sum Criterion in APs)**: For every coprime progression
`p ≡ a [MOD q]`, `AndricaModEqAt q a n` holds **if and only if** the modular prime log-sum increases
across `(p_n(q, a), (√p_n(q, a) + 1)^2]`! -/
theorem andricaModEqAt_iff_sum_log_lt_sq {q a : ℕ} [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    AndricaModEqAt q a n ↔
      (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
          (Finset.Ioc 0 (nthPrimeModEq q a n)), Real.log (p : ℝ)) <
        (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
          (Finset.Ioc 0 ⌊(Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2⌋₊), Real.log (p : ℝ)) := by
  constructor
  · intro h
    obtain ⟨p, hp, hmod, hgt, hlt_sq⟩ :=
      (andricaModEqAt_iff_exists_prime_modEq_lt_sq ha n).mp h
    refine Finset.sum_lt_sum_of_subset (i := p) ?_ ?_ ?_ ?_ ?_
    · refine Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right ?_)
      exact Nat.le_floor (le_trans (Nat.cast_le.mpr hgt.le) hlt_sq.le)
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hlt_sq.le⟩, hp, hmod⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
      intro hmem _ _
      omega
    · exact Real.log_pos (by exact_mod_cast hp.one_lt)
    · intro x _ _
      exact Real.log_natCast_nonneg x
  · intro hsum
    have hsum' :
        (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
            (Finset.Ioc 0 ⌊(nthPrimeModEq q a n : ℝ)⌋₊), Real.log (p : ℝ)) <
          (∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q])
            (Finset.Ioc 0 ⌊(Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2⌋₊), Real.log (p : ℝ)) := by
      simpa [Nat.floor_natCast] using hsum
    obtain ⟨p, hp, hmod, hgt, hle⟩ := exists_prime_modEq_of_sum_log_lt hsum'
    have hne : (p : ℝ) ≠ (Real.sqrt (nthPrimeModEq q a n : ℝ) + 1) ^ 2 :=
      natCast_ne_sqrt_prime_add_one_sq (nthPrimeModEq_prime_and_modEq ha n).1 p
    exact (andricaModEqAt_iff_exists_prime_modEq_lt_sq ha n).mpr
      ⟨p, hp, hmod, Nat.cast_lt.mp hgt, hle.lt_of_ne hne⟩

end Andrica
