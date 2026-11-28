import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Task `A2_01e1` — Closed-Form Elementary Rosser–Iwaniec Linear-Sieve Barrier Functions (`CHAMP-1B`)

Isolated Neon proof task (`Andrica/Tasks/A2_01e1_LinearSieveBarriers.lean`).
Pure Mathlib real analysis (zero `Andrica` imports!). Provides the 100%-elementary closed-form
3-piece upper barrier `riPhiUpper` and 2-piece lower barrier `riPhiLower` verified in
`research/scratch/wave45_a2_01e_barrier.py` (`CHAMP-1B`: symmetric `c₄ = 1/40`, `λ = 23/10`,
using the 1-line `[3, 4]` rational-log antiderivative `Q_R4`).

Establishes:
1. `riM_and_riDeltaL_bounds`: `3.58 ≤ riM ≤ 3.60`, `0.044 ≤ riDeltaL ≤ 0.047`,
   `riDeltaL / riM ≤ 13 / 1000`, and `1 / 3 ≤ riPhiLower (9 / 4)`.
2. `riPhi_continuous_mono_and_range`: continuity on `[1, ∞)` / `[2, ∞)`, `AntitoneOn riPhiUpper [1, ∞)`,
   `MonotoneOn riPhiLower [2, ∞)`, `1 ≤ riPhiUpper s`, and `riPhiLower s ≤ 1`.
3. `riPhi_integral_inequalities`: exact integral Buchstab differential inequalities:
   - `∀ 3 ≤ a ≤ b, b * riPhiUpper b - a * riPhiUpper a ≤ ∫ t in a..b, riPhiLower (t - 1)`
   - `∀ 2 ≤ a ≤ b, ∫ t in a..b, riPhiUpper (t - 1) ≤ b * riPhiLower b - a * riPhiLower a`
   *(Proved by splitting `[a, b]` at the knots `3, 4, 5` and applying FTC + monotonicity:
   - On `[2, 4]` lower: exact equality `(s * riPhiLower s)' = riM / (s - 1) = riPhiUpper (s - 1)`.
   - On `[3, 4]` upper: `riQ4'(x) = 2x/(2+x)^2 + (3/14) x^3/(2+x)^3 ≤ log(1+x)/(2+x)` because
     `d/dx [log(1+x) - 2x/(2+x) - (3/14) x^3/(2+x)^2] = x^2 (1 - x) (10 + 3x) / (14 (1+x)(2+x)^3) ≥ 0`!
   - On `[4, 5]`: both sides are monotone (`(s Φ⁺)'` increasing & `Φ⁻(s-1)` increasing; `(s Φ⁻)'`
     decreasing & `Φ⁺(s-1)` decreasing) with margins `≥ +7.8e-4` and `≥ +1.3e-3`, so a finite
     rational partition (e.g. 16 or 32 subintervals on `[4, 5]`) + rational `log`/`exp` bounds
     closes `[4, 5]` cleanly!
   - On `[5, ∞)`: `(23/10 * s - 1) ≥ 21/2 > exp(23/10)` since `exp(23/10) < 10 < 10.5`!)*

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- 4-term elementary antiderivative `Q_R4(x)` of `2x/(2+x)^2 + (3/14) x^3/(2+x)^3` on `[0, 1]`. -/
noncomputable def riQ4 (x : ℝ) : ℝ :=
  (5 / 7 : ℝ) * Real.log ((2 + x) / 2) + (3 / 14 : ℝ) * x +
    (10 / 7 : ℝ) / (2 + x) + (6 / 7 : ℝ) / (2 + x) ^ 2 - 13 / 14

/-- Exact barrier scale `M` (`≈ 3.5913`) solving continuity at `s = 4` for `c₄ = 1/40`. -/
noncomputable def riM : ℝ :=
  (4 * (1 + 1 / 40 : ℝ) - 4 * Real.log (3 / 2) * (1 - 1 / 40 : ℝ)) /
    ((1 + ((5 / 7 : ℝ) * Real.log (3 / 2) - 1 / 7)) - Real.log (3 / 2) * Real.log 3)

/-- Exact lower-barrier offset `δ_L` (`≈ 0.0455`) solving continuity at `s = 4` for `c₄ = 1/40`. -/
noncomputable def riDeltaL : ℝ :=
  riM * Real.log 3 - 4 * (1 - 1 / 40 : ℝ)

/-- 3-piece elementary upper barrier `Φ⁺(s)` for the Rosser–Iwaniec linear sieve (`s ≥ 1`). -/
noncomputable def riPhiUpper (s : ℝ) : ℝ :=
  if s ≤ 3 then
    riM / s
  else if s ≤ 4 then
    (riM * (1 + riQ4 (s - 3)) - riDeltaL * Real.log ((s - 1) / 2)) / s
  else
    1 + (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4))

/-- 2-piece elementary lower barrier `Φ⁻(s)` for the Rosser–Iwaniec linear sieve (`s ≥ 2`). -/
noncomputable def riPhiLower (s : ℝ) : ℝ :=
  if s ≤ 4 then
    (riM * Real.log (s - 1) - riDeltaL) / s
  else
    1 - (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4))

/-! ### Section 1: Elementary `log` and `exp` Rational Bounds & `riM` / `riDeltaL` -/

private lemma log_three_halves_bounds :
    (0.4054651077 : ℝ) < Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) < (0.4054651085 : ℝ) := by
  have hlog : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  rw [hlog]
  constructor <;> linarith

private lemma log_five_fourths_bounds :
    (0.2231435507 : ℝ) < Real.log (5 / 4 : ℝ) ∧ Real.log (5 / 4 : ℝ) < (0.2231435520 : ℝ) := by
  have hlog : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  rw [hlog]
  constructor <;> linarith

private lemma riM_den_pos :
    (0.7012 : ℝ) <
      (1 + ((5 / 7 : ℝ) * Real.log (3 / 2) - 1 / 7)) - Real.log (3 / 2) * Real.log 3 ∧
    (1 + ((5 / 7 : ℝ) * Real.log (3 / 2) - 1 / 7)) - Real.log (3 / 2) * Real.log 3 <
      (0.7014 : ℝ) := by
  obtain ⟨h32_lo, h32_hi⟩ := log_three_halves_bounds
  have h3_lo := Real.log_three_gt_d9
  have h3_hi := Real.log_three_lt_d9
  constructor <;> nlinarith

private lemma riM_tight_bounds :
    (359139 / 100000 : ℝ) ≤ riM ∧ riM ≤ (359140 / 100000 : ℝ) := by
  unfold riM
  obtain ⟨h32_lo, h32_hi⟩ := log_three_halves_bounds
  have h3_lo := Real.log_three_gt_d9
  have h3_hi := Real.log_three_lt_d9
  obtain ⟨hden_lo, _⟩ := riM_den_pos
  have hden_pos :
      0 < (1 + ((5 / 7 : ℝ) * Real.log (3 / 2) - 1 / 7)) - Real.log (3 / 2) * Real.log 3 := by
    linarith
  have hprod_lo : (0.4054651077 : ℝ) * 1.0986122885 ≤ Real.log (3 / 2) * Real.log 3 := by
    nlinarith
  have hprod_hi : Real.log (3 / 2) * Real.log 3 ≤ (0.4054651085 : ℝ) * 1.0986122888 := by
    nlinarith
  constructor
  · rw [le_div_iff₀ hden_pos]
    nlinarith
  · rw [div_le_iff₀ hden_pos]
    nlinarith

private lemma riDeltaL_tight_bounds :
    (4554 / 100000 : ℝ) ≤ riDeltaL ∧ riDeltaL ≤ (4556 / 100000 : ℝ) := by
  unfold riDeltaL
  obtain ⟨hM_lo, hM_hi⟩ := riM_tight_bounds
  have h3_lo := Real.log_three_gt_d9
  have h3_hi := Real.log_three_lt_d9
  constructor <;> nlinarith

private lemma exp_23_div_10_lt : Real.exp (23 / 10 : ℝ) < (21 / 2 : ℝ) := by
  have hexp_split : Real.exp (23 / 10 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (3 / 10 : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    norm_num
  have h310 : Real.exp (3 / 10 : ℝ) ≤ 135 / 100 := by
    have hb := Real.exp_bound' (x := (3 / 10 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    have hsum :
        (∑ m ∈ Finset.range 4, (3 / 10 : ℝ) ^ m / m.factorial) +
            (3 / 10 : ℝ) ^ 4 * (4 + 1) / (Nat.factorial 4 * 4) ≤ 135 / 100 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact hb.trans hsum
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_nonneg : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  rw [hexp_split]
  nlinarith

/-- **A2_01e1.1 (Numerical Bounds on `riM`, `riDeltaL`, and `riPhiLower (9/4)`)**:
Certifies `3.58 ≤ riM ≤ 3.60`, `0.044 ≤ riDeltaL ≤ 0.047`, `riDeltaL / riM ≤ 13/1000`,
and `1/3 ≤ riPhiLower (9/4)` (sufficient for `P₄`, `P₃`, and `P₂` with wide margin). -/
theorem riM_and_riDeltaL_bounds :
    (358 / 100 : ℝ) ≤ riM ∧ riM ≤ (360 / 100 : ℝ) ∧
    (44 / 1000 : ℝ) ≤ riDeltaL ∧ riDeltaL ≤ (47 / 1000 : ℝ) ∧
    riDeltaL / riM ≤ (13 / 1000 : ℝ) ∧
    (1 / 3 : ℝ) ≤ riPhiLower (9 / 4) := by
  obtain ⟨hM_lo, hM_hi⟩ := riM_tight_bounds
  obtain ⟨hdL_lo, hdL_hi⟩ := riDeltaL_tight_bounds
  obtain ⟨h54_lo, _⟩ := log_five_fourths_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · unfold riPhiLower
    split_ifs with h
    · have harg : (9 / 4 : ℝ) - 1 = 5 / 4 := by norm_num
      rw [harg, le_div_iff₀ (by norm_num)]
      nlinarith
    · exfalso; exact h (by norm_num)

/-! ### Section 2: Parametric `exp (-t)` and `log (1 + t)` Taylor Bounds -/

private noncomputable def expNegPoly (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040

private lemma exp_neg_bounds_of_nonneg_le_four {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4) :
    (max 0 (expNegPoly (-t / 4) - (t / 4) ^ 8 * (9 / 322560))) ^ 4 ≤ Real.exp (-t) ∧
    Real.exp (-t) ≤ (expNegPoly (-t / 4) + (t / 4) ^ 8 * (9 / 322560)) ^ 4 := by
  have hy_abs : |(-t / 4)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hb := Real.exp_bound hy_abs (n := 8) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 8, (-t / 4) ^ m / m.factorial) = expNegPoly (-t / 4) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      expNegPoly]
    ring
  have hb' : |Real.exp (-t / 4) - expNegPoly (-t / 4)| ≤ (t / 4) ^ 8 * (9 / 322560) := by
    rw [← hsum]
    refine hb.trans_eq ?_
    rw [abs_div, abs_neg, abs_of_nonneg ht0, abs_of_nonneg (by norm_num)]
    norm_num [Nat.factorial]
  have hle_hi : Real.exp (-t / 4) ≤ expNegPoly (-t / 4) + (t / 4) ^ 8 * (9 / 322560) := by
    linarith [(abs_sub_le_iff.mp hb').1]
  have hlo_le : expNegPoly (-t / 4) - (t / 4) ^ 8 * (9 / 322560) ≤ Real.exp (-t / 4) := by
    linarith [(abs_sub_le_iff.mp hb').2]
  have hmax_le : max 0 (expNegPoly (-t / 4) - (t / 4) ^ 8 * (9 / 322560)) ≤ Real.exp (-t / 4) :=
    max_le (Real.exp_pos _).le hlo_le
  have hexp_pow : Real.exp (-t) = (Real.exp (-t / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_pow]
  constructor
  · exact pow_le_pow_left₀ (le_max_left _ _) hmax_le 4
  · exact pow_le_pow_left₀ (Real.exp_pos _).le hle_hi 4

private noncomputable def logOneAddPoly (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)

private lemma log_one_add_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    let u := t / (2 + t)
    logOneAddPoly u - 2 * u ^ 9 / (1 - u) ≤ Real.log (1 + t) ∧
    Real.log (1 + t) ≤ logOneAddPoly u + 2 * u ^ 9 / (1 - u) := by
  intro u
  have hu_nonneg : 0 ≤ u := div_nonneg ht0 (by linarith)
  have hu_le : u ≤ 1 / 5 := by
    dsimp [u]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hu_lt : |u| < 1 := by
    rw [abs_of_nonneg hu_nonneg]
    linarith
  have hneg_u_lt : |(-u)| < 1 := by rwa [abs_neg]
  have hb1 := Real.abs_log_sub_add_sum_range_le hneg_u_lt 8
  have hb2 := Real.abs_log_sub_add_sum_range_le hu_lt 8
  have h1mu : 1 - u = 2 / (2 + t) := by
    dsimp [u]
    field_simp
    ring
  have h1pu : 1 + u = 2 * (1 + t) / (2 + t) := by
    dsimp [u]
    field_simp
    ring
  have hlog_eq : Real.log (1 + t) = Real.log (1 - (-u)) - Real.log (1 - u) := by
    have h1pu_pos : 0 < 1 + u := by linarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have hquot : (1 + u) / (1 - u) = 1 + t := by
      rw [h1pu, h1mu]
      field_simp
    rw [sub_neg_eq_add, ← Real.log_div h1pu_pos.ne' h1mu_pos.ne', hquot]
  have hsum_diff :
      (∑ i ∈ Finset.range 8, u ^ (i + 1) / (i + 1)) -
          (∑ i ∈ Finset.range 8, (-u) ^ (i + 1) / (i + 1)) =
        logOneAddPoly u := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, logOneAddPoly]
    ring
  have herr_eq : |u| ^ (8 + 1) / (1 - |u|) = u ^ 9 / (1 - u) := by
    rw [abs_of_nonneg hu_nonneg]
  have herr_neg_eq : |(-u)| ^ (8 + 1) / (1 - |(-u)|) = u ^ 9 / (1 - u) := by
    rw [abs_neg, abs_of_nonneg hu_nonneg]
  rw [herr_neg_eq] at hb1
  rw [herr_eq] at hb2
  have hdiff_abs :
      |Real.log (1 + t) - logOneAddPoly u| ≤ 2 * u ^ 9 / (1 - u) := by
    have heq :
        Real.log (1 + t) - logOneAddPoly u =
          ((∑ i ∈ Finset.range 8, (-u) ^ (i + 1) / (i + 1)) + Real.log (1 - (-u))) -
            ((∑ i ∈ Finset.range 8, u ^ (i + 1) / (i + 1)) + Real.log (1 - u)) := by
      rw [hlog_eq, ← hsum_diff]
      ring
    rw [heq]
    calc
      |((∑ i ∈ Finset.range 8, (-u) ^ (i + 1) / (i + 1)) + Real.log (1 - (-u))) -
            ((∑ i ∈ Finset.range 8, u ^ (i + 1) / (i + 1)) + Real.log (1 - u))|
          ≤ |(∑ i ∈ Finset.range 8, (-u) ^ (i + 1) / (i + 1)) + Real.log (1 - (-u))| +
              |(∑ i ∈ Finset.range 8, u ^ (i + 1) / (i + 1)) + Real.log (1 - u)| := abs_sub _ _
      _ ≤ u ^ 9 / (1 - u) + u ^ 9 / (1 - u) := add_le_add hb1 hb2
      _ = 2 * u ^ 9 / (1 - u) := by ring
  constructor
  · linarith [(abs_sub_le_iff.mp hdiff_abs).2]
  · linarith [(abs_sub_le_iff.mp hdiff_abs).1]

/-! ### Section 3: Piecewise Forms, Derivatives, Continuity, Monotonicity & Range -/

private noncomputable def phiU1 (s : ℝ) : ℝ := riM / s
private noncomputable def numU2 (s : ℝ) : ℝ :=
  riM * (1 + riQ4 (s - 3)) - riDeltaL * Real.log ((s - 1) / 2)
private noncomputable def phiU2 (s : ℝ) : ℝ := numU2 s / s
private noncomputable def phiU3 (s : ℝ) : ℝ :=
  1 + (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4))
private noncomputable def numL1 (s : ℝ) : ℝ :=
  riM * Real.log (s - 1) - riDeltaL
private noncomputable def phiL1 (s : ℝ) : ℝ := numL1 s / s
private noncomputable def phiL2 (s : ℝ) : ℝ :=
  1 - (1 / 40 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (s - 4))

private lemma riQ4_zero : riQ4 0 = 0 := by
  unfold riQ4
  norm_num

private lemma riQ4_one : riQ4 1 = (5 / 7 : ℝ) * Real.log (3 / 2) - 1 / 7 := by
  unfold riQ4
  rw [show (2 + (1 : ℝ)) / 2 = 3 / 2 by norm_num]
  ring

private lemma phiU_knot_3 : phiU1 3 = phiU2 3 := by
  unfold phiU1 phiU2 numU2
  rw [sub_self, riQ4_zero]
  norm_num

private lemma phiU_knot_4 : phiU2 4 = phiU3 4 := by
  unfold phiU2 numU2 phiU3
  rw [show (4 - 3 : ℝ) = 1 by norm_num, riQ4_one, show (4 - 1 : ℝ) / 2 = 3 / 2 by norm_num,
    sub_self, mul_zero, Real.exp_zero, mul_one]
  unfold riDeltaL
  obtain ⟨hden_lo, _⟩ := riM_den_pos
  set den : ℝ :=
    (1 + ((5 / 7 : ℝ) * Real.log (3 / 2) - 1 / 7)) - Real.log (3 / 2) * Real.log 3
  have hden_ne : den ≠ 0 := by linarith
  have hM_mul :
      riM * den =
        4 * (1 + 1 / 40 : ℝ) - 4 * Real.log (3 / 2) * (1 - 1 / 40 : ℝ) := by
    unfold riM
    exact div_mul_cancel₀ _ hden_ne
  rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)]
  linear_combination hM_mul

private lemma phiL_knot_4 : phiL1 4 = phiL2 4 := by
  unfold phiL1 numL1 phiL2 riDeltaL
  norm_num

private lemma riPhiUpper_eq_phiU1 {s : ℝ} (hs : s ≤ 3) : riPhiUpper s = phiU1 s := by
  unfold riPhiUpper phiU1
  split_ifs with h
  · rfl
  · exact absurd hs h

private lemma riPhiUpper_eq_phiU2 {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    riPhiUpper s = phiU2 s := by
  unfold riPhiUpper
  split_ifs with h1
  · have : s = 3 := le_antisymm h1 hs3
    subst this
    exact phiU_knot_3
  · rfl

private lemma riPhiUpper_eq_phiU3 {s : ℝ} (hs4 : 4 ≤ s) : riPhiUpper s = phiU3 s := by
  unfold riPhiUpper
  split_ifs with h1 h2
  · linarith
  · have : s = 4 := le_antisymm h2 hs4
    subst this
    exact phiU_knot_4
  · rfl

private lemma riPhiLower_eq_phiL1 {s : ℝ} (hs4 : s ≤ 4) : riPhiLower s = phiL1 s := by
  unfold riPhiLower phiL1 numL1
  split_ifs with h
  · rfl
  · exact absurd hs4 h

private lemma riPhiLower_eq_phiL2 {s : ℝ} (hs4 : 4 ≤ s) : riPhiLower s = phiL2 s := by
  unfold riPhiLower
  split_ifs with h1
  · have : s = 4 := le_antisymm h1 hs4
    subst this
    exact phiL_knot_4
  · rfl

private lemma hasDerivAt_riQ4 {x : ℝ} (hx : -2 < x) :
    HasDerivAt riQ4 (2 * x / (2 + x) ^ 2 + (3 / 14 : ℝ) * x ^ 3 / (2 + x) ^ 3) x := by
  have h2x : 2 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (5 / 7 : ℝ) * Real.log ((2 + t) / 2))
      ((5 / 7 : ℝ) * ((1 / 2) / ((2 + x) / 2))) x := by
    refine HasDerivAt.const_mul (5 / 7 : ℝ) ?_
    have hpos : 0 < (2 + x) / 2 := by linarith
    exact (((hasDerivAt_id' x).const_add 2).div_const 2).log hpos.ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ (3 / 14 : ℝ) * t) (3 / 14 : ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (3 / 14 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ ↦ (10 / 7 : ℝ) / (2 + t))
      ((0 * (2 + x) - (10 / 7 : ℝ) * 1) / (2 + x) ^ 2) x :=
    (hasDerivAt_const x (10 / 7 : ℝ)).fun_div ((hasDerivAt_id' x).const_add 2) h2x
  have h4 : HasDerivAt (fun t : ℝ ↦ (6 / 7 : ℝ) / (2 + t) ^ 2)
      ((0 * (2 + x) ^ 2 - (6 / 7 : ℝ) * (2 * (2 + x) ^ (2 - 1) * 1)) / ((2 + x) ^ 2) ^ 2) x :=
    (hasDerivAt_const x (6 / 7 : ℝ)).fun_div (((hasDerivAt_id' x).const_add 2).fun_pow 2)
      (pow_ne_zero 2 h2x)
  have hcomb := (((h1.add h2).add h3).add h4).sub (hasDerivAt_const x (13 / 14 : ℝ))
  refine hcomb.congr_deriv ?_
  field_simp [h2x]
  ring

private lemma rational_log_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * x / (2 + x) + (3 / 14 : ℝ) * x ^ 3 / (2 + x) ^ 2 ≤ Real.log (1 + x) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - 2 * t / (2 + t) - (3 / 14 : ℝ) * t ^ 3 / (2 + t) ^ 2
  have hψ0 : ψ 0 = 0 := by norm_num [ψ]
  have hcont : ContinuousOn ψ (Set.Icc 0 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_
      have hpos : 0 < 1 + t := by linarith [ht.1]
      exact hpos.ne'
    · refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
        (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_
      have hpos : 0 < 2 + t := by linarith [ht.1]
      exact hpos.ne'
    · refine ContinuousOn.div (continuous_const.mul (continuous_pow 3)).continuousOn
        ((continuous_const.add continuous_id).pow 2).continuousOn fun t ht ↦ ?_
      have hpos : 0 < 2 + t := by linarith [ht.1]
      exact pow_ne_zero 2 hpos.ne'
  have hderiv :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt ψ (t ^ 2 * (1 - t) * (10 + 3 * t) / (14 * (1 + t) * (2 + t) ^ 3)) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have h2t : 2 + t ≠ 0 := by linarith [ht.1]
    have d1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id' t).const_add 1).log h1t
      simpa using this
    have d2 : HasDerivAt (fun u : ℝ ↦ 2 * u / (2 + u))
        ((2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t :=
      (((hasDerivAt_id' t).const_mul 2).fun_div ((hasDerivAt_id' t).const_add 2) h2t).congr_deriv
        (by ring)
    have d3 : HasDerivAt (fun u : ℝ ↦ (3 / 14 : ℝ) * u ^ 3 / (2 + u) ^ 2)
        (((3 / 14 : ℝ) * (3 * t ^ (3 - 1) * 1) * (2 + t) ^ 2 -
            (3 / 14 : ℝ) * t ^ 3 * (2 * (2 + t) ^ (2 - 1) * 1)) /
          ((2 + t) ^ 2) ^ 2) t :=
      (((hasDerivAt_id' t).fun_pow 3).const_mul (3 / 14 : ℝ)).fun_div
        (((hasDerivAt_id' t).const_add 2).fun_pow 2) (pow_ne_zero 2 h2t)
    refine ((d1.sub d2).sub d3).congr_deriv ?_
    field_simp [h1t, h2t]
    ring
  have hmono : MonotoneOn ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv t ht).deriv]
      have h1 : 0 ≤ t ^ 2 * (1 - t) * (10 + 3 * t) := by
        have ha : 0 ≤ t ^ 2 := sq_nonneg t
        have hb : 0 ≤ 1 - t := by linarith [ht.2]
        have hc : 0 ≤ 10 + 3 * t := by linarith [ht.1]
        positivity
      have h2 : 0 < 14 * (1 + t) * (2 + t) ^ 3 := by
        have ha : 0 < 1 + t := by linarith [ht.1]
        have hb : 0 < 2 + t := by linarith [ht.1]
        positivity
      exact div_nonneg h1 h2.le
  have hle : ψ 0 ≤ ψ x := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  rw [hψ0] at hle
  dsimp [ψ] at hle
  linarith

private noncomputable def numU2' (s : ℝ) : ℝ :=
  riM * (2 * (s - 3) / (s - 1) ^ 2 + (3 / 14 : ℝ) * (s - 3) ^ 3 / (s - 1) ^ 3) -
    riDeltaL / (s - 1)

private lemma hasDerivAt_numU2 {s : ℝ} (hs : 1 < s) :
    HasDerivAt numU2 (numU2' s) s := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have h2x : -2 < s - 3 := by linarith
  have hQ : HasDerivAt (fun t : ℝ ↦ riQ4 (t - 3))
      ((2 * (s - 3) / (2 + (s - 3)) ^ 2 + (3 / 14 : ℝ) * (s - 3) ^ 3 / (2 + (s - 3)) ^ 3) * 1) s := by
    convert (hasDerivAt_riQ4 h2x).comp s ((hasDerivAt_id' s).sub_const 3) using 1
    · rfl
  have hL : HasDerivAt (fun t : ℝ ↦ Real.log ((t - 1) / 2)) ((1 / 2) / ((s - 1) / 2)) s := by
    have hpos : 0 < (s - 1) / 2 := by linarith
    exact (((hasDerivAt_id' s).sub_const 1).div_const 2).log hpos.ne'
  have hcomb := ((hQ.const_add 1).const_mul riM).sub (hL.const_mul riDeltaL)
  refine hcomb.congr_deriv ?_
  unfold numU2'
  have h2s : 2 + (s - 3) = s - 1 := by ring
  rw [h2s]
  field_simp [hs1]

private lemma numU2_deriv_le_phiL1 {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    numU2' s ≤ phiL1 (s - 1) := by
  have hx0 : 0 ≤ s - 3 := by linarith
  have hx1 : s - 3 ≤ 1 := by linarith
  have hlog := rational_log_le hx0 hx1
  have hs1_pos : 0 < s - 1 := by linarith
  have h2x : 2 + (s - 3) = s - 1 := by ring
  have h1x : 1 + (s - 3) = s - 2 := by ring
  rw [h2x, h1x] at hlog
  have hdiv :
      2 * (s - 3) / (s - 1) ^ 2 + (3 / 14 : ℝ) * (s - 3) ^ 3 / (s - 1) ^ 3 ≤
        Real.log (s - 2) / (s - 1) := by
    have hdiv' := div_le_div_of_nonneg_right hlog hs1_pos.le
    refine le_trans (le_of_eq ?_) hdiv'
    field_simp [hs1_pos.ne']
  obtain ⟨hM_lo, _⟩ := riM_tight_bounds
  have hM_nonneg : 0 ≤ riM := by linarith
  unfold numU2' phiL1 numL1
  have hmul := mul_le_mul_of_nonneg_left hdiv hM_nonneg
  have hsub : s - 1 - 1 = s - 2 := by ring
  rw [hsub]
  linarith [show riM * (Real.log (s - 2) / (s - 1)) - riDeltaL / (s - 1) =
      (riM * Real.log (s - 2) - riDeltaL) / (s - 1) by ring]

private lemma phiL1_continuousOn : ContinuousOn phiL1 (Set.Icc 2 4) := by
  unfold phiL1 numL1
  refine ContinuousOn.div ?_ continuousOn_id fun s hs ↦ (by linarith [hs.1] : 0 < s).ne'
  refine ContinuousOn.sub ?_ continuousOn_const
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.log (continuous_id.sub continuous_const).continuousOn fun s hs ↦ ?_
  have hpos : 0 < s - 1 := by linarith [hs.1]
  exact hpos.ne'

private lemma phiL1_le_one_and_mono :
    (∀ s ∈ Set.Icc (2 : ℝ) 4, phiL1 s ≤ 1) ∧ MonotoneOn phiL1 (Set.Icc 2 4) := by
  have hcont_g : ContinuousOn (fun s : ℝ ↦ s - numL1 s) (Set.Icc 2 4) := by
    refine ContinuousOn.sub continuousOn_id ?_
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log (continuous_id.sub continuous_const).continuousOn fun s hs ↦ ?_
    have hpos : 0 < s - 1 := by linarith [hs.1]
    exact hpos.ne'
  have hderiv_g :
      ∀ s ∈ Set.Ioo (2 : ℝ) 4, HasDerivAt (fun t : ℝ ↦ t - numL1 t) (1 - riM / (s - 1)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t - 1)) (1 / (s - 1)) s := by
      have := ((hasDerivAt_id' s).sub_const 1).log hs1
      simpa using this
    exact (hasDerivAt_id' s).sub (((hlog.const_mul riM).sub_const riDeltaL).congr_deriv (by ring))
  have hanti_g : AntitoneOn (fun s : ℝ ↦ s - numL1 s) (Set.Icc 2 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 2 4) hcont_g ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hderiv_g s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hderiv_g s hs).deriv]
      obtain ⟨hM_lo, _⟩ := riM_tight_bounds
      have hs1_pos : 0 < s - 1 := by linarith [hs.1]
      have hs1_le : s - 1 ≤ 3 := by linarith [hs.2]
      rw [sub_nonpos, le_div_iff₀ hs1_pos]
      nlinarith
  have hle_one : ∀ s ∈ Set.Icc (2 : ℝ) 4, phiL1 s ≤ 1 := by
    intro s hs
    have hg4 : (4 : ℝ) - numL1 4 ≤ s - numL1 s := hanti_g hs ⟨by norm_num, le_rfl⟩ hs.2
    have hval4 : (4 : ℝ) - numL1 4 = 1 / 10 := by
      unfold numL1 riDeltaL
      norm_num
    have hs_pos : 0 < s := by linarith [hs.1]
    unfold phiL1
    rw [div_le_one hs_pos]
    linarith
  have hmono : MonotoneOn phiL1 (Set.Icc 2 4) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 2 4) phiL1_continuousOn ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have hs0 : s ≠ 0 := by linarith [hs.1]
      have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
      have hnum : HasDerivAt numL1 (riM / (s - 1)) s := by
        have hlog := ((hasDerivAt_id' s).sub_const 1).log hs1
        exact ((hlog.const_mul riM).sub_const riDeltaL).congr_deriv (by ring)
      exact (hnum.fun_div (hasDerivAt_id' s) hs0).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs0 : s ≠ 0 := by linarith [hs.1]
      have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
      have hnum : HasDerivAt numL1 (riM / (s - 1)) s := by
        have hlog := ((hasDerivAt_id' s).sub_const 1).log hs1
        exact ((hlog.const_mul riM).sub_const riDeltaL).congr_deriv (by ring)
      have hd : HasDerivAt phiL1 ((riM / (s - 1) * s - numL1 s * 1) / s ^ 2) s :=
        hnum.fun_div (hasDerivAt_id' s) hs0
      rw [hd.deriv]
      have hs_pos : 0 < s := by linarith [hs.1]
      have hs1_pos : 0 < s - 1 := by linarith [hs.1]
      have hphi_le : phiL1 s ≤ 1 := hle_one s ⟨hs.1.le, hs.2.le⟩
      have hnum_le : numL1 s ≤ s := by
        unfold phiL1 at hphi_le
        rwa [div_le_one hs_pos] at hphi_le
      obtain ⟨hM_lo, _⟩ := riM_tight_bounds
      have h1 : s ≤ riM / (s - 1) * s := by
        have hle1 : 1 ≤ riM / (s - 1) := by
          rw [le_div_iff₀ hs1_pos]
          linarith [hs.2]
        nlinarith
      exact div_nonneg (by linarith) (sq_nonneg s)
  exact ⟨hle_one, hmono⟩

private lemma phiU2_continuousOn : ContinuousOn phiU2 (Set.Icc 3 4) := by
  unfold phiU2 numU2 riQ4
  refine ContinuousOn.div ?_ continuousOn_id fun s hs ↦ (by linarith [hs.1] : 0 < s).ne'
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.add continuousOn_const ?_
    refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_)
      continuousOn_const
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.log (((continuous_const.add (continuous_id.sub continuous_const)).div_const
        2).continuousOn) fun s hs ↦ ?_
      have hpos : 0 < (2 + (s - 3)) / 2 := by linarith [hs.1]
      exact hpos.ne'
    · exact ContinuousOn.mul continuousOn_const (continuous_id.sub continuous_const).continuousOn
    · refine ContinuousOn.div continuousOn_const
        (continuous_const.add (continuous_id.sub continuous_const)).continuousOn fun s hs ↦ ?_
      have hpos : 0 < 2 + (s - 3) := by linarith [hs.1]
      exact hpos.ne'
    · refine ContinuousOn.div continuousOn_const
        ((continuous_const.add (continuous_id.sub continuous_const)).pow 2).continuousOn
        fun s hs ↦ ?_
      have hpos : 0 < 2 + (s - 3) := by linarith [hs.1]
      exact pow_ne_zero 2 hpos.ne'
  · refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log (((continuous_id.sub continuous_const).div_const 2).continuousOn)
      fun s hs ↦ ?_
    have hpos : 0 < (s - 1) / 2 := by linarith [hs.1]
    exact hpos.ne'

private lemma phiU2_ge_one_and_anti :
    (∀ s ∈ Set.Icc (3 : ℝ) 4, 1 ≤ phiU2 s) ∧ AntitoneOn phiU2 (Set.Icc 3 4) := by
  have hcont_g : ContinuousOn (fun s : ℝ ↦ numU2 s - s) (Set.Icc 3 4) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    have hmul : ContinuousOn (fun s : ℝ ↦ s * phiU2 s) (Set.Icc 3 4) :=
      continuousOn_id.mul phiU2_continuousOn
    refine hmul.congr fun s hs ↦ ?_
    have hs0 : s ≠ 0 := by linarith [hs.1]
    exact (mul_div_cancel₀ (numU2 s) hs0).symm
  have hanti_g : AntitoneOn (fun s : ℝ ↦ numU2 s - s) (Set.Icc 3 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 3 4) hcont_g ?_ ?_
    · rw [interior_Icc]
      intro s hs
      exact ((hasDerivAt_numU2 (by linarith [hs.1])).fun_sub (hasDerivAt_id' s)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [((hasDerivAt_numU2 (by linarith [hs.1])).fun_sub (hasDerivAt_id' s)).deriv]
      have h1 := numU2_deriv_le_phiL1 hs.1.le hs.2.le
      have h2 := phiL1_le_one_and_mono.1 (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      linarith
  have hge_one : ∀ s ∈ Set.Icc (3 : ℝ) 4, 1 ≤ phiU2 s := by
    intro s hs
    have hg4 : numU2 4 - 4 ≤ numU2 s - s := hanti_g hs ⟨by norm_num, le_rfl⟩ hs.2
    have hval4 : numU2 4 - 4 = 1 / 10 := by
      have hk := phiU_knot_4
      unfold phiU2 phiU3 at hk
      rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hk
      linarith
    have hs_pos : 0 < s := by linarith [hs.1]
    unfold phiU2
    rw [one_le_div hs_pos]
    linarith
  have hanti : AntitoneOn phiU2 (Set.Icc 3 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 3 4) phiU2_continuousOn ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have hs0 : s ≠ 0 := by linarith [hs.1]
      exact ((hasDerivAt_numU2 (by linarith [hs.1])).fun_div (hasDerivAt_id' s)
        hs0).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs0 : s ≠ 0 := by linarith [hs.1]
      have hd := (hasDerivAt_numU2 (by linarith [hs.1])).fun_div (hasDerivAt_id' s) hs0
      change deriv (fun y ↦ numU2 y / y) s ≤ 0
      rw [hd.deriv]
      have h1 := numU2_deriv_le_phiL1 hs.1.le hs.2.le
      have h2 := phiL1_le_one_and_mono.1 (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h3 := hge_one s ⟨hs.1.le, hs.2.le⟩
      have hs_pos : 0 < s := by linarith [hs.1]
      have hnum_ge : s ≤ numU2 s := by
        unfold phiU2 at h3
        rwa [one_le_div hs_pos] at h3
      have hnum_nonpos : numU2' s * s - numU2 s * 1 ≤ 0 := by
        have : numU2' s ≤ 1 := h1.trans h2
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (sq_nonneg s)
  exact ⟨hge_one, hanti⟩

/-- **A2_01e1.2 (Continuity, Monotonicity, and Range of `riPhiUpper` / `riPhiLower`)**:
`riPhiUpper` is continuous, antitone, and `≥ 1` on `[1, ∞)`; `riPhiLower` is continuous,
monotone, and `≤ 1` on `[2, ∞)`. -/
theorem riPhi_continuous_mono_and_range :
    ContinuousOn riPhiUpper (Set.Ici (1 : ℝ)) ∧
    AntitoneOn riPhiUpper (Set.Ici (1 : ℝ)) ∧
    (∀ s : ℝ, 1 ≤ s → 1 ≤ riPhiUpper s) ∧
    ContinuousOn riPhiLower (Set.Ici (2 : ℝ)) ∧
    MonotoneOn riPhiLower (Set.Ici (2 : ℝ)) ∧
    (∀ s : ℝ, 2 ≤ s → riPhiLower s ≤ 1) := by
  have hU1_cont : ContinuousOn phiU1 (Set.Icc 1 3) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ ne_of_gt (by linarith [hs.1])
  have hU3_cont : ContinuousOn phiU3 (Set.Ici 4) := by
    unfold phiU3
    refine ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hL2_cont : ContinuousOn phiL2 (Set.Ici 4) := by
    unfold phiL2
    refine ContinuousOn.sub continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hU_cont13 : ContinuousOn riPhiUpper (Set.Icc 1 3) :=
    hU1_cont.congr fun s hs ↦ riPhiUpper_eq_phiU1 hs.2
  have hU_cont34 : ContinuousOn riPhiUpper (Set.Icc 3 4) :=
    phiU2_continuousOn.congr fun s hs ↦ riPhiUpper_eq_phiU2 hs.1 hs.2
  have hU_cont4 : ContinuousOn riPhiUpper (Set.Ici 4) :=
    hU3_cont.congr fun s hs ↦ riPhiUpper_eq_phiU3 hs
  have hU_cont14 : ContinuousOn riPhiUpper (Set.Icc 1 4) := by
    have hunion : Set.Icc (1 : ℝ) 4 = Set.Icc 1 3 ∪ Set.Icc 3 4 := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨h1, h2⟩; rcases le_or_gt s 3 with hs3 | hs3
        · left; exact ⟨h1, hs3⟩
        · right; exact ⟨hs3.le, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hunion]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hU_cont13, hU_cont34⟩
  have hU_cont : ContinuousOn riPhiUpper (Set.Ici 1) := by
    have hunion : Set.Ici (1 : ℝ) = Set.Icc 1 4 ∪ Set.Ici 4 := by
      ext s; simp only [Set.mem_Ici, Set.mem_Icc, Set.mem_union]
      constructor
      · intro h; rcases le_or_gt s 4 with hs4 | hs4
        · left; exact ⟨h, hs4⟩
        · right; exact hs4.le
      · rintro (⟨h1, _⟩ | h1) <;> linarith
    rw [hunion]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).mpr ⟨hU_cont14, hU_cont4⟩
  have hL_cont24 : ContinuousOn riPhiLower (Set.Icc 2 4) :=
    phiL1_continuousOn.congr fun s hs ↦ riPhiLower_eq_phiL1 hs.2
  have hL_cont4 : ContinuousOn riPhiLower (Set.Ici 4) :=
    hL2_cont.congr fun s hs ↦ riPhiLower_eq_phiL2 hs
  have hL_cont : ContinuousOn riPhiLower (Set.Ici 2) := by
    have hunion : Set.Ici (2 : ℝ) = Set.Icc 2 4 ∪ Set.Ici 4 := by
      ext s; simp only [Set.mem_Ici, Set.mem_Icc, Set.mem_union]
      constructor
      · intro h; rcases le_or_gt s 4 with hs4 | hs4
        · left; exact ⟨h, hs4⟩
        · right; exact hs4.le
      · rintro (⟨h1, _⟩ | h1) <;> linarith
    rw [hunion]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).mpr ⟨hL_cont24, hL_cont4⟩
  have hU_anti13 : AntitoneOn riPhiUpper (Set.Icc 1 3) := by
    intro a ha b hb hab
    rw [riPhiUpper_eq_phiU1 ha.2, riPhiUpper_eq_phiU1 hb.2]
    unfold phiU1
    obtain ⟨hM_lo, _⟩ := riM_tight_bounds
    exact div_le_div_of_nonneg_left (by linarith) (by linarith [ha.1]) hab
  have hU_anti34 : AntitoneOn riPhiUpper (Set.Icc 3 4) := by
    intro a ha b hb hab
    rw [riPhiUpper_eq_phiU2 ha.1 ha.2, riPhiUpper_eq_phiU2 hb.1 hb.2]
    exact phiU2_ge_one_and_anti.2 ha hb hab
  have hU_anti4 : AntitoneOn riPhiUpper (Set.Ici 4) := by
    intro a ha b hb hab
    rw [riPhiUpper_eq_phiU3 ha, riPhiUpper_eq_phiU3 hb]
    unfold phiU3
    have hexp : Real.exp (-(23 / 10 : ℝ) * (b - 4)) ≤ Real.exp (-(23 / 10 : ℝ) * (a - 4)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hU_anti14 : AntitoneOn riPhiUpper (Set.Icc 1 4) := by
    intro a ha b hb hab
    rcases le_or_gt a 3 with ha3 | ha3 <;> rcases le_or_gt b 3 with hb3 | hb3
    · exact hU_anti13 ⟨ha.1, ha3⟩ ⟨hb.1, hb3⟩ hab
    · exact (hU_anti34 ⟨le_rfl, by norm_num⟩ ⟨hb3.le, hb.2⟩ hb3.le).trans
        (hU_anti13 ⟨ha.1, ha3⟩ ⟨by norm_num, le_rfl⟩ ha3)
    · linarith
    · exact hU_anti34 ⟨ha3.le, ha.2⟩ ⟨hb3.le, hb.2⟩ hab
  have hU_anti : AntitoneOn riPhiUpper (Set.Ici 1) := by
    intro a ha b hb hab
    rcases le_or_gt a 4 with ha4 | ha4 <;> rcases le_or_gt b 4 with hb4 | hb4
    · exact hU_anti14 ⟨ha, ha4⟩ ⟨hb, hb4⟩ hab
    · exact (hU_anti4 (le_rfl : (4 : ℝ) ≤ 4) hb4.le hb4.le).trans
        (hU_anti14 ⟨ha, ha4⟩ ⟨by norm_num, le_rfl⟩ ha4)
    · linarith
    · exact hU_anti4 ha4.le hb4.le hab
  have hU_range : ∀ s : ℝ, 1 ≤ s → 1 ≤ riPhiUpper s := by
    intro s hs
    rcases le_or_gt s 3 with hs3 | hs3
    · rw [riPhiUpper_eq_phiU1 hs3]
      unfold phiU1
      obtain ⟨hM_lo, _⟩ := riM_tight_bounds
      rw [one_le_div (by linarith)]
      linarith
    · rcases le_or_gt s 4 with hs4 | hs4
      · rw [riPhiUpper_eq_phiU2 hs3.le hs4]
        exact phiU2_ge_one_and_anti.1 s ⟨hs3.le, hs4⟩
      · rw [riPhiUpper_eq_phiU3 hs4.le]
        unfold phiU3
        linarith [Real.exp_pos (-(23 / 10 : ℝ) * (s - 4))]
  have hL_mono24 : MonotoneOn riPhiLower (Set.Icc 2 4) := by
    intro a ha b hb hab
    rw [riPhiLower_eq_phiL1 ha.2, riPhiLower_eq_phiL1 hb.2]
    exact phiL1_le_one_and_mono.2 ha hb hab
  have hL_mono4 : MonotoneOn riPhiLower (Set.Ici 4) := by
    intro a ha b hb hab
    rw [riPhiLower_eq_phiL2 ha, riPhiLower_eq_phiL2 hb]
    unfold phiL2
    have hexp : Real.exp (-(23 / 10 : ℝ) * (b - 4)) ≤ Real.exp (-(23 / 10 : ℝ) * (a - 4)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hL_mono : MonotoneOn riPhiLower (Set.Ici 2) := by
    intro a ha b hb hab
    rcases le_or_gt a 4 with ha4 | ha4 <;> rcases le_or_gt b 4 with hb4 | hb4
    · exact hL_mono24 ⟨ha, ha4⟩ ⟨hb, hb4⟩ hab
    · exact (hL_mono24 ⟨ha, ha4⟩ ⟨by norm_num, le_rfl⟩ ha4).trans
        (hL_mono4 (le_rfl : (4 : ℝ) ≤ 4) hb4.le hb4.le)
    · linarith
    · exact hL_mono4 ha4.le hb4.le hab
  have hL_range : ∀ s : ℝ, 2 ≤ s → riPhiLower s ≤ 1 := by
    intro s hs
    rcases le_or_gt s 4 with hs4 | hs4
    · rw [riPhiLower_eq_phiL1 hs4]
      exact phiL1_le_one_and_mono.1 s ⟨hs, hs4⟩
    · rw [riPhiLower_eq_phiL2 hs4.le]
      unfold phiL2
      linarith [Real.exp_pos (-(23 / 10 : ℝ) * (s - 4))]
  exact ⟨hU_cont, hU_anti, hU_range, hL_cont, hL_mono, hL_range⟩

/-! ### Section 4: Convexity / Concavity on `[4, 5]` & Integral Buchstab Inequalities -/

private lemma concave_tangent_le_concave_secant {a b m : ℝ} {f f' g : ℝ → ℝ}
    (ham : a < m) (hmb : m < b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_anti : AntitoneOn f' (Set.Ioo a b))
    (hg_concave : ConcaveOn ℝ (Set.Icc a b) g)
    (hfa : f m + f' m * (a - m) ≤ g a)
    (hfb : f m + f' m * (b - m) ≤ g b) :
    ∀ x ∈ Set.Icc a b, f x ≤ g x := by
  have htang : ∀ x ∈ Set.Icc a b, f x ≤ f m + f' m * (x - m) := by
    let h : ℝ → ℝ := fun y ↦ f m + f' m * (y - m) - f y
    have hcont : ContinuousOn h (Set.Icc a b) :=
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).sub
        hf_cont
    have hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt h (f' m - f' y) y := fun y hy ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ f m + f' m * (z - m)) (f' m) y := by
        simpa using ((hasDerivAt_id y).sub_const m).const_mul (f' m) |>.const_add (f m)
      exact hd1.sub (hf_deriv y hy)
    have hanti_left : AntitoneOn h (Set.Icc a m) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a m)
        (hcont.mono (Set.Icc_subset_Icc_right hmb.le)) ?_ ?_
      · rw [interior_Icc]
        intro y hy
        exact (hderiv y ⟨hy.1, hy.2.trans hmb⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        rw [(hderiv y ⟨hy.1, hy.2.trans hmb⟩).deriv]
        have := hf'_anti ⟨hy.1, hy.2.trans hmb⟩ ⟨ham, hmb⟩ hy.2.le
        linarith
    have hmono_right : MonotoneOn h (Set.Icc m b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc m b)
        (hcont.mono (Set.Icc_subset_Icc_left ham.le)) ?_ ?_
      · rw [interior_Icc]
        intro y hy
        exact (hderiv y ⟨ham.trans hy.1, hy.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        rw [(hderiv y ⟨ham.trans hy.1, hy.2⟩).deriv]
        have := hf'_anti ⟨ham, hmb⟩ ⟨ham.trans hy.1, hy.2⟩ hy.1.le
        linarith
    intro x hx
    have hm_zero : h m = 0 := by simp [h]
    rcases le_or_gt x m with hxm | hmx
    · have : h m ≤ h x := hanti_left ⟨hx.1, hxm⟩ ⟨ham.le, le_rfl⟩ hxm
      dsimp [h] at this
      linarith
    · have : h m ≤ h x := hmono_right ⟨le_rfl, hmb.le⟩ ⟨hmx.le, hx.2⟩ hmx.le
      dsimp [h] at this
      linarith
  intro x hx
  have hab : 0 < b - a := by linarith
  let t : ℝ := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hab.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hab]
    linarith [hx.2]
  have h1mt : 0 ≤ 1 - t := by linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb : (1 - t) • a + t • b = x := by
    simp only [smul_eq_mul, t]
    field_simp [hab.ne']
    ring
  have hg_sec : (1 - t) * g a + t * g b ≤ g x := by
    have this := hg_concave.2 ⟨le_rfl, (ham.trans hmb).le⟩ ⟨(ham.trans hmb).le, le_rfl⟩ h1mt ht0 hsum
    rw [smul_eq_mul, smul_eq_mul] at this
    rwa [← hcomb]
  have hlin : f m + f' m * (x - m) =
      (1 - t) * (f m + f' m * (a - m)) + t * (f m + f' m * (b - m)) := by
    have hxm : x = (1 - t) * a + t * b := by simpa [smul_eq_mul] using hcomb.symm
    rw [hxm]
    ring
  have hsec_le : (1 - t) * (f m + f' m * (a - m)) + t * (f m + f' m * (b - m)) ≤
      (1 - t) * g a + t * g b :=
    add_le_add (mul_le_mul_of_nonneg_left hfa h1mt) (mul_le_mul_of_nonneg_left hfb ht0)
  exact (htang x hx).trans (hlin.symm ▸ hsec_le.trans hg_sec)

private lemma convex_secant_le_convex_tangent {a b m : ℝ} {f f' g : ℝ → ℝ}
    (ham : a < m) (hmb : m < b)
    (hg_convex : ConvexOn ℝ (Set.Icc a b) g)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'_mono : MonotoneOn f' (Set.Ioo a b))
    (hga : g a ≤ f m + f' m * (a - m))
    (hgb : g b ≤ f m + f' m * (b - m)) :
    ∀ x ∈ Set.Icc a b, g x ≤ f x := by
  have hneg := concave_tangent_le_concave_secant (f := fun x ↦ -f x) (f' := fun x ↦ -f' x)
    (g := fun x ↦ -g x) ham hmb hf_cont.neg (fun x hx ↦ (hf_deriv x hx).neg)
    (fun x hx y hy hxy ↦ neg_le_neg (hf'_mono hx hy hxy)) hg_convex.neg
    (by linarith) (by linarith)
  intro x hx
  linarith [hneg x hx]

private noncomputable def fU (s : ℝ) : ℝ :=
  1 - (1 / 40 : ℝ) * ((23 / 10 : ℝ) * s - 1) * Real.exp (-(23 / 10 : ℝ) * (s - 4))
private noncomputable def fU' (s : ℝ) : ℝ :=
  (23 / 400 : ℝ) * ((23 / 10 : ℝ) * s - 2) * Real.exp (-(23 / 10 : ℝ) * (s - 4))
private noncomputable def fU'' (s : ℝ) : ℝ :=
  (23 / 400 : ℝ) * (23 / 10 : ℝ) * (3 - (23 / 10 : ℝ) * s) *
    Real.exp (-(23 / 10 : ℝ) * (s - 4))
private noncomputable def fL (s : ℝ) : ℝ := 2 - fU s
private noncomputable def fL' (s : ℝ) : ℝ := -fU' s
private noncomputable def fL'' (s : ℝ) : ℝ := -fU'' s

private lemma hasDerivAt_s_mul_phiU3 {s : ℝ} :
    HasDerivAt (fun t : ℝ ↦ t * phiU3 t) (fU s) s := by
  have h_eq : (fun t : ℝ ↦ t * phiU3 t) =
      (fun t : ℝ ↦ t + (1 / 40 : ℝ) * t * Real.exp (-(23 / 10 : ℝ) * (t - 4))) := by
    ext t
    unfold phiU3
    ring
  rw [h_eq]
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(23 / 10 : ℝ) * (t - 4)))
      (Real.exp (-(23 / 10 : ℝ) * (s - 4)) * (-(23 / 10 : ℝ))) s := by
    refine HasDerivAt.exp ?_
    simpa using ((hasDerivAt_id s).sub_const 4).const_mul (-(23 / 10 : ℝ))
  have hm : HasDerivAt (fun t : ℝ ↦ (1 / 40 : ℝ) * t) (1 / 40 : ℝ) s := by
    simpa using (hasDerivAt_id s).const_mul (1 / 40 : ℝ)
  have hcomb := (hasDerivAt_id s).add (hm.mul he)
  refine hcomb.congr_deriv ?_
  unfold fU
  ring

private lemma hasDerivAt_s_mul_phiL2 {s : ℝ} :
    HasDerivAt (fun t : ℝ ↦ t * phiL2 t) (fL s) s := by
  have h_eq : (fun t : ℝ ↦ t * phiL2 t) = (fun t : ℝ ↦ 2 * t - t * phiU3 t) := by
    ext t
    unfold phiL2 phiU3
    ring
  rw [h_eq]
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul 2
  have hcomb := h2t.sub (hasDerivAt_s_mul_phiU3 (s := s))
  refine hcomb.congr_deriv ?_
  unfold fL
  ring

private lemma hasDerivAt_fU {s : ℝ} : HasDerivAt fU (fU' s) s := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(23 / 10 : ℝ) * (t - 4)))
      (Real.exp (-(23 / 10 : ℝ) * (s - 4)) * (-(23 / 10 : ℝ))) s := by
    refine HasDerivAt.exp ?_
    simpa using ((hasDerivAt_id s).sub_const 4).const_mul (-(23 / 10 : ℝ))
  have hl : HasDerivAt (fun t : ℝ ↦ (1 / 40 : ℝ) * ((23 / 10 : ℝ) * t - 1))
      ((1 / 40 : ℝ) * (23 / 10 : ℝ)) s := by
    simpa using (((hasDerivAt_id s).const_mul (23 / 10 : ℝ)).sub_const 1).const_mul (1 / 40 : ℝ)
  have hcomb := (hasDerivAt_const s 1).sub (hl.mul he)
  refine hcomb.congr_deriv ?_
  unfold fU'
  ring

private lemma hasDerivAt_fU' {s : ℝ} : HasDerivAt fU' (fU'' s) s := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(23 / 10 : ℝ) * (t - 4)))
      (Real.exp (-(23 / 10 : ℝ) * (s - 4)) * (-(23 / 10 : ℝ))) s := by
    refine HasDerivAt.exp ?_
    simpa using ((hasDerivAt_id s).sub_const 4).const_mul (-(23 / 10 : ℝ))
  have hl : HasDerivAt (fun t : ℝ ↦ (23 / 400 : ℝ) * ((23 / 10 : ℝ) * t - 2))
      ((23 / 400 : ℝ) * (23 / 10 : ℝ)) s := by
    simpa using (((hasDerivAt_id s).const_mul (23 / 10 : ℝ)).sub_const 2).const_mul (23 / 400 : ℝ)
  have hcomb := hl.mul he
  refine hcomb.congr_deriv ?_
  unfold fU''
  ring

private lemma fU'_antitoneOn : AntitoneOn fU' (Set.Icc 4 5) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 4 5)
    (fun s _ ↦ hasDerivAt_fU'.continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_fU'.differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro s hs
  rw [hasDerivAt_fU'.deriv]
  unfold fU''
  have hexp : 0 < Real.exp (-(23 / 10 : ℝ) * (s - 4)) := Real.exp_pos _
  have hneg : 3 - (23 / 10 : ℝ) * s ≤ 0 := by linarith [hs.1]
  nlinarith

private lemma fL'_monotoneOn : MonotoneOn fL' (Set.Icc 4 5) := by
  intro a ha b hb hab
  unfold fL'
  exact neg_le_neg (fU'_antitoneOn ha hb hab)

private noncomputable def gU (s : ℝ) : ℝ := phiL1 (s - 1)
private noncomputable def gU' (s : ℝ) : ℝ :=
  (riM / (s - 2) * (s - 1) - numL1 (s - 1)) / (s - 1) ^ 2
private noncomputable def gU'' (s : ℝ) : ℝ :=
  (-riM * (s - 1) ^ 2 / (s - 2) ^ 2 - 2 * riM * (s - 1) / (s - 2) + 2 * numL1 (s - 1)) /
    (s - 1) ^ 3

private lemma gU_concaveOn : ConcaveOn ℝ (Set.Icc 4 5) gU := by
  have hcont : ContinuousOn gU (Set.Icc 4 5) := by
    refine phiL1_continuousOn.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hderiv1 :
      ∀ s ∈ interior (Set.Icc (4 : ℝ) 5),
        HasDerivWithinAt gU (gU' s) (interior (Set.Icc 4 5)) s := by
    rw [interior_Icc]
    intro s hs
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    have hs2 : s - 2 ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t - 2)) (1 / (s - 2)) s := by
      simpa using ((hasDerivAt_id s).sub_const 2).log hs2
    have hnum : HasDerivAt (fun t : ℝ ↦ numL1 (t - 1)) (riM * (1 / (s - 2))) s := by
      have h_eq : (fun t : ℝ ↦ numL1 (t - 1)) = (fun t : ℝ ↦ riM * Real.log (t - 2) - riDeltaL) := by
        ext t; unfold numL1; ring_nf
      rw [h_eq]
      exact (hlog.const_mul riM).sub_const riDeltaL
    have hd :
        HasDerivAt gU ((riM * (1 / (s - 2)) * (s - 1) - numL1 (s - 1) * 1) / (s - 1) ^ 2) s :=
      hnum.div ((hasDerivAt_id s).sub_const 1) hs1
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    unfold gU'
    ring
  have hderiv2 :
      ∀ s ∈ interior (Set.Icc (4 : ℝ) 5),
        HasDerivWithinAt gU' (gU'' s) (interior (Set.Icc 4 5)) s := by
    rw [interior_Icc]
    intro s hs
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    have hs2 : s - 2 ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t - 2)) (1 / (s - 2)) s := by
      simpa using ((hasDerivAt_id s).sub_const 2).log hs2
    have hnum_l : HasDerivAt (fun t : ℝ ↦ numL1 (t - 1)) (riM * (1 / (s - 2))) s := by
      have h_eq : (fun t : ℝ ↦ numL1 (t - 1)) = (fun t : ℝ ↦ riM * Real.log (t - 2) - riDeltaL) := by
        ext t; unfold numL1; ring_nf
      rw [h_eq]
      exact (hlog.const_mul riM).sub_const riDeltaL
    have hq :
        HasDerivAt (fun t : ℝ ↦ riM * (t - 1) / (t - 2))
          ((riM * 1 * (s - 2) - riM * (s - 1) * 1) / (s - 2) ^ 2) s := by
      exact (((hasDerivAt_id s).sub_const 1).const_mul riM).div
        ((hasDerivAt_id s).sub_const 2) hs2
    have htop :
        HasDerivAt (fun t : ℝ ↦ riM / (t - 2) * (t - 1) - numL1 (t - 1))
          ((riM * (s - 2) - riM * (s - 1)) / (s - 2) ^ 2 - riM / (s - 2)) s := by
      have h_eq :
          (fun t : ℝ ↦ riM / (t - 2) * (t - 1) - numL1 (t - 1)) =
            (fun t : ℝ ↦ riM * (t - 1) / (t - 2) - numL1 (t - 1)) := by
        ext t; ring
      rw [h_eq]
      refine (hq.sub hnum_l).congr_deriv ?_
      ring
    have hbot : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (s - 1) ^ 1 * 1) s :=
      ((hasDerivAt_id s).sub_const 1).pow 2
    have hd :
        HasDerivAt gU'
          ((((riM * (s - 2) - riM * (s - 1)) / (s - 2) ^ 2 - riM / (s - 2)) * (s - 1) ^ 2 -
              (riM / (s - 2) * (s - 1) - numL1 (s - 1)) * (2 * (s - 1) ^ 1 * 1)) /
            ((s - 1) ^ 2) ^ 2) s :=
      htop.div hbot (pow_ne_zero 2 hs1)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    unfold gU''
    field_simp [hs1, hs2]
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 4 5) hcont hderiv1 hderiv2 ?_
  rw [interior_Icc]
  intro s hs
  unfold gU''
  have hs1_pos : 0 < s - 1 := by linarith [hs.1]
  have hs2_pos : 0 < s - 2 := by linarith [hs.1]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg hs1_pos.le 3)
  have hnum_le : numL1 (s - 1) ≤ s - 1 := by
    have hle := phiL1_le_one_and_mono.1 (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    unfold phiL1 at hle
    rwa [div_le_one hs1_pos] at hle
  have hnum_le4 : numL1 (s - 1) ≤ 4 := by linarith [hs.2]
  obtain ⟨hM_lo, _⟩ := riM_tight_bounds
  have hs1_ge : 4 / 3 * (s - 2) ≤ s - 1 := by linarith [hs.2]
  have hsq_ge : (16 / 9 : ℝ) * (s - 2) ^ 2 ≤ (s - 1) ^ 2 := by nlinarith
  have hmul_ge : (4 / 3 : ℝ) * (s - 2) ^ 2 ≤ (s - 1) * (s - 2) := by nlinarith
  have hscaled :
      -riM * (s - 1) ^ 2 - 2 * riM * (s - 1) * (s - 2) + 2 * numL1 (s - 1) * (s - 2) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (s - 2)]
  have h_eq :
      -riM * (s - 1) ^ 2 / (s - 2) ^ 2 - 2 * riM * (s - 1) / (s - 2) + 2 * numL1 (s - 1) =
        (-riM * (s - 1) ^ 2 - 2 * riM * (s - 1) * (s - 2) + 2 * numL1 (s - 1) * (s - 2) ^ 2) /
          (s - 2) ^ 2 := by
    field_simp [hs2_pos.ne']
  rw [h_eq]
  exact div_nonpos_of_nonpos_of_nonneg hscaled (sq_nonneg (s - 2))

private noncomputable def numU2'' (u : ℝ) : ℝ :=
  riM * ((4 - 2 * (u - 3)) / (u - 1) ^ 3 + (9 / 7 : ℝ) * (u - 3) ^ 2 / (u - 1) ^ 4) +
    riDeltaL / (u - 1) ^ 2

private lemma hasDerivAt_numU2' {u : ℝ} (hu : 1 < u) :
    HasDerivAt numU2' (numU2'' u) u := by
  have hu1 : u - 1 ≠ 0 := by linarith
  have d1 :
      HasDerivAt (fun t : ℝ ↦ 2 * (t - 3) / (t - 1) ^ 2)
        ((2 * 1 * (u - 1) ^ 2 - 2 * (u - 3) * (2 * (u - 1) ^ (2 - 1) * 1)) / ((u - 1) ^ 2) ^ 2) u :=
    (((hasDerivAt_id u).sub_const 3).const_mul 2).fun_div
      (((hasDerivAt_id u).sub_const 1).fun_pow 2) (pow_ne_zero 2 hu1)
  have d2 :
      HasDerivAt (fun t : ℝ ↦ (3 / 14 : ℝ) * (t - 3) ^ 3 / (t - 1) ^ 3)
        (((3 / 14 : ℝ) * (3 * (u - 3) ^ (3 - 1) * 1) * (u - 1) ^ 3 -
            (3 / 14 : ℝ) * (u - 3) ^ 3 * (3 * (u - 1) ^ (3 - 1) * 1)) / ((u - 1) ^ 3) ^ 2) u :=
    ((((hasDerivAt_id u).sub_const 3).fun_pow 3).const_mul (3 / 14 : ℝ)).fun_div
      (((hasDerivAt_id u).sub_const 1).fun_pow 3) (pow_ne_zero 3 hu1)
  have d3 :
      HasDerivAt (fun t : ℝ ↦ riDeltaL / (t - 1))
        ((0 * (u - 1) - riDeltaL * 1) / (u - 1) ^ 2) u :=
    (hasDerivAt_const u riDeltaL).fun_div ((hasDerivAt_id u).sub_const 1) hu1
  have hcomb := ((d1.add d2).const_mul riM).sub d3
  refine hcomb.congr_deriv ?_
  unfold numU2''
  field_simp [hu1]
  ring

private lemma hasDerivAt_numU2_sub_one {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t : ℝ ↦ numU2 (t - 1)) (numU2' (s - 1)) s := by
  convert (hasDerivAt_numU2 (s := s - 1) (by linarith)).comp s ((hasDerivAt_id' s).sub_const 1) using 1
  · rfl
  · rw [mul_one]

private lemma hasDerivAt_numU2'_sub_one {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t : ℝ ↦ numU2' (t - 1)) (numU2'' (s - 1)) s := by
  convert (hasDerivAt_numU2' (u := s - 1) (by linarith)).comp s ((hasDerivAt_id' s).sub_const 1) using 1
  · rfl
  · rw [mul_one]

private noncomputable def gL (s : ℝ) : ℝ := phiU2 (s - 1)
private noncomputable def gL' (s : ℝ) : ℝ :=
  (numU2' (s - 1) * (s - 1) - numU2 (s - 1)) / (s - 1) ^ 2
private noncomputable def gL'' (s : ℝ) : ℝ :=
  (numU2'' (s - 1) * (s - 1) ^ 2 - 2 * numU2' (s - 1) * (s - 1) + 2 * numU2 (s - 1)) /
    (s - 1) ^ 3

private lemma gL_convexOn : ConvexOn ℝ (Set.Icc 4 5) gL := by
  have hcont : ContinuousOn gL (Set.Icc 4 5) := by
    refine phiU2_continuousOn.comp (continuous_id.sub continuous_const).continuousOn ?_
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hderiv1 :
      ∀ s ∈ interior (Set.Icc (4 : ℝ) 5),
        HasDerivWithinAt gL (gL' s) (interior (Set.Icc 4 5)) s := by
    rw [interior_Icc]
    intro s hs
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    have hnum := hasDerivAt_numU2_sub_one (s := s) (by linarith [hs.1])
    have hd :
        HasDerivAt (fun t : ℝ ↦ numU2 (t - 1) / (t - 1))
          ((numU2' (s - 1) * (s - 1) - numU2 (s - 1) * 1) / (s - 1) ^ 2) s :=
      hnum.fun_div ((hasDerivAt_id' s).sub_const 1) hs1
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    unfold gL'
    ring
  have hderiv2 :
      ∀ s ∈ interior (Set.Icc (4 : ℝ) 5),
        HasDerivWithinAt gL' (gL'' s) (interior (Set.Icc 4 5)) s := by
    rw [interior_Icc]
    intro s hs
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1]
    have hnum := hasDerivAt_numU2_sub_one (s := s) (by linarith [hs.1])
    have hnum' := hasDerivAt_numU2'_sub_one (s := s) (by linarith [hs.1])
    have htop :
        HasDerivAt (fun t : ℝ ↦ numU2' (t - 1) * (t - 1) - numU2 (t - 1))
          ((numU2'' (s - 1) * (s - 1) + numU2' (s - 1) * 1) - numU2' (s - 1)) s :=
      (hnum'.fun_mul ((hasDerivAt_id' s).sub_const 1)).fun_sub hnum
    have hbot : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (s - 1) ^ (2 - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).fun_pow 2
    have hd := htop.fun_div hbot (pow_ne_zero 2 hs1)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    unfold gL''
    set A := numU2'' (s - 1)
    set B := numU2' (s - 1)
    set C := numU2 (s - 1)
    field_simp [hs1]
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 4 5) hcont hderiv1 hderiv2 ?_
  rw [interior_Icc]
  intro s hs
  unfold gL''
  have hs1_pos : 0 < s - 1 := by linarith [hs.1]
  have hs2_pos : 0 < s - 2 := by linarith [hs.1]
  refine div_nonneg ?_ (pow_nonneg hs1_pos.le 3)
  have hHpp_nonneg : 0 ≤ numU2'' (s - 1) := by
    unfold numU2''
    obtain ⟨hM_lo, _⟩ := riM_tight_bounds
    obtain ⟨hdL_lo, _⟩ := riDeltaL_tight_bounds
    have h1 : 0 ≤ 4 - 2 * (s - 1 - 3) := by linarith [hs.2]
    have h2 : 0 ≤ (s - 1 - 3) ^ 2 := sq_nonneg _
    have h3 : 0 < s - 1 - 1 := by linarith [hs.1]
    positivity
  have hH_ge : s - 1 ≤ numU2 (s - 1) := by
    have hge := phiU2_ge_one_and_anti.1 (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    unfold phiU2 at hge
    rwa [one_le_div hs1_pos] at hge
  have hHp_le : numU2' (s - 1) ≤ 1 := by
    have h1 := numU2_deriv_le_phiL1 (s := s - 1) (by linarith [hs.1]) (by linarith [hs.2])
    have h2 := phiL1_le_one_and_mono.1 (s - 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [show s - 1 - 1 = s - 2 by ring] at h1
    linarith
  have hdiff_nn : 0 ≤ numU2 (s - 1) - numU2' (s - 1) * (s - 1) := by
    have h1 : numU2' (s - 1) * (s - 1) ≤ 1 * (s - 1) :=
      mul_le_mul_of_nonneg_right hHp_le hs1_pos.le
    linarith
  have hterm1 : 0 ≤ numU2'' (s - 1) * (s - 1) ^ 2 :=
    mul_nonneg hHpp_nonneg (sq_nonneg (s - 1))
  linarith

private noncomputable def expGridLo (k : ℕ) : ℝ :=
  let t := (23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16)
  (expNegPoly (-t / 4) - (t / 4) ^ 8 * (9 / 322560)) ^ 4

private noncomputable def logGridLo (j : ℕ) : ℝ :=
  let t := (j : ℝ) / 16
  let u := t / (2 + t)
  logOneAddPoly u - 2 * u ^ 9 / (1 - u)

private noncomputable def logGridHi (j : ℕ) : ℝ :=
  let t := (j : ℝ) / 16
  let u := t / (2 + t)
  logOneAddPoly u + 2 * u ^ 9 / (1 - u)

private lemma expGridLo_le {k : ℕ} (hk : k < 8)
    (hnonneg :
      0 ≤ expNegPoly (-((23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16)) / 4) -
        ((23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16) / 4) ^ 8 * (9 / 322560)) :
    expGridLo k ≤ Real.exp (-(23 / 10 : ℝ) * ((4 + (2 * (k : ℝ) + 1) / 16) - 4)) := by
  have hk_real : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hk
  have ht0 : 0 ≤ (23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16) := by positivity
  have ht4 : (23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16) ≤ 4 := by nlinarith
  have hb := (exp_neg_bounds_of_nonneg_le_four ht0 ht4).1
  rw [max_eq_right hnonneg] at hb
  unfold expGridLo
  convert hb using 2
  ring

private lemma logGrid_bounds {j : ℕ} (hj : j ≤ 8) :
    logGridLo j ≤ Real.log (1 + (j : ℝ) / 16) ∧
    Real.log (1 + (j : ℝ) / 16) ≤ logGridHi j := by
  have hj_real : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  have ht0 : 0 ≤ (j : ℝ) / 16 := by positivity
  have ht1 : (j : ℝ) / 16 ≤ 1 / 2 := by linarith
  exact log_one_add_bounds ht0 ht1

private lemma logGrid_bounds_succ {k : ℕ} (hk : k < 8) :
    logGridLo (k + 1) ≤ Real.log (1 + ((k : ℝ) + 1) / 16) ∧
    Real.log (1 + ((k : ℝ) + 1) / 16) ≤ logGridHi (k + 1) := by
  have hb := logGrid_bounds (j := k + 1) (by omega)
  rwa [Nat.cast_add, Nat.cast_one] at hb

private lemma one_add_riQ4_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ 1 + riQ4 x := by
  have hge := phiU2_ge_one_and_anti.1 (x + 3) ⟨by linarith, by linarith⟩
  unfold phiU2 numU2 at hge
  have hpos : 0 < x + 3 := by linarith
  rw [one_le_div hpos, show x + 3 - 3 = x by ring] at hge
  obtain ⟨hM_lo, _⟩ := riM_tight_bounds
  obtain ⟨hdL_lo, _⟩ := riDeltaL_tight_bounds
  have hlog_nn : 0 ≤ Real.log ((x + 3 - 1) / 2) := Real.log_nonneg (by linarith)
  nlinarith

private lemma upper_subinterval_check {k : ℕ} (hk : k < 8)
    (hnonneg :
      0 ≤ expNegPoly (-((23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16)) / 4) -
        ((23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16) / 4) ^ 8 * (9 / 322560))
    (hcheck_a :
      1 + ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 2) * (-1 / 16) -
            (1 / 40 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 1)) *
          expGridLo k ≤
        ((359139 / 100000 : ℝ) * ((0.6931471803 : ℝ) + logGridLo k) - (4556 / 100000 : ℝ)) /
          (3 + (k : ℝ) / 8))
    (hcheck_b :
      1 + ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 2) * (1 / 16) -
            (1 / 40 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 1)) *
          expGridLo k ≤
        ((359139 / 100000 : ℝ) * ((0.6931471803 : ℝ) + logGridLo (k + 1)) - (4556 / 100000 : ℝ)) /
          (3 + ((k : ℝ) + 1) / 8)) :
    ∀ s ∈ Set.Icc (4 + (k : ℝ) / 8) (4 + ((k : ℝ) + 1) / 8), fU s ≤ gU s := by
  let a : ℝ := 4 + (k : ℝ) / 8
  let b : ℝ := 4 + ((k : ℝ) + 1) / 8
  let m : ℝ := 4 + (2 * (k : ℝ) + 1) / 16
  have ham : a < m := by dsimp [a, m]; linarith
  have hmb : m < b := by dsimp [m, b]; linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_real : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hk
  have ha4 : 4 ≤ a := by dsimp [a]; linarith
  have hb5 : b ≤ 5 := by dsimp [b]; linarith
  have hf_cont : ContinuousOn fU (Set.Icc a b) :=
    fun s _ ↦ hasDerivAt_fU.continuousAt.continuousWithinAt
  have hf_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt fU (fU' s) s := fun s _ ↦ hasDerivAt_fU
  have hf'_anti : AntitoneOn fU' (Set.Ioo a b) :=
    fU'_antitoneOn.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha4 hb5))
  have hg_concave : ConcaveOn ℝ (Set.Icc a b) gU :=
    gU_concaveOn.subset (Set.Icc_subset_Icc ha4 hb5) (convex_Icc a b)
  have he : expGridLo k ≤ Real.exp (-(23 / 10 : ℝ) * (m - 4)) := expGridLo_le hk hnonneg
  obtain ⟨hM_lo, _⟩ := riM_tight_bounds
  obtain ⟨_, hdL_hi⟩ := riDeltaL_tight_bounds
  have h2_lo := Real.log_two_gt_d9
  have hlog_eq : ∀ y : ℝ, 4 ≤ y → Real.log (y - 2) = Real.log 2 + Real.log (1 + (y - 4) / 2) := by
    intro y hy
    have h1 : 0 < 1 + (y - 4) / 2 := by linarith
    have h2 : y - 2 = 2 * (1 + (y - 4) / 2) := by ring
    rw [h2, Real.log_mul (by norm_num) h1.ne']
  have hm4 : 4 ≤ m := by dsimp [m]; linarith
  have hc_neg_a :
      (23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (-1 / 16) -
        (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1) ≤ 0 := by
    linarith
  have hc_neg_b :
      (23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (1 / 16) -
        (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1) ≤ 0 := by
    linarith
  have hfa : fU m + fU' m * (a - m) ≤ gU a := by
    have htan :
        fU m + fU' m * (a - m) =
          1 + ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (a - m) -
                (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * Real.exp (-(23 / 10 : ℝ) * (m - 4)) := by
      unfold fU fU'; ring
    have htan_le :
        fU m + fU' m * (a - m) ≤
          1 + ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (-1 / 16) -
                (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * expGridLo k := by
      rw [htan, show a - m = (-1 / 16 : ℝ) by dsimp [a, m]; ring]
      exact add_le_add_right (mul_le_mul_of_nonpos_left he hc_neg_a) 1
    have hla := (logGrid_bounds (j := k) (by omega)).1
    have hg_ge :
        ((359139 / 100000 : ℝ) * ((0.6931471803 : ℝ) + logGridLo k) - (4556 / 100000 : ℝ)) /
          (3 + (k : ℝ) / 8) ≤ gU a := by
      unfold gU phiL1 numL1
      rw [show a - 1 - 1 = a - 2 by ring, hlog_eq a ha4,
        show (a - 4) / 2 = (k : ℝ) / 16 by dsimp [a]; ring,
        show a - 1 = 3 + (k : ℝ) / 8 by dsimp [a]; ring]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hlog_pos : 0 ≤ Real.log 2 + Real.log (1 + (k : ℝ) / 16) := by
        have h1 : 0 ≤ Real.log (1 + (k : ℝ) / 16) := Real.log_nonneg (by linarith)
        linarith
      have h1 : (359139 / 100000 : ℝ) * (Real.log 2 + Real.log (1 + (k : ℝ) / 16)) ≤
          riM * (Real.log 2 + Real.log (1 + (k : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_right hM_lo hlog_pos
      have h2 : (359139 / 100000 : ℝ) * ((0.6931471803 : ℝ) + logGridLo k) ≤
          (359139 / 100000 : ℝ) * (Real.log 2 + Real.log (1 + (k : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_left (add_le_add h2_lo.le hla) (by norm_num)
      exact sub_le_sub (h2.trans h1) hdL_hi
    exact htan_le.trans (hcheck_a.trans hg_ge)
  have hfb : fU m + fU' m * (b - m) ≤ gU b := by
    have htan :
        fU m + fU' m * (b - m) =
          1 + ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (b - m) -
                (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * Real.exp (-(23 / 10 : ℝ) * (m - 4)) := by
      unfold fU fU'; ring
    have htan_le :
        fU m + fU' m * (b - m) ≤
          1 + ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (1 / 16) -
                (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * expGridLo k := by
      rw [htan, show b - m = (1 / 16 : ℝ) by dsimp [b, m]; ring]
      exact add_le_add_right (mul_le_mul_of_nonpos_left he hc_neg_b) 1
    have hlb := (logGrid_bounds_succ hk).1
    have hg_ge :
        ((359139 / 100000 : ℝ) * ((0.6931471803 : ℝ) + logGridLo (k + 1)) - (4556 / 100000 : ℝ)) /
          (3 + ((k : ℝ) + 1) / 8) ≤ gU b := by
      unfold gU phiL1 numL1
      rw [show b - 1 - 1 = b - 2 by ring, hlog_eq b (by linarith),
        show (b - 4) / 2 = ((k : ℝ) + 1) / 16 by dsimp [b]; ring,
        show b - 1 = 3 + ((k : ℝ) + 1) / 8 by dsimp [b]; ring]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hlog_pos : 0 ≤ Real.log 2 + Real.log (1 + ((k : ℝ) + 1) / 16) := by
        have h1 : 0 ≤ Real.log (1 + ((k : ℝ) + 1) / 16) := Real.log_nonneg (by linarith)
        linarith
      have h1 : (359139 / 100000 : ℝ) * (Real.log 2 + Real.log (1 + ((k : ℝ) + 1) / 16)) ≤
          riM * (Real.log 2 + Real.log (1 + ((k : ℝ) + 1) / 16)) :=
        mul_le_mul_of_nonneg_right hM_lo hlog_pos
      have h2 : (359139 / 100000 : ℝ) * ((0.6931471803 : ℝ) + logGridLo (k + 1)) ≤
          (359139 / 100000 : ℝ) * (Real.log 2 + Real.log (1 + ((k : ℝ) + 1) / 16)) :=
        mul_le_mul_of_nonneg_left (add_le_add h2_lo.le hlb) (by norm_num)
      exact sub_le_sub (h2.trans h1) hdL_hi
    exact htan_le.trans (hcheck_b.trans hg_ge)
  exact concave_tangent_le_concave_secant ham hmb hf_cont hf_deriv hf'_anti hg_concave hfa hfb

private lemma lower_subinterval_check {k : ℕ} (hk : k < 8)
    (hnonneg :
      0 ≤ expNegPoly (-((23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16)) / 4) -
        ((23 / 10 : ℝ) * ((2 * (k : ℝ) + 1) / 16) / 4) ^ 8 * (9 / 322560))
    (hcheck_a :
      ((359140 / 100000 : ℝ) *
          (1 + ((5 / 7 : ℝ) * logGridHi k + (3 / 14 : ℝ) * ((k : ℝ) / 8) +
            (10 / 7 : ℝ) / (2 + (k : ℝ) / 8) + (6 / 7 : ℝ) / (2 + (k : ℝ) / 8) ^ 2 - 13 / 14)) -
          (4554 / 100000 : ℝ) * logGridLo k) / (3 + (k : ℝ) / 8) ≤
        1 - ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 2) * (-1 / 16) -
              (1 / 40 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 1)) *
            expGridLo k)
    (hcheck_b :
      ((359140 / 100000 : ℝ) *
          (1 + ((5 / 7 : ℝ) * logGridHi (k + 1) + (3 / 14 : ℝ) * (((k : ℝ) + 1) / 8) +
            (10 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) +
            (6 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) ^ 2 - 13 / 14)) -
          (4554 / 100000 : ℝ) * logGridLo (k + 1)) / (3 + ((k : ℝ) + 1) / 8) ≤
        1 - ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 2) * (1 / 16) -
              (1 / 40 : ℝ) * ((23 / 10 : ℝ) * (4 + (2 * (k : ℝ) + 1) / 16) - 1)) *
            expGridLo k) :
    ∀ s ∈ Set.Icc (4 + (k : ℝ) / 8) (4 + ((k : ℝ) + 1) / 8), gL s ≤ fL s := by
  let a : ℝ := 4 + (k : ℝ) / 8
  let b : ℝ := 4 + ((k : ℝ) + 1) / 8
  let m : ℝ := 4 + (2 * (k : ℝ) + 1) / 16
  have ham : a < m := by dsimp [a, m]; linarith
  have hmb : m < b := by dsimp [m, b]; linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_real : (k : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hk
  have ha4 : 4 ≤ a := by dsimp [a]; linarith
  have hb5 : b ≤ 5 := by dsimp [b]; linarith
  have hf_cont : ContinuousOn fL (Set.Icc a b) :=
    fun s _ ↦ ((hasDerivAt_const s 2).sub hasDerivAt_fU).continuousAt.continuousWithinAt
  have hf_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt fL (fL' s) s := fun s _ ↦ by
    unfold fL fL'
    exact ((hasDerivAt_const s 2).sub hasDerivAt_fU).congr_deriv (by ring)
  have hf'_mono : MonotoneOn fL' (Set.Ioo a b) :=
    fL'_monotoneOn.mono (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha4 hb5))
  have hg_convex : ConvexOn ℝ (Set.Icc a b) gL :=
    gL_convexOn.subset (Set.Icc_subset_Icc ha4 hb5) (convex_Icc a b)
  have he : expGridLo k ≤ Real.exp (-(23 / 10 : ℝ) * (m - 4)) := expGridLo_le hk hnonneg
  obtain ⟨_, hM_hi⟩ := riM_tight_bounds
  obtain ⟨hdL_lo, _⟩ := riDeltaL_tight_bounds
  have hm4 : 4 ≤ m := by dsimp [m]; linarith
  have hc_neg_a :
      (23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (-1 / 16) -
        (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1) ≤ 0 := by
    linarith
  have hc_neg_b :
      (23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (1 / 16) -
        (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1) ≤ 0 := by
    linarith
  have hga : gL a ≤ fL m + fL' m * (a - m) := by
    have htan :
        fL m + fL' m * (a - m) =
          1 - ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (a - m) -
                (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * Real.exp (-(23 / 10 : ℝ) * (m - 4)) := by
      unfold fL fL' fU fU'; ring
    have htan_ge :
        1 - ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (-1 / 16) -
              (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * expGridLo k ≤
          fL m + fL' m * (a - m) := by
      rw [htan, show a - m = (-1 / 16 : ℝ) by dsimp [a, m]; ring]
      exact sub_le_sub_left (mul_le_mul_of_nonpos_left he hc_neg_a) 1
    obtain ⟨hla_lo, hla_hi⟩ := logGrid_bounds (j := k) (by omega)
    have hg_le :
        gL a ≤
          ((359140 / 100000 : ℝ) *
              (1 + ((5 / 7 : ℝ) * logGridHi k + (3 / 14 : ℝ) * ((k : ℝ) / 8) +
                (10 / 7 : ℝ) / (2 + (k : ℝ) / 8) + (6 / 7 : ℝ) / (2 + (k : ℝ) / 8) ^ 2 - 13 / 14)) -
              (4554 / 100000 : ℝ) * logGridLo k) / (3 + (k : ℝ) / 8) := by
      unfold gL phiU2 numU2
      rw [show a - 1 - 3 = (k : ℝ) / 8 by dsimp [a]; ring,
        show (a - 1 - 1) / 2 = 1 + (k : ℝ) / 16 by dsimp [a]; ring,
        show a - 1 = 3 + (k : ℝ) / 8 by dsimp [a]; ring]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hQp : 0 ≤ 1 + riQ4 ((k : ℝ) / 8) := one_add_riQ4_nonneg (by linarith) (by linarith)
      have hQ_le :
          1 + riQ4 ((k : ℝ) / 8) ≤
            1 + ((5 / 7 : ℝ) * logGridHi k + (3 / 14 : ℝ) * ((k : ℝ) / 8) +
              (10 / 7 : ℝ) / (2 + (k : ℝ) / 8) + (6 / 7 : ℝ) / (2 + (k : ℝ) / 8) ^ 2 - 13 / 14) := by
        unfold riQ4
        rw [show (2 + (k : ℝ) / 8) / 2 = 1 + (k : ℝ) / 16 by ring]
        gcongr
      have hmul1 :
          riM * (1 + riQ4 ((k : ℝ) / 8)) ≤
            (359140 / 100000 : ℝ) *
              (1 + ((5 / 7 : ℝ) * logGridHi k + (3 / 14 : ℝ) * ((k : ℝ) / 8) +
                (10 / 7 : ℝ) / (2 + (k : ℝ) / 8) + (6 / 7 : ℝ) / (2 + (k : ℝ) / 8) ^ 2 - 13 / 14)) :=
        mul_le_mul hM_hi hQ_le hQp (by norm_num)
      have hlog_nn : 0 ≤ Real.log (1 + (k : ℝ) / 16) := Real.log_nonneg (by linarith)
      have hmul2 :
          (4554 / 100000 : ℝ) * logGridLo k ≤ riDeltaL * Real.log (1 + (k : ℝ) / 16) :=
        (mul_le_mul_of_nonneg_left hla_lo (by norm_num)).trans
          (mul_le_mul_of_nonneg_right hdL_lo hlog_nn)
      exact sub_le_sub hmul1 hmul2
    exact hg_le.trans (hcheck_a.trans htan_ge)
  have hgb : gL b ≤ fL m + fL' m * (b - m) := by
    have htan :
        fL m + fL' m * (b - m) =
          1 - ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (b - m) -
                (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * Real.exp (-(23 / 10 : ℝ) * (m - 4)) := by
      unfold fL fL' fU fU'; ring
    have htan_ge :
        1 - ((23 / 400 : ℝ) * ((23 / 10 : ℝ) * m - 2) * (1 / 16) -
              (1 / 40 : ℝ) * ((23 / 10 : ℝ) * m - 1)) * expGridLo k ≤
          fL m + fL' m * (b - m) := by
      rw [htan, show b - m = (1 / 16 : ℝ) by dsimp [b, m]; ring]
      exact sub_le_sub_left (mul_le_mul_of_nonpos_left he hc_neg_b) 1
    obtain ⟨hlb_lo, hlb_hi⟩ := logGrid_bounds_succ hk
    have hg_le :
        gL b ≤
          ((359140 / 100000 : ℝ) *
              (1 + ((5 / 7 : ℝ) * logGridHi (k + 1) + (3 / 14 : ℝ) * (((k : ℝ) + 1) / 8) +
                (10 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) +
                (6 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) ^ 2 - 13 / 14)) -
              (4554 / 100000 : ℝ) * logGridLo (k + 1)) / (3 + ((k : ℝ) + 1) / 8) := by
      unfold gL phiU2 numU2
      rw [show b - 1 - 3 = ((k : ℝ) + 1) / 8 by dsimp [b]; ring,
        show (b - 1 - 1) / 2 = 1 + ((k : ℝ) + 1) / 16 by dsimp [b]; ring,
        show b - 1 = 3 + ((k : ℝ) + 1) / 8 by dsimp [b]; ring]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hQp : 0 ≤ 1 + riQ4 (((k : ℝ) + 1) / 8) :=
        one_add_riQ4_nonneg (by linarith) (by linarith)
      have hQ_le :
          1 + riQ4 (((k : ℝ) + 1) / 8) ≤
            1 + ((5 / 7 : ℝ) * logGridHi (k + 1) + (3 / 14 : ℝ) * (((k : ℝ) + 1) / 8) +
              (10 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) +
              (6 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) ^ 2 - 13 / 14) := by
        unfold riQ4
        rw [show (2 + ((k : ℝ) + 1) / 8) / 2 = 1 + ((k : ℝ) + 1) / 16 by ring]
        gcongr
      have hmul1 :
          riM * (1 + riQ4 (((k : ℝ) + 1) / 8)) ≤
            (359140 / 100000 : ℝ) *
              (1 + ((5 / 7 : ℝ) * logGridHi (k + 1) + (3 / 14 : ℝ) * (((k : ℝ) + 1) / 8) +
                (10 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) +
                (6 / 7 : ℝ) / (2 + ((k : ℝ) + 1) / 8) ^ 2 - 13 / 14)) :=
        mul_le_mul hM_hi hQ_le hQp (by norm_num)
      have hlog_nn : 0 ≤ Real.log (1 + ((k : ℝ) + 1) / 16) := Real.log_nonneg (by linarith)
      have hmul2 :
          (4554 / 100000 : ℝ) * logGridLo (k + 1) ≤
            riDeltaL * Real.log (1 + ((k : ℝ) + 1) / 16) :=
        (mul_le_mul_of_nonneg_left hlb_lo (by norm_num)).trans
          (mul_le_mul_of_nonneg_right hdL_lo hlog_nn)
      exact sub_le_sub hmul1 hmul2
    exact hg_le.trans (hcheck_b.trans htan_ge)
  exact convex_secant_le_convex_tangent ham hmb hg_convex hf_cont hf_deriv hf'_mono hga hgb

private lemma fU_le_gU_Icc_4_5 : ∀ s ∈ Set.Icc (4 : ℝ) 5, fU s ≤ gU s := by
  intro s hs
  have h0 : ∀ s ∈ Set.Icc (4 : ℝ) (33 / 8), fU s ≤ gU s := by
    convert upper_subinterval_check (k := 0) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  have h1 : ∀ s ∈ Set.Icc (33 / 8 : ℝ) (17 / 4), fU s ≤ gU s := by
    convert upper_subinterval_check (k := 1) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  have h2 : ∀ s ∈ Set.Icc (17 / 4 : ℝ) (35 / 8), fU s ≤ gU s := by
    convert upper_subinterval_check (k := 2) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  have h3 : ∀ s ∈ Set.Icc (35 / 8 : ℝ) (9 / 2), fU s ≤ gU s := by
    convert upper_subinterval_check (k := 3) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  have h4 : ∀ s ∈ Set.Icc (9 / 2 : ℝ) (37 / 8), fU s ≤ gU s := by
    convert upper_subinterval_check (k := 4) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  have h5 : ∀ s ∈ Set.Icc (37 / 8 : ℝ) (19 / 4), fU s ≤ gU s := by
    convert upper_subinterval_check (k := 5) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  have h6 : ∀ s ∈ Set.Icc (19 / 4 : ℝ) (39 / 8), fU s ≤ gU s := by
    convert upper_subinterval_check (k := 6) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  have h7 : ∀ s ∈ Set.Icc (39 / 8 : ℝ) 5, fU s ≤ gU s := by
    convert upper_subinterval_check (k := 7) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logOneAddPoly; norm_num) using 2; norm_num
  rcases le_or_gt s (9 / 2) with hs4 | hs4
  · rcases le_or_gt s (17 / 4) with hs2 | hs2
    · rcases le_or_gt s (33 / 8) with hs1 | hs1
      · exact h0 s ⟨hs.1, hs1⟩
      · exact h1 s ⟨hs1.le, hs2⟩
    · rcases le_or_gt s (35 / 8) with hs3 | hs3
      · exact h2 s ⟨hs2.le, hs3⟩
      · exact h3 s ⟨hs3.le, hs4⟩
  · rcases le_or_gt s (19 / 4) with hs6 | hs6
    · rcases le_or_gt s (37 / 8) with hs5 | hs5
      · exact h4 s ⟨hs4.le, hs5⟩
      · exact h5 s ⟨hs5.le, hs6⟩
    · rcases le_or_gt s (39 / 8) with hs7 | hs7
      · exact h6 s ⟨hs6.le, hs7⟩
      · exact h7 s ⟨hs7.le, hs.2⟩

private lemma gL_le_fL_Icc_4_5 : ∀ s ∈ Set.Icc (4 : ℝ) 5, gL s ≤ fL s := by
  intro s hs
  have h0 : ∀ s ∈ Set.Icc (4 : ℝ) (33 / 8), gL s ≤ fL s := by
    convert lower_subinterval_check (k := 0) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  have h1 : ∀ s ∈ Set.Icc (33 / 8 : ℝ) (17 / 4), gL s ≤ fL s := by
    convert lower_subinterval_check (k := 1) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  have h2 : ∀ s ∈ Set.Icc (17 / 4 : ℝ) (35 / 8), gL s ≤ fL s := by
    convert lower_subinterval_check (k := 2) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  have h3 : ∀ s ∈ Set.Icc (35 / 8 : ℝ) (9 / 2), gL s ≤ fL s := by
    convert lower_subinterval_check (k := 3) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  have h4 : ∀ s ∈ Set.Icc (9 / 2 : ℝ) (37 / 8), gL s ≤ fL s := by
    convert lower_subinterval_check (k := 4) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  have h5 : ∀ s ∈ Set.Icc (37 / 8 : ℝ) (19 / 4), gL s ≤ fL s := by
    convert lower_subinterval_check (k := 5) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  have h6 : ∀ s ∈ Set.Icc (19 / 4 : ℝ) (39 / 8), gL s ≤ fL s := by
    convert lower_subinterval_check (k := 6) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  have h7 : ∀ s ∈ Set.Icc (39 / 8 : ℝ) 5, gL s ≤ fL s := by
    convert lower_subinterval_check (k := 7) (by norm_num)
      (by unfold expNegPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num)
      (by unfold expGridLo expNegPoly logGridLo logGridHi logOneAddPoly; norm_num) using 2; norm_num
  rcases le_or_gt s (9 / 2) with hs4 | hs4
  · rcases le_or_gt s (17 / 4) with hs2 | hs2
    · rcases le_or_gt s (33 / 8) with hs1 | hs1
      · exact h0 s ⟨hs.1, hs1⟩
      · exact h1 s ⟨hs1.le, hs2⟩
    · rcases le_or_gt s (35 / 8) with hs3 | hs3
      · exact h2 s ⟨hs2.le, hs3⟩
      · exact h3 s ⟨hs3.le, hs4⟩
  · rcases le_or_gt s (19 / 4) with hs6 | hs6
    · rcases le_or_gt s (37 / 8) with hs5 | hs5
      · exact h4 s ⟨hs4.le, hs5⟩
      · exact h5 s ⟨hs5.le, hs6⟩
    · rcases le_or_gt s (39 / 8) with hs7 | hs7
      · exact h6 s ⟨hs6.le, hs7⟩
      · exact h7 s ⟨hs7.le, hs.2⟩

private lemma uIcc_subset_Ici_of_le {A a b : ℝ} (ha : A ≤ a) (hb : A ≤ b) :
    Set.uIcc a b ⊆ Set.Ici A :=
  fun _ hx ↦ le_trans (le_min ha hb) hx.1

private lemma paste_le_integral {F g : ℝ → ℝ} {A k : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici A))
    (h1 : ∀ a b : ℝ, A ≤ a → a ≤ b → b ≤ k → F b - F a ≤ ∫ t in a..b, g t)
    (h2 : ∀ a b : ℝ, k ≤ a → a ≤ b → F b - F a ≤ ∫ t in a..b, g t)
    {a b : ℝ} (ha : A ≤ a) (hab : a ≤ b) :
    F b - F a ≤ ∫ t in a..b, g t := by
  rcases le_or_gt b k with hbk | hkb
  · exact h1 a b ha hab hbk
  · rcases le_or_gt k a with hka | hak
    · exact h2 a b hka hab
    · have hac : IntervalIntegrable g MeasureTheory.volume a k :=
        (hg_cont.mono (uIcc_subset_Ici_of_le ha (ha.trans hak.le))).intervalIntegrable
      have hcb : IntervalIntegrable g MeasureTheory.volume k b :=
        (hg_cont.mono (uIcc_subset_Ici_of_le (ha.trans hak.le) (ha.trans hab))).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hac hcb
      have p1 := h1 a k ha hak.le le_rfl
      have p2 := h2 k b le_rfl hkb.le
      linarith

private lemma paste_integral_le {F g : ℝ → ℝ} {A k : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici A))
    (h1 : ∀ a b : ℝ, A ≤ a → a ≤ b → b ≤ k → ∫ t in a..b, g t ≤ F b - F a)
    (h2 : ∀ a b : ℝ, k ≤ a → a ≤ b → ∫ t in a..b, g t ≤ F b - F a)
    {a b : ℝ} (ha : A ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, g t ≤ F b - F a := by
  rcases le_or_gt b k with hbk | hkb
  · exact h1 a b ha hab hbk
  · rcases le_or_gt k a with hka | hak
    · exact h2 a b hka hab
    · have hac : IntervalIntegrable g MeasureTheory.volume a k :=
        (hg_cont.mono (uIcc_subset_Ici_of_le ha (ha.trans hak.le))).intervalIntegrable
      have hcb : IntervalIntegrable g MeasureTheory.volume k b :=
        (hg_cont.mono (uIcc_subset_Ici_of_le (ha.trans hak.le) (ha.trans hab))).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hac hcb
      have p1 := h1 a k ha hak.le le_rfl
      have p2 := h2 k b le_rfl hkb.le
      linarith

/-- **A2_01e1.3 (Exact Integral Buchstab Differential Inequalities for `riPhiUpper` / `riPhiLower`)**:
For every `3 ≤ a ≤ b`, `b Φ⁺(b) - a Φ⁺(a) ≤ ∫_a^b Φ⁻(t - 1) dt`;
for every `2 ≤ a ≤ b`, `∫_a^b Φ⁺(t - 1) dt ≤ b Φ⁻(b) - a Φ⁻(a)`. -/
theorem riPhi_integral_inequalities :
    (∀ a b : ℝ, 3 ≤ a → a ≤ b →
      b * riPhiUpper b - a * riPhiUpper a ≤ ∫ t in a..b, riPhiLower (t - 1)) ∧
    (∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, riPhiUpper (t - 1) ≤ b * riPhiLower b - a * riPhiLower a) := by
  obtain ⟨hU_cont, _, _, hL_cont, _, _⟩ := riPhi_continuous_mono_and_range
  have hgL_cont3 : ContinuousOn (fun t : ℝ ↦ riPhiLower (t - 1)) (Set.Ici 3) :=
    hL_cont.comp (continuous_id.sub continuous_const).continuousOn fun t (ht : 3 ≤ t) ↦
      show (2 : ℝ) ≤ t - 1 by linarith
  have hgU_cont2 : ContinuousOn (fun t : ℝ ↦ riPhiUpper (t - 1)) (Set.Ici 2) :=
    hU_cont.comp (continuous_id.sub continuous_const).continuousOn fun t (ht : 2 ≤ t) ↦
      show (1 : ℝ) ≤ t - 1 by linarith
  have hfU_cont : Continuous fU := continuous_iff_continuousAt.mpr fun _ ↦ hasDerivAt_fU.continuousAt
  have hfL_cont : Continuous fL := continuous_const.sub hfU_cont
  have hU_34 :
      ∀ a b : ℝ, 3 ≤ a → a ≤ b → b ≤ 4 →
        b * riPhiUpper b - a * riPhiUpper a ≤ ∫ t in a..b, riPhiLower (t - 1) := by
    intro a b ha hab hb
    have hFa : a * riPhiUpper a = numU2 a := by
      rw [riPhiUpper_eq_phiU2 ha (hab.trans hb)]
      unfold phiU2
      field_simp [show a ≠ 0 by linarith]
    have hFb : b * riPhiUpper b = numU2 b := by
      rw [riPhiUpper_eq_phiU2 (ha.trans hab) hb]
      unfold phiU2
      field_simp [show b ≠ 0 by linarith]
    have hint_num : IntervalIntegrable numU2' MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      unfold numU2'
      refine ContinuousOn.sub ?_ (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ (by linarith [ht.1] : 0 < t - 1).ne')
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
      · refine ContinuousOn.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
          ((continuousOn_id.sub continuousOn_const).pow 2) fun t ht ↦
          pow_ne_zero 2 (by linarith [ht.1] : 0 < t - 1).ne'
      · refine ContinuousOn.div (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3))
          ((continuousOn_id.sub continuousOn_const).pow 3) fun t ht ↦
          pow_ne_zero 3 (by linarith [ht.1] : 0 < t - 1).ne'
    have hftc : ∫ t in a..b, numU2' t = numU2 b - numU2 a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_numU2 (by linarith [(Set.uIcc_of_le hab ▸ ht).1])) hint_num
    have hint_L : IntervalIntegrable (fun t : ℝ ↦ riPhiLower (t - 1)) MeasureTheory.volume a b :=
      (hgL_cont3.mono (uIcc_subset_Ici_of_le ha (ha.trans hab))).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hab hint_num hint_L fun t ht ↦ by
      rw [riPhiLower_eq_phiL1 (by linarith [ht.2])]
      exact numU2_deriv_le_phiL1 (by linarith [ht.1]) (by linarith [ht.2])
    linarith [hFa, hFb, hftc]
  have hU_45 :
      ∀ a b : ℝ, 4 ≤ a → a ≤ b → b ≤ 5 →
        b * riPhiUpper b - a * riPhiUpper a ≤ ∫ t in a..b, riPhiLower (t - 1) := by
    intro a b ha hab hb
    rw [riPhiUpper_eq_phiU3 ha, riPhiUpper_eq_phiU3 (ha.trans hab)]
    have hftc : ∫ t in a..b, fU t = b * phiU3 b - a * phiU3 a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ ↦ hasDerivAt_s_mul_phiU3)
        (hfU_cont.intervalIntegrable a b)
    have hint_L : IntervalIntegrable (fun t : ℝ ↦ riPhiLower (t - 1)) MeasureTheory.volume a b :=
      (hgL_cont3.mono (uIcc_subset_Ici_of_le (by linarith) (by linarith))).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hab (hfU_cont.intervalIntegrable a b) hint_L
      fun t ht ↦ by
        rw [riPhiLower_eq_phiL1 (by linarith [ht.2])]
        exact fU_le_gU_Icc_4_5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [hftc]
  have hU_5 :
      ∀ a b : ℝ, 5 ≤ a → a ≤ b →
        b * riPhiUpper b - a * riPhiUpper a ≤ ∫ t in a..b, riPhiLower (t - 1) := by
    intro a b ha hab
    rw [riPhiUpper_eq_phiU3 (by linarith), riPhiUpper_eq_phiU3 (by linarith)]
    have hftc : ∫ t in a..b, fU t = b * phiU3 b - a * phiU3 a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ ↦ hasDerivAt_s_mul_phiU3)
        (hfU_cont.intervalIntegrable a b)
    have hint_L : IntervalIntegrable (fun t : ℝ ↦ riPhiLower (t - 1)) MeasureTheory.volume a b :=
      (hgL_cont3.mono (uIcc_subset_Ici_of_le (by linarith) (by linarith))).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hab (hfU_cont.intervalIntegrable a b) hint_L
      fun t ht ↦ by
        rw [riPhiLower_eq_phiL2 (by linarith [ht.1])]
        unfold fU phiL2
        have hexp_split :
            Real.exp (-(23 / 10 : ℝ) * (t - 1 - 4)) =
              Real.exp (23 / 10 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_split]
        have hexp_lt : Real.exp (23 / 10 : ℝ) ≤ (23 / 10 : ℝ) * t - 1 := by
          have ht5 : 5 ≤ t := by linarith [ht.1]
          linarith [exp_23_div_10_lt]
        have hexp_pos : 0 ≤ Real.exp (-(23 / 10 : ℝ) * (t - 4)) := (Real.exp_pos _).le
        nlinarith
    linarith [hftc]
  have hU_4 :
      ∀ a b : ℝ, 4 ≤ a → a ≤ b →
        b * riPhiUpper b - a * riPhiUpper a ≤ ∫ t in a..b, riPhiLower (t - 1) :=
    fun a b ha hab ↦ paste_le_integral (hgL_cont3.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
      hU_45 hU_5 ha hab
  have hU_all :
      ∀ a b : ℝ, 3 ≤ a → a ≤ b →
        b * riPhiUpper b - a * riPhiUpper a ≤ ∫ t in a..b, riPhiLower (t - 1) :=
    fun a b ha hab ↦ paste_le_integral hgL_cont3 hU_34 hU_4 ha hab
  have hL_24 :
      ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ 4 →
        ∫ t in a..b, riPhiUpper (t - 1) ≤ b * riPhiLower b - a * riPhiLower a := by
    intro a b ha hab hb
    have hFa : a * riPhiLower a = numL1 a := by
      rw [riPhiLower_eq_phiL1 (hab.trans hb)]
      unfold phiL1
      field_simp [show a ≠ 0 by linarith]
    have hFb : b * riPhiLower b = numL1 b := by
      rw [riPhiLower_eq_phiL1 hb]
      unfold phiL1
      field_simp [show b ≠ 0 by linarith]
    have hderiv_numL1 : ∀ t ∈ Set.uIcc a b, HasDerivAt numL1 (riM / (t - 1)) t := by
      intro t ht
      have ht2 : 2 ≤ t := by linarith [(Set.uIcc_of_le hab ▸ ht).1]
      have ht1 : t - 1 ≠ 0 := by linarith
      unfold numL1
      have hlog := ((hasDerivAt_id' t).sub_const 1).log ht1
      exact ((hlog.const_mul riM).sub_const riDeltaL).congr_deriv (by ring)
    have hint_U : IntervalIntegrable (fun t : ℝ ↦ riPhiUpper (t - 1)) MeasureTheory.volume a b :=
      (hgU_cont2.mono (uIcc_subset_Ici_of_le ha (ha.trans hab))).intervalIntegrable
    have hint_d : IntervalIntegrable (fun t : ℝ ↦ riM / (t - 1)) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.div (continuous_id.sub continuous_const).continuousOn fun t ht ↦
        (by linarith [ht.1] : 0 < t - 1).ne'
    have hftc : ∫ t in a..b, riM / (t - 1) = numL1 b - numL1 a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_numL1 hint_d
    have heq : ∫ t in a..b, riPhiUpper (t - 1) = ∫ t in a..b, riM / (t - 1) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      rw [riPhiUpper_eq_phiU1 (by linarith [ht.2])]
      rfl
    linarith [hFa, hFb, hftc, heq]
  have hL_45 :
      ∀ a b : ℝ, 4 ≤ a → a ≤ b → b ≤ 5 →
        ∫ t in a..b, riPhiUpper (t - 1) ≤ b * riPhiLower b - a * riPhiLower a := by
    intro a b ha hab hb
    rw [riPhiLower_eq_phiL2 ha, riPhiLower_eq_phiL2 (ha.trans hab)]
    have hftc : ∫ t in a..b, fL t = b * phiL2 b - a * phiL2 a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ ↦ hasDerivAt_s_mul_phiL2)
        (hfL_cont.intervalIntegrable a b)
    have hint_U : IntervalIntegrable (fun t : ℝ ↦ riPhiUpper (t - 1)) MeasureTheory.volume a b :=
      (hgU_cont2.mono (uIcc_subset_Ici_of_le (by linarith) (by linarith))).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hab hint_U (hfL_cont.intervalIntegrable a b)
      fun t ht ↦ by
        rw [riPhiUpper_eq_phiU2 (by linarith [ht.1]) (by linarith [ht.2])]
        exact gL_le_fL_Icc_4_5 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith [hftc]
  have hL_5 :
      ∀ a b : ℝ, 5 ≤ a → a ≤ b →
        ∫ t in a..b, riPhiUpper (t - 1) ≤ b * riPhiLower b - a * riPhiLower a := by
    intro a b ha hab
    rw [riPhiLower_eq_phiL2 (by linarith), riPhiLower_eq_phiL2 (by linarith)]
    have hftc : ∫ t in a..b, fL t = b * phiL2 b - a * phiL2 a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ ↦ hasDerivAt_s_mul_phiL2)
        (hfL_cont.intervalIntegrable a b)
    have hint_U : IntervalIntegrable (fun t : ℝ ↦ riPhiUpper (t - 1)) MeasureTheory.volume a b :=
      (hgU_cont2.mono (uIcc_subset_Ici_of_le (by linarith) (by linarith))).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hab hint_U (hfL_cont.intervalIntegrable a b)
      fun t ht ↦ by
        rw [riPhiUpper_eq_phiU3 (by linarith [ht.1])]
        unfold fL fU phiU3
        have hexp_split :
            Real.exp (-(23 / 10 : ℝ) * (t - 1 - 4)) =
              Real.exp (23 / 10 : ℝ) * Real.exp (-(23 / 10 : ℝ) * (t - 4)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_split]
        have hexp_lt : Real.exp (23 / 10 : ℝ) ≤ (23 / 10 : ℝ) * t - 1 := by
          have ht5 : 5 ≤ t := by linarith [ht.1]
          linarith [exp_23_div_10_lt]
        have hexp_pos : 0 ≤ Real.exp (-(23 / 10 : ℝ) * (t - 4)) := (Real.exp_pos _).le
        nlinarith
    linarith [hftc]
  have hL_4 :
      ∀ a b : ℝ, 4 ≤ a → a ≤ b →
        ∫ t in a..b, riPhiUpper (t - 1) ≤ b * riPhiLower b - a * riPhiLower a :=
    fun a b ha hab ↦ paste_integral_le (hgU_cont2.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
      hL_45 hL_5 ha hab
  have hL_all :
      ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        ∫ t in a..b, riPhiUpper (t - 1) ≤ b * riPhiLower b - a * riPhiLower a :=
    fun a b ha hab ↦ paste_integral_le hgU_cont2 hL_24 hL_4 ha hab
  exact ⟨hU_all, hL_all⟩


end Andrica
