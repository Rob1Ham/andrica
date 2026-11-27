import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.ZetaValues

/-!
# Exact Pointwise `B₂` Beurling–Selberg Sawtooth Equality & Fourier Expansion (`T95`)

Establishes the exact finite-difference Beurling–Selberg sawtooth approximation identity everywhere on `ℝ`
(including integer discontinuities) and connects `bernoulliTwoFract` directly to Mathlib's `ζ(2)` cosine series:
1. `bernoulliTwoFract`: Periodic second Bernoulli function `B̃₂(u) = (Int.fract u)^2 - Int.fract u + 1 / 6`.
2. `abs_fract_sub_half_sub_bernoulliTwo_diff_eq`: Exact pointwise equality for `Int.fract u - 1 / 2` minus
   `(B̃₂(u + ε) - B̃₂(u - ε)) / (4 * ε)`.
3. `hasSum_cos_div_sq_bernoulliTwoFract`: Exact `1 / (n + 1)^2` cosine series for `Real.pi ^ 2 * bernoulliTwoFract u`.
-/

namespace Andrica

/-- Periodic second Bernoulli function `B̃₂(u) = {u}^2 - {u} + 1/6`. -/
noncomputable def bernoulliTwoFract (u : ℝ) : ℝ :=
  (Int.fract u) ^ 2 - Int.fract u + 1 / 6

private lemma bernoulliTwoFract_add_intCast (u : ℝ) (m : ℤ) :
    bernoulliTwoFract (u + m) = bernoulliTwoFract u := by
  simp [bernoulliTwoFract, Int.fract_add_intCast]

private lemma bernoulliTwoFract_sub_intCast (u : ℝ) (m : ℤ) :
    bernoulliTwoFract (u - m) = bernoulliTwoFract u := by
  simp [bernoulliTwoFract, Int.fract_sub_intCast]

private lemma bernoulliTwoFract_of_mem_Icc {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    bernoulliTwoFract v = v ^ 2 - v + 1 / 6 := by
  rcases eq_or_lt_of_le hv1 with rfl | hv1'
  · simp [bernoulliTwoFract]
  · rw [bernoulliTwoFract, Int.fract_eq_iff.mpr ⟨hv0, hv1', 0, by simp⟩]

private lemma bernoulliTwoFract_of_mem_Icc_neg {v : ℝ} (hv0 : -1 ≤ v) (hv1 : v ≤ 0) :
    bernoulliTwoFract v = (v + 1) ^ 2 - (v + 1) + 1 / 6 := by
  have h : bernoulliTwoFract v = bernoulliTwoFract (v + (1 : ℤ)) :=
    (bernoulliTwoFract_add_intCast v 1).symm
  rw [h]
  push_cast
  exact bernoulliTwoFract_of_mem_Icc (by linarith) (by linarith)

private lemma bernoulliTwoFract_of_mem_Icc_one_two {v : ℝ} (hv0 : 1 ≤ v) (hv1 : v ≤ 2) :
    bernoulliTwoFract v = (v - 1) ^ 2 - (v - 1) + 1 / 6 := by
  have h : bernoulliTwoFract v = bernoulliTwoFract (v - (1 : ℤ)) :=
    (bernoulliTwoFract_sub_intCast v 1).symm
  rw [h]
  push_cast
  exact bernoulliTwoFract_of_mem_Icc (by linarith) (by linarith)

/-- **T95.1 (Exact Pointwise `B₂` Finite-Difference Sawtooth Equality)**:
For every `u : ℝ` and `0 < ε ≤ 1 / 2`, the approximation error of `Int.fract u - 1 / 2` by the symmetric
difference `(B̃₂(u + ε) - B̃₂(u - ε)) / (4 * ε)` equals `ε / 2 - (B̃₂(u + ε) - 2 * B̃₂(u) + B̃₂(u - ε)) / (4 * ε)`
identically at every real point `u` (including integer discontinuities). -/
theorem abs_fract_sub_half_sub_bernoulliTwo_diff_eq (u : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    |(Int.fract u - 1 / 2) - (bernoulliTwoFract (u + ε) - bernoulliTwoFract (u - ε)) / (4 * ε)| =
      ε / 2 - (bernoulliTwoFract (u + ε) - 2 * bernoulliTwoFract u + bernoulliTwoFract (u - ε)) / (4 * ε) := by
  set x : ℝ := Int.fract u
  have hx0 : 0 ≤ x := Int.fract_nonneg u
  have hx1 : x < 1 := Int.fract_lt_one u
  have hu_eq : u = x + (⌊u⌋ : ℤ) := by
    dsimp [x]
    linarith [Int.floor_add_fract u]
  have hBu : bernoulliTwoFract u = x ^ 2 - x + 1 / 6 := rfl
  have hBp : bernoulliTwoFract (u + ε) = bernoulliTwoFract (x + ε) := by
    conv_lhs => rw [hu_eq, add_right_comm]
    exact bernoulliTwoFract_add_intCast (x + ε) ⌊u⌋
  have hBm : bernoulliTwoFract (u - ε) = bernoulliTwoFract (x - ε) := by
    conv_lhs => rw [hu_eq, add_sub_right_comm]
    exact bernoulliTwoFract_add_intCast (x - ε) ⌊u⌋
  rw [hBu, hBp, hBm]
  have hε_ne : ε ≠ 0 := hε0.ne'
  by_cases h1 : x < ε
  · rw [bernoulliTwoFract_of_mem_Icc (by linarith) (by linarith),
      bernoulliTwoFract_of_mem_Icc_neg (by linarith) (by linarith)]
    have hin : (x - 1 / 2) - (((x + ε) ^ 2 - (x + ε) + 1 / 6) -
        ((x - ε + 1) ^ 2 - (x - ε + 1) + 1 / 6)) / (4 * ε) = -(ε - x) / (2 * ε) := by
      field_simp
      ring
    have hrhs : ε / 2 - (((x + ε) ^ 2 - (x + ε) + 1 / 6) - 2 * (x ^ 2 - x + 1 / 6) +
        ((x - ε + 1) ^ 2 - (x - ε + 1) + 1 / 6)) / (4 * ε) = (ε - x) / (2 * ε) := by
      field_simp
      ring
    rw [hin, hrhs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  · push Not at h1
    by_cases h2 : x ≤ 1 - ε
    · rw [bernoulliTwoFract_of_mem_Icc (by linarith) (by linarith),
        bernoulliTwoFract_of_mem_Icc (by linarith) (by linarith)]
      have hin : (x - 1 / 2) - (((x + ε) ^ 2 - (x + ε) + 1 / 6) -
          ((x - ε) ^ 2 - (x - ε) + 1 / 6)) / (4 * ε) = 0 := by
        field_simp
        ring
      have hrhs : ε / 2 - (((x + ε) ^ 2 - (x + ε) + 1 / 6) - 2 * (x ^ 2 - x + 1 / 6) +
          ((x - ε) ^ 2 - (x - ε) + 1 / 6)) / (4 * ε) = 0 := by
        field_simp
        ring
      rw [hin, hrhs, abs_zero]
    · push Not at h2
      rw [bernoulliTwoFract_of_mem_Icc_one_two (by linarith) (by linarith),
        bernoulliTwoFract_of_mem_Icc (by linarith) (by linarith)]
      have hin : (x - 1 / 2) - (((x + ε - 1) ^ 2 - (x + ε - 1) + 1 / 6) -
          ((x - ε) ^ 2 - (x - ε) + 1 / 6)) / (4 * ε) = (x - (1 - ε)) / (2 * ε) := by
        field_simp
        ring
      have hrhs : ε / 2 - (((x + ε - 1) ^ 2 - (x + ε - 1) + 1 / 6) - 2 * (x ^ 2 - x + 1 / 6) +
          ((x - ε) ^ 2 - (x - ε) + 1 / 6)) / (4 * ε) = (x - (1 - ε)) / (2 * ε) := by
        field_simp
        ring
      rw [hin, hrhs, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]

/-- **T95.2 (Exact `1 / m^2` Cosine Series for `bernoulliTwoFract`)**:
For every `u : ℝ`, `∑_{m=1}^∞ cos(2π * (m + 1) * u) / (m + 1)^2` (indexed over `n : ℕ` for `n + 1`)
sums to `Real.pi ^ 2 * bernoulliTwoFract u`. -/
theorem hasSum_cos_div_sq_bernoulliTwoFract (u : ℝ) :
    HasSum
      (fun n : ℕ ↦
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) / ((n + 1 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 * bernoulliTwoFract u) := by
  have hx : Int.fract u ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hsum :
      ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((Nat.factorial (2 * 1) : ℕ) : ℝ) *
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract u)) =
        Real.pi ^ 2 * bernoulliTwoFract u := by
    have hb2 :
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract u) =
          bernoulliTwoFract u := by
      change bernoulliFun 2 (Int.fract u) = bernoulliTwoFract u
      rw [bernoulliFun_two, bernoulliTwoFract, one_div]
    rw [hb2]
    have hfac : ((Nat.factorial (2 * 1) : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac]
    ring
  rw [hsum] at h
  have hshift := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one] at hshift
  norm_num at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hu : u = Int.fract u + (⌊u⌋ : ℤ) := by linarith [Int.floor_add_fract u]
  have hcos :
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Int.fract u) =
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) := by
    have harg :
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u =
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Int.fract u +
            ((((n + 1 : ℕ) : ℤ) * ⌊u⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hu]
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  push_cast at hcos ⊢
  rw [hcos]
  ring

end Andrica
