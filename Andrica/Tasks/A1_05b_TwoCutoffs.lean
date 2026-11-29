import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

namespace Andrica

/-- Integer comparison length for the short-polynomial branch of the sparse mean square. -/
noncomputable def twoLengthCutoff (R T : ℝ) : ℕ :=
  ⌈max (T ^ (1 / 3 : ℝ)) ((R * T) ^ (1 / 4 : ℝ))⌉₊

theorem twoLengthCutoff_bounds {R T : ℝ} (hR : 1 ≤ R) (hRT : R ≤ T) :
    let u := twoLengthCutoff R T
    1 ≤ u ∧ T ≤ (u : ℝ)^3 ∧ (u : ℝ)^2 ≤ 4*T ∧
      R^2*T/(u : ℝ) ≤ R^(7/4 : ℝ)*T^(3/4 : ℝ) ∧
      (u : ℝ)*R^(3/2 : ℝ)*T^(1/2 : ℝ) ≤
        2*max (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ)) := by
  let A := T ^ (1 / 3 : ℝ)
  let B := (R * T) ^ (1 / 4 : ℝ)
  let X := max A B
  let u := twoLengthCutoff R T
  change 1 ≤ u ∧ _
  have hT : 1 ≤ T := hR.trans hRT
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hX : 1 ≤ X := (Real.one_le_rpow hT (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
    (le_max_left A B)
  have hlo : X ≤ (u : ℝ) := Nat.le_ceil X
  have hceil : (u : ℝ) < X + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hX)
  have hup : (u : ℝ) ≤ 2 * X := by linarith only [hceil, hX]
  have hu : 1 ≤ u := by exact_mod_cast hX.trans hlo
  have hu' : (0 : ℝ) < u := zero_lt_one.trans_le (hX.trans hlo)
  have hcube : A ^ 3 = T := by
    simpa [A, one_div] using Real.rpow_inv_natCast_pow hTp.le (by decide : 3 ≠ 0)
  have hA : A ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hB : B ≤ T ^ (1 / 2 : ℝ) := by
    dsimp [B]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_rpow, Real.log_mul]
    linarith [Real.log_le_log hRp hRT]
  have hXroot := max_le hA hB
  have hsquare : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by
    simpa [one_div] using Real.rpow_inv_natCast_pow hTp.le (by decide : 2 ≠ 0)
  have hterm : R ^ 2 * T ≤ R ^ (7 / 4 : ℝ) * T ^ (3 / 4 : ℝ) * B := by
    dsimp [B]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_rpow, Real.log_pow, Real.log_mul]
    linarith
  refine ⟨hu, ?_, ?_, (div_le_iff₀ hu').mpr ?_, ?_⟩
  · exact hcube.ge.trans
      (pow_le_pow_left₀ (by dsimp [A]; positivity) ((le_max_left A B).trans hlo) 3)
  · have huRoot : (u : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) :=
      hup.trans (mul_le_mul_of_nonneg_left hXroot (by norm_num))
    have hsq := pow_le_pow_left₀ hu'.le huRoot 2
    nlinarith only [hsq, hsquare]
  · exact hterm.trans (mul_le_mul_of_nonneg_left ((le_max_right A B).trans hlo) (by positivity))
  · let V := max (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ))
    have hV : 0 < V := (mul_pos hRp hTp).trans_le (le_max_left _ _)
    have h₁ := Real.log_le_log (mul_pos hRp hTp) (le_max_left (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ)))
    have h₂ := Real.log_le_log (by positivity : 0 < R^(7/4 : ℝ)*T^(3/4 : ℝ))
      (le_max_right (R*T) (R^(7/4 : ℝ)*T^(3/4 : ℝ)))
    change _ ≤ Real.log V at h₁ h₂
    have hXterm : X * R^(3/2 : ℝ) * T^(1/2 : ℝ) ≤ V := by
      rcases le_total A B with h | h
      · rw [show X = B from max_eq_right h]
        dsimp [B]
        apply (Real.log_le_log_iff (by positivity) hV).mp
        simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at h₂ ⊢
        linarith only [h₂]
      · rw [show X = A from max_eq_left h]
        dsimp [A]
        apply (Real.log_le_log_iff (by positivity) hV).mp
        simp (disch := positivity) only [Real.log_mul, Real.log_rpow] at h₁ h₂ ⊢
        linarith only [h₁, h₂]
    calc
      _ ≤ (2*X) * R^(3/2 : ℝ) * T^(1/2 : ℝ) := by gcongr
      _ = 2 * (X * R^(3/2 : ℝ) * T^(1/2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXterm (by norm_num)

end Andrica
