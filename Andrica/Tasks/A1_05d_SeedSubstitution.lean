import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Andrica

/-- Substitute the long-polynomial seed into the short-polynomial square-root recurrence. -/
theorem sparse_square_seed_substitution {n r t u D C Y W : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : 0 < u)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hseed : Y ≤ 858 * u^4 * r^2 + C^2 * u^2 * r * t * D^2)
    (hrec : W ≤ 416 * n^2 * r^2 + 13 * (n/u) * (t*r^2) +
      C * (n/u) * D * Real.sqrt (r*t*Y)) :
    W ≤ 416 * n^2 * r^2 + 13 * n * (r^2*t/u) +
      C * Real.sqrt 858 * n * (u*r^(3/2 : ℝ)*t^(1/2 : ℝ)) * D +
      C^2 * n * r * t * D^2 := by
  let A := Real.sqrt 858 * u^2 * r * Real.sqrt (r*t)
  let B := C * u * r * t * D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsq : r*t * (858 * u^4 * r^2 + C^2 * u^2 * r * t * D^2) = A^2 + B^2 := by
    dsimp [A, B]
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 858),
      Real.sq_sqrt (mul_nonneg hr ht)]
    ring
  have hroot : Real.sqrt (r*t*Y) ≤ A + B := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hA hB)).mp
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hr ht) hY)]
    calc
      _ ≤ r*t * (858 * u^4 * r^2 + C^2 * u^2 * r * t * D^2) :=
        mul_le_mul_of_nonneg_left hseed (mul_nonneg hr ht)
      _ = _ := hsq
      _ ≤ (A + B)^2 := by nlinarith only [mul_nonneg hA hB]
  have hpower : r^(3/2 : ℝ) * t^(1/2 : ℝ) = r * Real.sqrt (r*t) := by
    rw [Real.sqrt_mul hr, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← mul_assoc,
      ← Real.rpow_one_add' hr (by norm_num : (1 : ℝ) + 1/2 ≠ 0)]
    norm_num
  calc
    W ≤ _ := hrec
    _ ≤ 416 * n^2 * r^2 + 13 * (n/u) * (t*r^2) + C * (n/u) * D * (A+B) := by
      have hcoeff : 0 ≤ C * (n/u) * D := by positivity
      exact add_le_add_right (mul_le_mul_of_nonneg_left hroot hcoeff) _
    _ = _ := by
      rw [mul_assoc u, hpower]
      dsimp [A, B]
      field_simp
      ring

end Andrica
