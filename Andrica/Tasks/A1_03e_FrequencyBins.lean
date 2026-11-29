import Andrica.Tasks.A1_03d_BinKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

namespace Andrica

/-- Frequency bins of width 2π/T. -/
noncomputable def freqBin (T x : ℝ) : ℤ := ⌊x / (2 * Real.pi / T)⌋

private theorem freqBin_bounds {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (freqBin T x : ℝ) * (2 * Real.pi / T) ≤ x ∧
      x < ((freqBin T x : ℝ) + 1) * (2 * Real.pi / T) := by
  have hw : 0 < 2 * Real.pi / T := by positivity
  exact ⟨(le_div_iff₀ hw).mp (Int.floor_le _), (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)⟩

theorem abs_sub_le_of_freqBin_eq {T x y : ℝ} (hT : 0 < T)
    (he : freqBin T x = freqBin T y) : |x-y| ≤ 2 * Real.pi / T := by
  obtain ⟨hx, hx'⟩ := freqBin_bounds hT x
  obtain ⟨hy, hy'⟩ := freqBin_bounds hT y
  rw [he] at hx hx'
  rw [abs_le]
  constructor <;> linarith

theorem sinc_sq_le_tentBinKernel {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    Real.sinc (T * (x-y))^2 ≤ tentBinKernel (freqBin T x - freqBin T y).natAbs := by
  let d := (freqBin T x - freqBin T y).natAbs
  change _ ≤ tentBinKernel d
  by_cases h : d ≤ 1
  · simp only [tentBinKernel, h, ↓reduceIte]
    simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr
      (Real.abs_sinc_le_one (T * (x-y)))
  · have hd : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
    have hd' : (0 : ℝ) < d - 1 := by linarith
    let w := 2 * Real.pi / T
    have hw : 0 < w := by dsimp [w]; positivity
    obtain ⟨hx, hx'⟩ := freqBin_bounds hT x
    obtain ⟨hy, hy'⟩ := freqBin_bounds hT y
    change _ * w ≤ x at hx
    change x < (_ + 1) * w at hx'
    change _ * w ≤ y at hy
    change y < (_ + 1) * w at hy'
    have hsep : ((d : ℝ) - 1) * w ≤ |x - y| := by
      dsimp only [d]
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      rcases le_total (freqBin T x : ℝ) (freqBin T y : ℝ) with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith only [hx', hy, neg_le_abs (x-y)]
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        linarith only [hx, hy', le_abs_self (x-y)]
    have hz : 4 * ((d : ℝ) - 1) ≤ |T * (x - y)| := by
      rw [abs_mul, abs_of_pos hT]
      have hwT : T * w = 2 * Real.pi := by dsimp [w]; field_simp
      calc
        _ ≤ (2 * Real.pi) * ((d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hd'.le
        _ = T * (((d : ℝ) - 1) * w) := by rw [← hwT]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsep hT.le
    have hz0 : T * (x-y) ≠ 0 := abs_pos.mp (by linarith)
    have hz2 : 8 * (d : ℝ) * (d - 1) ≤ (T*(x-y))^2 := by
      have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hz
      rw [sq_abs] at hsq
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hd'.le]
    have hK : tentBinKernel d = 1 / (8 * (d : ℝ) * (d - 1)) := by
      simp only [tentBinKernel, h, ↓reduceIte]
      field_simp
      ring
    rw [hK, Real.sinc_of_ne_zero hz0, div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hz0) (by positivity)).mpr
    have hs : (Real.sin (T*(x-y)))^2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (T*(x-y)), sq_nonneg (Real.cos (T*(x-y)))]
    simpa using (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 8 * (d : ℝ) * (d - 1))).trans
      (by simpa using hz2)

end Andrica
