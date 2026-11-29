import Andrica.Tasks.A1_03c_NearMass
import Andrica.Tasks.A1_03e_FrequencyBins
import Andrica.Tasks.A1_03f_BinEnergy

namespace Andrica

/-- Complex coefficients are allowed in the upper comparison with the near-frequency mass. -/
theorem integral_norm_freqPoly_sq_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ν : ι → ℝ)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in 0..T, ‖freqPoly s c ν t‖^2) ≤
      13 * T * nearFreqMass s (fun i ↦ ‖c i‖) ν T := by
  classical
  let L := 2*T
  have hL : 0 < L := by dsimp [L]; positivity
  let F := fun t : ℝ ↦ ‖freqPoly s c ν t‖^2
  let G := fun t : ℝ ↦ (1-|t|/L) * F t
  have hF : Continuous F := (freqPoly_continuous ..).norm.pow 2
  have hG : Continuous G := (continuous_const.sub (continuous_abs.div_const L)).mul hF
  have hsub : (∫ t in 0..T, F t) ≤ 2 * ∫ t in (-L)..L, G t := by
    have hbound : (∫ t in 0..T, F t) ≤ ∫ t in 0..T, 2 * G t := by
      refine intervalIntegral.integral_mono_on hT.le (hF.intervalIntegrable ..)
        ((continuous_const.mul hG).intervalIntegrable ..) ?_
      intro t ht
      have ht0 := ht.1
      have htT : t ≤ T := ht.2
      have hhalf : |t|/L ≤ 1/2 := by
        rw [abs_of_nonneg ht0, div_le_iff₀ hL]
        dsimp [L]
        linarith
      dsimp only [G]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ F t from sq_nonneg _)]
    have hext : (∫ t in 0..T, G t) ≤ ∫ t in (-L)..L, G t := by
      apply intervalIntegral.integral_mono_interval (by linarith) hT.le
        (by dsimp [L]; linarith) _ (hG.intervalIntegrable ..)
      filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
        (measurableSet_Ioc (a := -L) (b := L))] with t ht
      have hat : |t| ≤ L := abs_le.mpr ⟨ht.1.le, ht.2⟩
      exact mul_nonneg (sub_nonneg.mpr ((div_le_one hL).2 hat)) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hbound
    linarith
  let bin := fun i ↦ freqBin T (ν i)
  let w := fun i ↦ ‖c i‖
  have htentsum : (∫ t in (-L)..L, G t) ≤
      L * ∑ i ∈ s, ∑ j ∈ s, (w i*w j) * tentBinKernel (bin i-bin j).natAbs := by
    change (∫ t in (-L)..L, (1-|t|/L) * ‖freqPoly s c ν t‖^2) ≤ _
    rw [intervalIntegral_tent_norm_freqPoly_sq _ _ _ _ hL]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hc : (c i * (starRingEnd ℂ) (c j)).re ≤ w i * w j := by
      simpa [w, norm_mul, Complex.norm_conj] using Complex.re_le_norm (c i * (starRingEnd ℂ) (c j))
    rw [show L * (ν i-ν j)/2 = T * (ν i-ν j) by dsimp [L]; ring]
    calc
      _ ≤ (w i*w j) * (L * Real.sinc (T*(ν i-ν j))^2) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hL.le (sq_nonneg _))
      _ ≤ (w i*w j) * (L * tentBinKernel (bin i-bin j).natAbs) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sinc_sq_le_tentBinKernel hT _ _) hL.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hsame : (∑ i ∈ s, ∑ j ∈ s, if bin i = bin j then w i*w j else 0) ≤
      nearFreqMass s w ν T := by
    unfold nearFreqMass
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    by_cases e : bin i = bin j
    · simp [e, abs_sub_le_of_freqBin_eq hT e]
    · simp only [if_neg e]
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · rfl
  have henergy := tentBin_quadratic_le s bin w (fun i _ ↦ norm_nonneg _)
  calc
    _ ≤ 2 * (L * ((13/4 : ℝ) * nearFreqMass s w ν T)) :=
      hsub.trans (mul_le_mul_of_nonneg_left (htentsum.trans
        (mul_le_mul_of_nonneg_left (henergy.trans
          (mul_le_mul_of_nonneg_left hsame (by norm_num))) hL.le)) (by norm_num))
    _ = _ := by dsimp [L,w]; ring

end Andrica
