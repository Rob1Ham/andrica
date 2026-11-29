import Andrica.Tasks.A1_03b_TentMeanSquare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Andrica

/-- Weighted count of ordered pairs of frequencies within the Fourier resolution. -/
noncomputable def nearFreqMass {ι : Type*} (s : Finset ι) (w ν : ι → ℝ) (T : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s, if |ν i - ν j| ≤ 2 * Real.pi / T then w i * w j else 0

private theorem near_sinc_sq_lower {x : ℝ} (hx : |x| ≤ Real.pi/2) :
    (2/Real.pi)^2 ≤ (Real.sinc x)^2 := by
  have hp := Real.pi_pos
  by_cases h : x = 0
  · subst x
    rw [Real.sinc_zero, one_pow]
    have hle : 2 / Real.pi ≤ 1 := (div_le_one hp).2 Real.two_le_pi
    nlinarith [sq_nonneg (2/Real.pi), mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 1+2/Real.pi by positivity)]
  · have hlin := Real.mul_abs_le_abs_sin hx
    have hdiv : 2/Real.pi ≤ |Real.sinc x| := by
      rw [Real.sinc_of_ne_zero h, abs_div]
      exact (le_div_iff₀ (abs_pos.mpr h)).2 hlin
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ 2/Real.pi) hdiv 2

theorem freqPoly_continuous {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) :
    Continuous (freqPoly s c ν) := by
  unfold freqPoly
  fun_prop

private theorem norm_freqPoly_real_neg {ι : Type*} (s : Finset ι) (w ν : ι → ℝ) (t : ℝ) :
    ‖freqPoly s (fun i ↦ (w i : ℂ)) ν (-t)‖ = ‖freqPoly s (fun i ↦ (w i : ℂ)) ν t‖ := by
  have h : freqPoly s (fun i ↦ (w i : ℂ)) ν (-t) =
      (starRingEnd ℂ) (freqPoly s (fun i ↦ (w i : ℂ)) ν t) := by
    unfold freqPoly
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [h, Complex.norm_conj]

/-- For nonnegative coefficients, the near-pair mass is bounded by the time mean square. -/
theorem nearFreqMass_le_integral {ι : Type*} (s : Finset ι) (w ν : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {T : ℝ} (hT : 0 < T) :
    T * nearFreqMass s w ν T ≤ Real.pi^2 *
      ∫ t in 0..T, ‖freqPoly s (fun i ↦ (w i : ℂ)) ν t‖^2 := by
  classical
  let L := T / 2
  have hL : 0 < L := half_pos hT
  let F := fun t : ℝ ↦ ‖freqPoly s (fun i ↦ (w i : ℂ)) ν t‖^2
  have hF : Continuous F := (freqPoly_continuous ..).norm.pow 2
  have hsym : (∫ t in (-L)..L, F t) = 2 * ∫ t in 0..L, F t := by
    have he : (∫ t in 0..L, F t) = ∫ t in (-L)..0, F t := by
      calc
        _ = ∫ t in 0..L, F (-t) := intervalIntegral.integral_congr fun t _ ↦ by
          dsimp [F]; rw [norm_freqPoly_real_neg]
        _ = _ := by simp
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := MeasureTheory.volume) (a := -L) (b := 0))
      (hF.intervalIntegrable (a := 0) (b := L))]
  have hcompare : (∫ t in (-L)..L, (1-|t|/L) * F t) ≤ 2 * ∫ t in 0..T, F t := by
    calc
      _ ≤ ∫ t in (-L)..L, F t := by
        apply intervalIntegral.integral_mono (by linarith)
          (((continuous_const.sub (continuous_abs.div_const L)).mul hF).intervalIntegrable ..)
          (hF.intervalIntegrable ..)
        intro t
        exact mul_le_of_le_one_left (show 0 ≤ F t from sq_nonneg _)
          (sub_le_self 1 (div_nonneg (abs_nonneg t) hL.le))
      _ = _ := hsym
      _ ≤ _ := by
        gcongr
        apply intervalIntegral.integral_mono_interval (le_refl _) hL.le (half_le_self hT.le)
          (Filter.Eventually.of_forall fun t ↦ sq_nonneg _) (hF.intervalIntegrable ..)
  have hsum : (2*T/Real.pi^2) * nearFreqMass s w ν T ≤
      ∫ t in (-L)..L, (1-|t|/L) * F t := by
    rw [show (∫ t in (-L)..L, (1-|t|/L) * F t) = _ from
      intervalIntegral_tent_norm_freqPoly_sq s (fun i ↦ (w i : ℂ)) ν L hL]
    simp only [nearFreqMass, Finset.mul_sum, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hwij := mul_nonneg (hw i hi) (hw j hj)
    split_ifs with h
    · have hx : |L * (ν i - ν j) / 2| ≤ Real.pi/2 := by
        have ht := (le_div_iff₀ hT).mp h
        rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0:ℝ)<2)]
        dsimp [L]
        linarith
      have hk := mul_le_mul_of_nonneg_left (near_sinc_sq_lower hx) hL.le
      calc
        _ = (w i * w j) * (L * (2/Real.pi)^2) := by dsimp [L]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hk hwij
    · simp only [mul_zero]
      positivity
  have hboth := hsum.trans hcompare
  have hpos := sq_pos_of_pos Real.pi_pos
  change T * nearFreqMass s w ν T ≤ Real.pi^2 * ∫ t in 0..T, F t
  have hcalc : 2*(T * nearFreqMass s w ν T) ≤ (2 * ∫ t in 0..T, F t) * Real.pi^2 := by
    apply (div_le_iff₀ hpos).mp
    convert hboth using 1 <;> ring
  linarith

end Andrica
