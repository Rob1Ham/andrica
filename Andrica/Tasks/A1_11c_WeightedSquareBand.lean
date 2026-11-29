import Andrica.SparseProductSquareRecurrence
import Andrica.Tasks.A1_11a_DirichletLowerMean
import Andrica.Tasks.A1_11b_PerronBandLower

namespace Andrica.Tasks.A1_11c

/-- The damped paired Perron kernel captures a fixed fraction of coefficient energy
on its inverse-width band when the Dirichlet polynomial is sufficiently short. -/
theorem damped_paired_perron_weighted_square_band_lower
    {d b η : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hb : 16*d ≤ b)
    (hη : 0 ≤ η) (hηd : 2*η/d ≤ 1/2) (N : ℕ) (a : ℕ → ℂ)
    (hN : 40*(N : ℝ) ≤ 1/d) :
    (1/32 : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖^2 ≤
      ∫ t in (1/d)..(2/d), Real.exp (-η*t) *
        ‖perronWidthKernel d t - ((d/b : ℝ) : ℂ) * perronWidthKernel b t‖ *
        ‖dirichletOn (Finset.Icc 1 N) a t‖^2 := by
  let F := dirichletOn (Finset.Icc 1 N) a
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 < 1/d := by positivity
  have hab : 1/d ≤ 2/d := div_le_div_of_nonneg_right (by norm_num) hd.le
  have hF : Continuous F := dirichletOn_continuous _ (fun n hn => (Finset.mem_Icc.mp hn).1) a
  have hpow : Continuous (fun t => ‖F t‖^2) := hF.norm.pow 2
  have hsum : (1/d-20*(N : ℝ))*E ≤ ∫ t in (1/d)..(2/d), ‖F t‖^2 := by
    simpa only [E, F, dirichletOn, show 1/d+1/d = 2/d by ring] using
      A1_11a.dirichletPoly_integral_shift_norm_sq_ge (1/d) hT.le N a
  have hk (s : ℝ) (hs : 0 ≤ s) :
      ContinuousOn (perronWidthKernel s) (Set.Icc (1/d) (2/d)) := by
    have hn : Continuous (fun t : ℝ =>
        Complex.exp (((t * Real.log (1+s) : ℝ) : ℂ)*Complex.I) - 1) := by fun_prop
    have he : Continuous (fun t : ℝ => (t : ℂ)*Complex.I) := by fun_prop
    have hne (t : ℝ) (ht : t ∈ Set.Icc (1/d) (2/d)) : t ≠ 0 := (hT.trans_le ht.1).ne'
    exact (hn.continuousOn.div he.continuousOn (fun t ht =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hne t ht)) Complex.I_ne_zero)).congr
      (fun t ht => perronWidthKernel_of_ne_zero s t hs (hne t ht))
  have hker := ((hk d hd.le).sub
    (continuousOn_const.mul (hk b (by linarith)) :
      ContinuousOn (fun t => ((d/b : ℝ) : ℂ)*perronWidthKernel b t)
        (Set.Icc (1/d) (2/d)))).norm
  have hexp : Continuous (fun t : ℝ => Real.exp (-η*t)) := by fun_prop
  calc
    (1/32 : ℝ)*E = (d/16)*((1/d/2)*E) := by field_simp [hd.ne']; ring
    _ ≤ (d/16)*((1/d-20*(N : ℝ))*E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hE) (by positivity)
    _ ≤ (d/16)*(∫ t in (1/d)..(2/d), ‖F t‖^2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∫ t in (1/d)..(2/d), (d/16)*‖F t‖^2 := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab
        ((continuous_const.mul hpow).intervalIntegrable _ _)
        (((hexp.continuousOn.mul hker).mul hpow.continuousOn).intervalIntegrable_of_Icc hab)
      intro t ht
      have hηt : η*t ≤ 1/2 := calc
        η*t ≤ η*(2/d) := mul_le_mul_of_nonneg_left ht.2 hη
        _ = 2*η/d := by ring
        _ ≤ 1/2 := hηd
      exact mul_le_mul_of_nonneg_right (A1_11b.damped_paired_perron_band_lower hd hd1 hb
        ((div_le_iff₀ hd).mp ht.1) ((le_div_iff₀ hd).mp ht.2) hηt) (sq_nonneg _)

#print axioms damped_paired_perron_weighted_square_band_lower

end Andrica.Tasks.A1_11c
