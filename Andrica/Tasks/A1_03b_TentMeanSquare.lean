import Andrica.Tasks.A1_03a_TentTransform

namespace Andrica

/-- Finite exponential polynomial with real frequencies, in angular-frequency normalization. -/
noncomputable def freqPoly {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, c i * Complex.exp (((t * ν i : ℝ) : ℂ) * Complex.I)

/-- Exact quadratic form for the triangularly weighted mean square, also for complex coefficients. -/
theorem intervalIntegral_tent_norm_freqPoly_sq {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (ν : ι → ℝ) (L : ℝ) (hL : 0 < L) :
    (∫ t in (-L)..L, (1 - |t|/L) * ‖freqPoly s c ν t‖^2) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * (starRingEnd ℂ) (c j)).re *
        (L * Real.sinc (L * (ν i - ν j)/2)^2) := by
  classical
  let phase (u t : ℝ) := Complex.exp (((t * u : ℝ) : ℂ) * Complex.I)
  let term (i j : ι) (t : ℝ) := (c i * (starRingEnd ℂ) (c j)) *
    (((1 - |t| / L : ℝ) : ℂ) * phase (ν i - ν j) t)
  have hphase (u v t : ℝ) :
      phase u t * (starRingEnd ℂ) (phase v t) = phase (u-v) t := by
    dsimp [phase]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpoint (t : ℝ) :
      (1 - |t|/L) * ‖freqPoly s c ν t‖^2 = (∑ i ∈ s, ∑ j ∈ s, term i j t).re := by
    have hn : ((‖freqPoly s c ν t‖^2 : ℝ) : ℂ) =
        freqPoly s c ν t * (starRingEnd ℂ) (freqPoly s c ν t) := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    have hsum : ((1 - |t|/L : ℝ) : ℂ) * ((‖freqPoly s c ν t‖^2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, term i j t := by
      rw [hn]
      change _ * ((∑ i ∈ s, c i * phase (ν i) t) *
        (starRingEnd ℂ) (∑ j ∈ s, c j * phase (ν j) t)) = _
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, mul_mul_mul_comm, hphase]
      dsimp only [term]
      ring
    simpa only [Complex.re_ofReal_mul, Complex.ofReal_re] using congrArg Complex.re hsum
  have hcont (i j : ι) : Continuous (term i j) := by
    dsimp [term, phase]
    fun_prop
  have hinner (i : ι) : Continuous (fun t ↦ ∑ j ∈ s, term i j t) :=
    continuous_finsetSum s fun j _ ↦ hcont i j
  have htotal : Continuous (fun t ↦ ∑ i ∈ s, ∑ j ∈ s, term i j t) :=
    continuous_finsetSum s fun i _ ↦ hinner i
  rw [intervalIntegral.integral_congr fun t _ ↦ hpoint t]
  change (∫ t in (-L)..L, Complex.reCLM (∑ i ∈ s, ∑ j ∈ s, term i j t)) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm (htotal.intervalIntegrable _ _)]
  change (∫ t in (-L)..L, ∑ i ∈ s, ∑ j ∈ s, term i j t).re = _
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hinner i).intervalIntegrable _ _,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hcont i j).intervalIntegrable _ _,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [term, phase]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_tent_cexp _ _ hL,
    Complex.re_mul_ofReal]

end Andrica
