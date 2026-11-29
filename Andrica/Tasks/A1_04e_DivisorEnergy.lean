import Andrica.Tasks.A1_04b_DivisorMultiplicities

namespace Andrica

/-- The squared initial polynomial is controlled by the positive model at length
`N²` and the maximum of its ordered-factorization coefficients. -/
theorem positive_product_fourth_integral_le
    (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N : ℕ) (_hN : 1 ≤ N)
    {T D : ℝ} (hT : 0 < T) (hD : 0 < D)
    (hmult : ∀ k ∈ Finset.Icc 1 (N^2), (boundedProductMultiplicity N k : ℝ) ≤ D) :
    (∫ t in 0..T, ‖dirichletOn M (fun _ ↦ 1) t *
      (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2‖^2) ≤
      13 * Real.pi^2 * D^2 * nearProductEnergy M (N^2) T := by
  let s := Finset.Icc 1 (N^2)
  let b (k : ℕ) : ℂ := (boundedProductMultiplicity N k : ℂ) / D
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hb (k : ℕ) (hk : k ∈ s) : ‖b k‖ ≤ 1 := by
    rw [show b k = (boundedProductMultiplicity N k : ℂ) / D from rfl,
      norm_div, Complex.norm_natCast, Complex.norm_of_nonneg hD.le]
    exact (div_le_one hD).mpr (hmult k hk)
  have hscale (t : ℝ) : (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2 =
      (D : ℂ) * dirichletOn s b t := by
    rw [dirichletOn_Icc_ones_sq]
    simp only [dirichletOn, Finset.mul_sum, s]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [b]
    field_simp [hDc]
  have hpoint (t : ℝ) :
      ‖dirichletOn M (fun _ ↦ 1) t * (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2‖^2 =
        D^2 * ‖dirichletOn M (fun _ ↦ 1) t * dirichletOn s b t‖^2 := by
    rw [hscale, mul_left_comm (dirichletOn M _ t) (D : ℂ), norm_mul,
      Complex.norm_of_nonneg hD.le, mul_pow]
  have hu := dirichlet_product_integral_le_nearProductCount M hM (N^2)
    (fun _ ↦ 1) b (fun _ _ ↦ by simp) hb hT
  have hr := nearProductCount_le_energy M hM (N^2) hT
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ D^2 * (13 * T * nearProductCount M (N^2) T) :=
      mul_le_mul_of_nonneg_left hu (sq_nonneg D)
    _ = (13 * D^2) * (T * nearProductCount M (N^2) T) := by ring
    _ ≤ (13 * D^2) * (Real.pi^2 * nearProductEnergy M (N^2) T) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

end Andrica
