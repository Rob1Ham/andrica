import Andrica.DirichletPolyMVT
import Andrica.Tasks.A1_03h_ProductEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Andrica

/-- A finite Dirichlet polynomial supported on positive integers is continuous in height. -/
theorem dirichletOn_continuous (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (a : ℕ → ℂ) :
    Continuous (dirichletOn M a) := by
  unfold dirichletOn
  apply continuous_finsetSum
  intro m hm
  apply continuous_const.mul
  apply (continuous_const_cpow' (by exact_mod_cast (hM m hm).ne' : (m : ℂ) ≠ 0)).comp
  fun_prop

/-- The ordinary mean-square bound on an arbitrary sparse support in `[1,T]`. -/
theorem dirichletOn_integral_le (M : Finset ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) (ha : ∀ m ∈ M, ‖a m‖ ≤ 1) :
    (∫ t in 0..T, ‖dirichletOn M a t‖^2) ≤ 21 * T * (M.card : ℝ) := by
  classical
  let N := ⌊T⌋₊
  let b : ℕ → ℂ := fun m ↦ if m ∈ M then a m else 0
  have hMN : M ⊆ Finset.Icc 1 N := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨(hM m hm).1, Nat.le_floor (hM m hm).2⟩
  have hpoly (t : ℝ) : dirichletOn M a t =
      ∑ m ∈ Finset.Icc 1 N, b m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    calc
      _ = ∑ m ∈ M, b m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [b, hm]
      _ = _ := Finset.sum_subset hMN fun m _ hm ↦ by simp [b, hm]
  have hsq : ∑ m ∈ Finset.Icc 1 N, ‖b m‖ ^ 2 ≤ (M.card : ℝ) := by
    calc
      _ = ∑ m ∈ M, ‖b m‖ ^ 2 :=
        (Finset.sum_subset hMN fun m _ hm ↦ by simp [b, hm]).symm
      _ ≤ ∑ m ∈ M, (1 : ℝ) := Finset.sum_le_sum fun m hm ↦ by
        simpa [b, hm] using (sq_le_sq₀ (norm_nonneg (a m)) zero_le_one).mpr (ha m hm)
      _ = _ := by simp
  have hN : (N : ℝ) ≤ T := Nat.floor_le hT.le
  simp_rw [hpoly]
  calc
    _ ≤ (T + 20 * N) * ∑ m ∈ Finset.Icc 1 N, ‖b m‖ ^ 2 :=
      dirichletPoly_integral_norm_sq_le hT.le N b
    _ ≤ (21 * T) * (M.card : ℝ) :=
      mul_le_mul (by linarith) hsq (by positivity) (by positivity)

end Andrica
