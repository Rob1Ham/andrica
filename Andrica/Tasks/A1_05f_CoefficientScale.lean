import Andrica.Tasks.A1_05e_SparseMeanSquare

namespace Andrica

/-- The full sparse mean-square bound with an arbitrary common bound on the initial coefficients. -/
theorem sparse_dirichlet_product_mean_square_scaled {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Finset ℕ) (N : ℕ) (a b : ℕ → ℂ) (T Q : ℝ),
      1 ≤ T → 0 ≤ Q → (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) →
      (∀ m ∈ M, ‖a m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ Q) →
      (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
        Q^2 * (416*(N : ℝ)^2*(M.card : ℝ)^2 + K*T^ε*
          ((N : ℝ)*((M.card : ℝ)*T) +
            (N : ℝ)*((M.card : ℝ)^(7/4 : ℝ)*T^(3/4 : ℝ)))) := by
  obtain ⟨K, hK, hbound⟩ := sparse_dirichlet_product_mean_square hε
  refine ⟨K, hK, ?_⟩
  intro M N a b T Q hT hQ hM ha hb
  rcases hQ.eq_or_lt with hzero | hpos
  · subst Q
    have hpoly (t : ℝ) : dirichletOn (Finset.Icc 1 N) b t = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      simp [norm_le_zero_iff.mp (hb n hn)]
    simp_rw [hpoly]
    simp
  · let v (n : ℕ) := b n / (Q : ℂ)
    have hnormQ : ‖(Q : ℂ)‖ = Q := by simp [abs_of_pos hpos]
    have hQne : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hv (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : ‖v n‖ ≤ 1 := by
      change ‖b n / (Q : ℂ)‖ ≤ 1
      rw [norm_div, hnormQ, div_le_iff₀ hpos, one_mul]
      exact hb n hn
    have hpoly (t : ℝ) : dirichletOn (Finset.Icc 1 N) b t =
        (Q : ℂ) * dirichletOn (Finset.Icc 1 N) v t := by
      simp only [dirichletOn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [v]
      field_simp [hQne]
    have hscale (t : ℝ) :
        ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2 =
          Q^2 * ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) v t‖^2 := by
      rw [hpoly, mul_left_comm, norm_mul, hnormQ, mul_pow]
    simp_rw [hscale]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbound M N a v T hT hM ha hv) (sq_nonneg Q)

/-- If `|M|^3 ≤ T`, the second error term is at most the first. -/
theorem sparse_dirichlet_product_mean_square_scaled_small_support {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Finset ℕ) (N : ℕ) (a b : ℕ → ℂ) (T Q : ℝ),
      1 ≤ T → 0 ≤ Q → (M.card : ℝ)^3 ≤ T → (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) →
      (∀ m ∈ M, ‖a m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ Q) →
      (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
        Q^2 * (416*(N : ℝ)^2*(M.card : ℝ)^2 + K*T^ε*((N : ℝ)*((M.card : ℝ)*T))) := by
  obtain ⟨K, hK, hbound⟩ := sparse_dirichlet_product_mean_square_scaled hε
  refine ⟨2*K, by positivity, ?_⟩
  intro M N a b T Q hT hQ hsmall hM ha hb
  let R : ℝ := M.card
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hV : R^(7/4 : ℝ)*T^(3/4 : ℝ) ≤ R*T := by
    rcases (show 0 ≤ R from Nat.cast_nonneg M.card).eq_or_lt with hzero | hpos
    · have hz : R = 0 := hzero.symm
      simp [hz, Real.zero_rpow (by norm_num : (7/4 : ℝ) ≠ 0)]
    · change 0 < R at hpos
      have hlog := Real.log_le_log (pow_pos hpos 3) hsmall
      apply (Real.log_le_log_iff (by positivity) (mul_pos hpos hTp)).mp
      norm_num only [Real.log_pow, Nat.cast_ofNat] at hlog
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
      linarith only [hlog]
  apply (hbound M N a b T Q hT hQ hM ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg Q)
  apply add_le_add le_rfl
  calc
    K*T^ε*((N : ℝ)*(R*T) + (N : ℝ)*(R^(7/4 : ℝ)*T^(3/4 : ℝ))) ≤
        K*T^ε*((N : ℝ)*(R*T) + (N : ℝ)*(R*T)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg N))) (by positivity)
    _ = _ := by ring

end Andrica
