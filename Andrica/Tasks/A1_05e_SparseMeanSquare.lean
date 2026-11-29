import Andrica.Tasks.A1_05a_SquareSeed
import Andrica.Tasks.A1_05b_TwoCutoffs
import Andrica.Tasks.A1_05c_DivisorLoss
import Andrica.Tasks.A1_05d_SeedSubstitution

namespace Andrica

private theorem absorb_sparse_errors {W A n X Y U V D C Q K F : ℝ}
    (hn : 0 ≤ n) (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hD : 1 ≤ D) (hK : 1 ≤ K) (hF : 1 ≤ F)
    (hdiv : D^2 ≤ K*F) (hX : X ≤ V) (hY : Y ≤ 2*max U V)
    (hW : W ≤ A + 13*n*X + C*Q*n*Y*D + C^2*n*U*D^2) :
    W ≤ A + ((13+2*C*Q+C^2)*K)*F*(n*U+n*V) := by
  have hD₀ : 0 ≤ D := by linarith
  have hKF : 1 ≤ K*F := one_le_mul_of_one_le_of_one_le hK hF
  have hD' : D ≤ K*F := (show D ≤ D^2 by nlinarith only [mul_nonneg hD₀ (sub_nonneg.mpr hD)]).trans hdiv
  have hV' : X ≤ U+V := by linarith
  have hY' : Y ≤ 2*(U+V) := hY.trans (mul_le_mul_of_nonneg_left
    (max_le (by linarith) (by linarith)) (by norm_num))
  have h1 : 13*n*X ≤ 13*n*(U+V)*(K*F) := by
    calc
      _ ≤ 13*n*(U+V) := mul_le_mul_of_nonneg_left hV' (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hKF
  have h2 : C*Q*n*Y*D ≤ C*Q*n*(2*(U+V))*(K*F) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hY' (by positivity)) hD' hD₀ (by positivity)
  have h3 : C^2*n*U*D^2 ≤ C^2*n*(U+V)*(K*F) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : U ≤ U+V) (by positivity))
      hdiv (sq_nonneg _) (by positivity)
  nlinarith only [hW,h1,h2,h3]

/-- Unconditional sparse product mean square, with no epsilon loss on its first term. -/
theorem sparse_dirichlet_product_mean_square {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : Finset ℕ) (N : ℕ) (a b : ℕ → ℂ) (T : ℝ),
      1 ≤ T → (∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) →
      (∀ m ∈ M, ‖a m‖ ≤ 1) → (∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) →
      (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
        416*(N : ℝ)^2*(M.card : ℝ)^2 + K*T^ε*
          ((N : ℝ)*((M.card : ℝ)*T) +
            (N : ℝ)*((M.card : ℝ)^(7/4 : ℝ)*T^(3/4 : ℝ))) := by
  obtain ⟨K,hK,hloss⟩ := maxDivisorsToSquare_sq_le_rpow hε
  let C := 13*Real.pi^3*Real.sqrt 273
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK' : 0 ≤ K := by linarith
  refine ⟨(13+2*C*Real.sqrt 858+C^2)*K, by positivity, ?_⟩
  intro M N a b T hT hM ha hb
  have hT₀ : 0 < T := by linarith
  by_cases hne : M.Nonempty
  · let R : ℝ := M.card
    have hR : 1 ≤ R := by
      dsimp only [R]
      exact_mod_cast (Finset.card_pos.mpr hne : 1 ≤ M.card)
    have hMsub : M ⊆ Finset.Icc 1 ⌊T⌋₊ := fun m hm ↦ Finset.mem_Icc.mpr
      ⟨(hM m hm).1, Nat.le_floor (hM m hm).2⟩
    have hcard : M.card ≤ ⌊T⌋₊ := by simpa using Finset.card_le_card hMsub
    have hRT : R ≤ T := (show (M.card : ℝ) ≤ (⌊T⌋₊ : ℕ) by exact_mod_cast hcard).trans (Nat.floor_le hT₀.le)
    let u := twoLengthCutoff R T
    obtain ⟨hu,hu₃,hu₂,hcut₁,hcut₂⟩ := twoLengthCutoff_bounds hR hRT
    let D : ℝ := maxDivisorsToSquare u
    have hD : 1 ≤ D := by
      dsimp only [D]
      have hk : 1 ∈ Finset.Icc 1 (u^2) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow 2 u hu⟩
      have hm := Finset.le_sup (f := fun k : ℕ ↦ k.divisors.card) hk
      simp only [Nat.divisors_one, Finset.card_singleton] at hm
      exact_mod_cast hm
    have hE : 0 ≤ nearProductEnergy M (u^2) T :=
      intervalIntegral.integral_nonneg hT₀.le fun t _ ↦ sq_nonneg _
    have hseed := nearProductEnergy_square_seed M u hu hT₀ hM hu₃
    have hrec := dirichlet_product_integral_normalized_recurrence M N u hu a b hT₀ hM ha hb
    have hmain := sparse_square_seed_substitution (Nat.cast_nonneg N) (show 0 ≤ R by linarith)
      hT₀.le (Nat.cast_pos.mpr hu) (show 0 ≤ D by linarith) hC hE hseed hrec
    apply absorb_sparse_errors (X := R^2*T/(u : ℝ))
      (Y := (u : ℝ)*R^(3/2 : ℝ)*T^(1/2 : ℝ)) (D := D)
      (Nat.cast_nonneg N) (by positivity) (by positivity) hC (Real.sqrt_nonneg _) hD hK
      (Real.one_le_rpow hT hε.le) (hloss u T hu hT hu₂) hcut₁ hcut₂
    simpa only [mul_assoc] using hmain
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    subst M
    simp only [dirichletOn, Finset.sum_empty, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0),
      intervalIntegral.integral_zero]
    positivity

end Andrica
