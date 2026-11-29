import Andrica.Tasks.A1_03i_LengthReduction
import Andrica.Tasks.A1_04c_TimeCauchy
import Andrica.Tasks.A1_04d_SparseSupport
import Andrica.Tasks.A1_04e_DivisorEnergy

namespace Andrica

/-- The largest divisor count at any positive integer up to the squared cutoff. -/
def maxDivisorsToSquare (N : ℕ) : ℕ :=
  (Finset.Icc 1 (N^2)).sup fun k ↦ k.divisors.card

/-- The shorter positive-model energy is controlled by the energy at the squared cutoff. -/
theorem nearProductEnergy_le_sqrt_squared_length
    (M : Finset ℕ) (N : ℕ) (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) :
    nearProductEnergy M N T ≤ Real.sqrt ((21*T*(M.card : ℝ)) *
      (13*Real.pi^2*(maxDivisorsToSquare N : ℝ)^2 * nearProductEnergy M (N^2) T)) := by
  let D : ℝ := maxDivisorsToSquare N
  have hpos : ∀ m ∈ M, 0 < m := fun m hm ↦ (hM m hm).1
  have hdiv {k : ℕ} (hk : k ∈ Finset.Icc 1 (N^2)) : k.divisors.card ≤ maxDivisorsToSquare N :=
    Finset.le_sup (f := fun u : ℕ ↦ u.divisors.card) hk
  have hD : 0 < D := by
    have h₁ := hdiv (k := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by simpa using Nat.one_le_pow 2 N hN⟩)
    simp only [Nat.divisors_one, Finset.card_singleton] at h₁
    dsimp only [D]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h₁)
  have hmult (k : ℕ) (hk : k ∈ Finset.Icc 1 (N^2)) : (boundedProductMultiplicity N k : ℝ) ≤ D := by
    dsimp only [D]
    exact_mod_cast (boundedProductMultiplicity_le_divisors N k (Finset.mem_Icc.mp hk).1).trans (hdiv hk)
  let F := dirichletOn M (fun _ ↦ 1)
  let G := dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1)
  have hF : Continuous F := dirichletOn_continuous M hpos _
  have hG : Continuous G := dirichletOn_continuous _ (fun _ hk ↦ (Finset.mem_Icc.mp hk).1) _
  have hs := dirichletOn_integral_le M (fun _ ↦ 1) hT hM (by simp)
  have hf := positive_product_fourth_integral_le M hpos N hN (D := D) hT hD hmult
  have hfourth : 0 ≤ ∫ t in 0..T, ‖F t * (G t)^2‖^2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  apply Real.le_sqrt_of_sq_le
  exact (intervalIntegral_product_energy_sq_le hT.le hF hG).trans
    (mul_le_mul hs hf hfourth (by positivity))

/-- Heath-Brown's square-root recurrence (15) in terms of the actual divisor maximum. -/
theorem dirichlet_product_integral_sqrt_recurrence
    (M : Finset ℕ) (N N₀ : ℕ) (hN₀ : 0 < N₀) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T)
    (ha : ∀ m ∈ M, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) :
    (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
      416*(N : ℝ)^2*(M.card : ℝ)^2 + 13*((N : ℝ)/N₀) *
      (T*(M.card : ℝ)^2 + Real.pi^2 * Real.sqrt ((21*T*(M.card : ℝ)) *
        (13*Real.pi^2*(maxDivisorsToSquare N₀ : ℝ)^2 * nearProductEnergy M (N₀^2) T))) := by
  apply (dirichlet_product_integral_length_reduction M (fun m hm ↦ (hM m hm).1)
    N N₀ hN₀ a b ha hb hT).trans
  gcongr
  exact nearProductEnergy_le_sqrt_squared_length M N₀ hN₀ hT hM

end Andrica
