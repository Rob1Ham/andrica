import Andrica.Tasks.A1_03h_ProductEnergy

namespace Andrica

private theorem product_length_arithmetic {I J J₀ E n r L T : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hI : I ≤ 13*T*J)
    (hJ : J ≤ 32*n^2*r^2/T + L*(r^2+J₀)) (hE : T*J₀ ≤ Real.pi^2*E) :
    I ≤ 416*n^2*r^2 + 13*L*(T*r^2 + Real.pi^2*E) := by
  calc
    I ≤ 13*T*J := hI
    _ ≤ 13*T*(32*n^2*r^2/T + L*(r^2+J₀)) :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = 416*n^2*r^2 + 13*L*(T*r^2 + T*J₀) := by
      field_simp [hT.ne']
      <;> ring
    _ ≤ 416*n^2*r^2 + 13*L*(T*r^2 + Real.pi^2*E) := by
      nlinarith only [mul_le_mul_of_nonneg_left hE hL]

/-- A bounded-coefficient Dirichlet product at length N is controlled by the
positive-coefficient product at any comparison length N₀. -/
theorem dirichlet_product_integral_length_reduction
    (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m) (N N₀ : ℕ) (hN₀ : 0 < N₀)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ M, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
      416 * (N : ℝ)^2 * (M.card : ℝ)^2 +
      13 * ((N : ℝ) / N₀) * (T * (M.card : ℝ)^2 + Real.pi^2 * nearProductEnergy M N₀ T) := by
  exact product_length_arithmetic (n := (N : ℝ)) (r := (M.card : ℝ))
    (L := (N : ℝ) / N₀) hT (by positivity)
    (dirichlet_product_integral_le_nearProductCount M hM N a b ha hb hT)
    (nearProductCount_length_reduction M hM N N₀ hN₀ hT)
    (nearProductCount_le_energy M hM N₀ hT)

end Andrica
