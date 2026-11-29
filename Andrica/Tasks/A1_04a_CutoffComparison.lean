import Andrica.Tasks.A1_03h_ProductEnergy

namespace Andrica

/-- Enlarging the length keeps every pair counted at the shorter length. -/
theorem nearProductCount_mono_length (M : Finset ℕ) {N N' : ℕ} (h : N ≤ N') (T : ℝ) :
    nearProductCount M N T ≤ nearProductCount M N' T := by
  classical
  unfold nearProductCount
  refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦
    Finset.card_le_card ?_
  intro p hp
  simp only [nearProductPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  obtain ⟨⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩, hclose⟩ := hp
  exact ⟨⟨⟨hx, hx'.trans h⟩, ⟨hy, hy'.trans h⟩⟩, hclose⟩

/-- Compare two positive-model energies through their near-product counts. -/
theorem nearProductEnergy_cutoff_le (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    {N N' : ℕ} (h : N ≤ N') {T : ℝ} (hT : 0 < T) :
    nearProductEnergy M N T ≤ (13 * Real.pi^2) * nearProductEnergy M N' T := by
  have hcount : (nearProductCount M N T : ℝ) ≤ nearProductCount M N' T := by
    exact_mod_cast nearProductCount_mono_length M h T
  calc
    nearProductEnergy M N T ≤ 13 * T * nearProductCount M N T :=
      dirichlet_product_integral_le_nearProductCount M hM N (fun _ ↦ 1) (fun _ ↦ 1)
        (by simp) (by simp) hT
    _ ≤ 13 * T * nearProductCount M N' T :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 13 * (T * nearProductCount M N' T) := by ring
    _ ≤ 13 * (Real.pi^2 * nearProductEnergy M N' T) :=
      mul_le_mul_of_nonneg_left (nearProductCount_le_energy M hM N' hT) (by norm_num)
    _ = _ := by ring

end Andrica
