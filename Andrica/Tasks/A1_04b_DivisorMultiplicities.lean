import Andrica.Tasks.A1_03h_ProductEnergy
import Mathlib.NumberTheory.Divisors

namespace Andrica

/-- The number of ordered factorizations of `k` with both factors in `[1,N]`. -/
def boundedProductMultiplicity (N k : ℕ) : ℕ :=
  (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 = k)).card

theorem boundedProductMultiplicity_le_divisors (N k : ℕ) (hk : 0 < k) :
    boundedProductMultiplicity N k ≤ k.divisors.card := by
  calc
    boundedProductMultiplicity N k ≤ k.divisorsAntidiagonal.card :=
      Finset.card_le_card fun p hp ↦ Nat.mem_divisorsAntidiagonal.mpr
        ⟨(Finset.mem_filter.mp hp).2, hk.ne'⟩
    _ = _ := by rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- Squaring the positive initial polynomial counts all ordered factorizations. -/
theorem dirichletOn_Icc_ones_sq (N : ℕ) (t : ℝ) :
    (dirichletOn (Finset.Icc 1 N) (fun _ ↦ 1) t)^2 =
      dirichletOn (Finset.Icc 1 (N^2)) (fun k ↦ (boundedProductMultiplicity N k : ℂ)) t := by
  let s := Finset.Icc 1 N
  let pairs := s ×ˢ s
  let f (k : ℕ) := (k : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hmul (a b : ℕ) : f a * f b = f (a * b) := by
    dsimp only [f]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have hmaps : ∀ p ∈ pairs, p.1 * p.2 ∈ Finset.Icc 1 (N^2) := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha₁, haN⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb₁, hbN⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha₁ hb₁, by simpa [sq] using Nat.mul_le_mul haN hbN⟩
  simp only [dirichletOn, one_mul]
  change (∑ n ∈ s, f n)^2 = ∑ k ∈ Finset.Icc 1 (N^2), (boundedProductMultiplicity N k : ℂ) * f k
  calc
    _ = ∑ p ∈ pairs, f (p.1 * p.2) := by
      rw [sq, Finset.sum_mul_sum]
      simp only [pairs, Finset.sum_product, hmul]
    _ = ∑ k ∈ Finset.Icc 1 (N^2), ∑ _ ∈ pairs.filter (fun p ↦ p.1 * p.2 = k), f k :=
      (Finset.sum_fiberwise_of_maps_to' hmaps f).symm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, boundedProductMultiplicity, pairs, s]

end Andrica
