import Andrica.MissingFactor

namespace Andrica

open Finset

/-- The marked alternating sum is nonpositive and its magnitude is bounded by the
total weight of draws avoiding each marked label, counted without the coverage constraint. -/
theorem marked_powerset_sum_missing_factor_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ q, 0 ≤ w q) (m : ℕ) :
    let E := -(∑ s : Finset α, (-1 : ℝ) ^ s.card * (∑ q ∈ s, w q) *
        (∑ q ∈ (univ \ s), w q) ^ m)
    0 ≤ E ∧ E ≤ ∑ q : α, w q * (∑ r ∈ univ.erase q, w r) ^ m := by
  classical
  dsimp only
  rw [marked_powerset_sum_eq_missing_factor, neg_neg]
  have hprod (x : Fin m → α) : 0 ≤ ∏ i, w (x i) :=
    prod_nonneg (fun i _ ↦ hw (x i))
  constructor
  · apply sum_nonneg
    intro x _
    apply mul_nonneg (hprod x)
    exact sum_nonneg (fun q _ ↦ ite_nonneg (hw q) le_rfl)
  · conv_lhs =>
      simp only [mul_sum]
      rw [sum_comm]
    apply sum_le_sum
    intro q _
    let S := univ.filter (fun x : Fin m → α ↦ univ \ univ.image x = {q})
    have hsub : S ⊆ Fintype.piFinset (fun _ : Fin m ↦ univ.erase q) := by
      intro x hx
      have he := (mem_filter.mp hx).2
      have hq : q ∈ univ \ univ.image x := by rw [he]; simp
      refine Fintype.mem_piFinset.mpr (fun i ↦ mem_erase.mpr ⟨?_, mem_univ _⟩)
      intro hi
      exact (mem_sdiff.mp hq).2 (hi ▸ mem_image_of_mem x (mem_univ i))
    calc
      (∑ x : Fin m → α, (∏ i, w (x i)) *
          (if univ \ univ.image x = {q} then w q else 0)) =
          ∑ x ∈ S, w q * ∏ i, w (x i) := by
        simp only [S, sum_filter, mul_ite, mul_zero, mul_comm (w q)]
      _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ univ.erase q), w q * ∏ i, w (x i) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ mul_nonneg (hw q) (hprod x))
      _ = w q * (∑ r ∈ univ.erase q, w r) ^ m := by rw [sum_pow', mul_sum]

end Andrica

#print axioms Andrica.marked_powerset_sum_missing_factor_bounds
