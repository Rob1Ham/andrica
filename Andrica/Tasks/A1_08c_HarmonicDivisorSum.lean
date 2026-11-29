import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace Andrica.Tasks.A1_08c

open Finset

/-- The hyperbola of positive factor pairs with product at most D lies in
the square of side D, and its product fibers are disjoint. -/
private theorem sum_factor_pairs_le_rectangle (D : ℕ) (w : ℕ × ℕ → ℝ)
    (hw : ∀ z, 0 ≤ w z) :
    ∑ n ∈ Icc 1 D, ∑ z ∈ n.divisorsAntidiagonal, w z ≤
      ∑ z ∈ (Icc 1 D) ×ˢ (Icc 1 D), w z := by
  classical
  rw [← sum_biUnion]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨n, hn, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hz
      obtain ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
      have h₁ : z.1 ∣ n := ⟨z.2, hprod.symm⟩
      have h₂ : z.2 ∣ n := ⟨z.1, by simpa [Nat.mul_comm] using hprod.symm⟩
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h₁).trans (mem_Icc.mp hn).2⟩,
        mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hb,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h₂).trans (mem_Icc.mp hn).2⟩⟩
    · exact fun z _ _ => hw z
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact hij ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hj).1)

/-- The reciprocal sum of the m-fold divisor function is bounded by the
m-th power of the harmonic sum over the same positive integers. -/
theorem zeta_pow_reciprocal_sum_le (m D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.zeta ^ m) d : ℕ) : ℝ) / d ≤
      (∑ j ∈ Finset.Icc 1 D, (j : ℝ)⁻¹) ^ m := by
  classical
  induction m with
  | zero =>
    simp only [pow_zero, ArithmeticFunction.one_apply]
    by_cases h : 1 ≤ D <;> simp [ite_div, apply_ite, h]
  | succ m ih =>
    let Z := ArithmeticFunction.zeta ^ m
    let w := fun z : ℕ × ℕ => ((Z z.1 : ℝ) / z.1) * (z.2 : ℝ)⁻¹
    have expand (n : ℕ) :
        (((ArithmeticFunction.zeta ^ (m + 1)) n : ℕ) : ℝ) / n =
          ∑ z ∈ n.divisorsAntidiagonal, w z := by
      rw [pow_succ, ArithmeticFunction.mul_apply, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      have hp := (Nat.mem_divisorsAntidiagonal.mp hz).1
      obtain ⟨_, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
      rw [ArithmeticFunction.zeta_apply_ne hb, mul_one, ← hp, Nat.cast_mul]
      simp [w, Z, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    calc
      _ = ∑ n ∈ Icc 1 D, ∑ z ∈ n.divisorsAntidiagonal, w z :=
        sum_congr rfl fun n _ => expand n
      _ ≤ ∑ z ∈ (Icc 1 D) ×ˢ (Icc 1 D), w z :=
        sum_factor_pairs_le_rectangle D w (fun z => by dsimp [w]; positivity)
      _ = (∑ a ∈ Icc 1 D, (Z a : ℝ) / a) * ∑ b ∈ Icc 1 D, (b : ℝ)⁻¹ := by
        rw [sum_product, Finset.sum_mul]
        simp [w, Finset.mul_sum]
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => by positivity)

#print axioms zeta_pow_reciprocal_sum_le

end Andrica.Tasks.A1_08c
