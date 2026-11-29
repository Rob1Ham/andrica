import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Andrica

private theorem cofactor_multiples_card (u v d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc u v).filter (d ∣ ·)).card = v / d - u / d := by
  rw [← Nat.card_Ioc (u / d) (v / d)]
  symm
  refine Finset.card_bij (fun k _ ↦ k * d) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hd).mp hlo, (Nat.le_div_iff_mul_le hd).mp hhi⟩,
      dvd_mul_left d k⟩
  · intro k _ l _ h
    exact Nat.mul_right_cancel hd h
  · intro k hk
    obtain ⟨hI, l, rfl⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
    rw [Nat.mul_comm d l] at hlo hhi ⊢
    exact ⟨l, Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hd).mpr hlo, (Nat.le_div_iff_mul_le hd).mpr hhi⟩, rfl⟩

private theorem cofactor_square_expansion (A D : Finset ℕ) (w : ℕ → ℝ) :
    ∑ k ∈ A, (∑ a ∈ D, if a ∣ k then w a else 0) ^ 2 =
      ∑ a ∈ D, ∑ b ∈ D, w a * w b * ((A.filter (Nat.lcm a b ∣ ·)).card : ℝ) := by
  classical
  have hsq (k : ℕ) :
      (∑ a ∈ D, if a ∣ k then w a else 0) ^ 2 =
        ∑ a ∈ D, ∑ b ∈ D, if Nat.lcm a b ∣ k then w a * w b else 0 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases ha : a ∣ k <;> by_cases hb : b ∣ k <;> simp [Nat.lcm_dvd_iff, ha, hb]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- An arbitrary normalized Selberg square bounds prime partners above its radius.
The signed least-common-multiple sums pool all selected labels before taking any
absolute values. Natural subtraction also covers empty windows. -/
theorem prime_cofactor_count_le_selberg_floor (X Y R : ℕ) (Q : Finset ℕ)
    (w : ℕ → ℝ) (hR : 1 ≤ R) (hw : w 1 = 1) (hQ : ∀ q ∈ Q, 0 < q) :
    (∑ q ∈ Q, (((Finset.Ioc (X / q) (Y / q)).filter
      (fun k => k.Prime ∧ R < k)).card : ℝ)) ≤
      ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R, w a * w b *
        ∑ q ∈ Q, ((Y / (q * Nat.lcm a b) - X / (q * Nat.lcm a b) : ℕ) : ℝ) := by
  classical
  clear hQ -- With natural division a zero label would also give an empty row.
  let D := Finset.Icc 1 R
  let A (q : ℕ) := Finset.Ioc (X / q) (Y / q)
  have hprime (k : ℕ) (hk : k.Prime) (hkR : R < k) :
      (∑ a ∈ D, if a ∣ k then w a else 0) = 1 := by
    have h1 : 1 ∈ D := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · simp [hw]
    · intro a ha hne
      have hlt := (Finset.mem_Icc.mp ha).2.trans_lt hkR
      have hnot : ¬ a ∣ k := fun h ↦ ((Nat.dvd_prime hk).mp h).elim hne hlt.ne
      simp [hnot]
  calc
    _ ≤ ∑ q ∈ Q, ∑ k ∈ A q, (∑ a ∈ D, if a ∣ k then w a else 0) ^ 2 := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      let F := (A q).filter (fun k ↦ k.Prime ∧ R < k)
      calc
        (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
        _ = ∑ k ∈ F, (∑ a ∈ D, if a ∣ k then w a else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨hp, hgt⟩ := (Finset.mem_filter.mp hk).2
          rw [hprime k hp hgt, one_pow]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _
    _ = ∑ q ∈ Q, ∑ a ∈ D, ∑ b ∈ D, w a * w b *
          ((Y / (q * Nat.lcm a b) - X / (q * Nat.lcm a b) : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [cofactor_square_expansion]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have hpos := Nat.lcm_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      simp only [A, cofactor_multiples_card _ _ _ hpos, Nat.div_div_eq_div_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]

end Andrica

#print axioms Andrica.prime_cofactor_count_le_selberg_floor
