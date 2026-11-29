import Andrica.RichertWeightedSieveIdentity

/-!
# Counting the positive Richert support

Discarding integers divisible by a prime square in the sieve range costs at most
one unit of weight per integer. Every remaining rough integer of positive
weight satisfies the Richert almost-prime criterion.
-/

namespace Andrica

open Finset

/-- Rough integers with positive Richert weight and at most `r` prime factors
counted with multiplicity, squarefree on the weighted prime range. -/
noncomputable def richertSupport (A : Finset ℕ) (r z : ℕ) (Λ y : ℝ) : Finset ℕ := by
  classical
  exact A.filter (fun m ↦ (∀ p ∈ z.primesBelow, ¬ p ∣ m) ∧
    (∀ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow, ¬ p ^ 2 ∣ m) ∧
    0 < richertWeight Λ y z m ∧ m.primeFactorsList.length ≤ r)

/-- The total rough Richert weight is at most the number of integers with a
prime square divisor in the sieve range plus the cardinality of its positive
almost-prime support. -/
theorem richert_sum_le_card_sq_dvd_add_card_support (A : Finset ℕ) (hA : ∀ m ∈ A, 1 ≤ m)
    {r z : ℕ} {Λ y : ℝ} (hz : 2 ≤ z) (hΛ : 0 < Λ) (hy : 1 < y)
    (hlog : ∀ m ∈ A, Real.log (m : ℝ) < (((r + 1 : ℕ) : ℝ) - Λ) * Real.log y) :
    (∑ m ∈ A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m), richertWeight Λ y z m) ≤
      ((A.filter (fun m ↦ ∃ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow,
        p ^ 2 ∣ m)).card : ℝ) + ((richertSupport A r z Λ y).card : ℝ) := by
  classical
  let rough := A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)
  let bad (m : ℕ) := ∃ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow, p ^ 2 ∣ m
  let support := richertSupport A r z Λ y
  have weight_le_one (m : ℕ) : richertWeight Λ y z m ≤ 1 := by
    apply sub_le_self _ (mul_nonneg (one_div_nonneg.mpr hΛ.le) ?_)
    refine Finset.sum_nonneg fun p hp ↦ ?_
    split_ifs with hpm
    · obtain ⟨hp_lt, hp_prime⟩ := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
      have hp_le_y : (p : ℝ) ≤ y :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hp_lt)).trans (Nat.floor_le (by linarith))
      exact sub_nonneg.mpr ((div_le_one (Real.log_pos hy)).mpr
        (Real.log_le_log (by exact_mod_cast hp_prime.pos) hp_le_y))
    · exact le_rfl
  have hpoint (m : ℕ) (hm : m ∈ rough) :
      richertWeight Λ y z m ≤
        (if bad m then 1 else 0 : ℝ) + (if m ∈ support then 1 else 0 : ℝ) := by
    by_cases hb : bad m
    · rw [ite_eq_left hb]
      exact (weight_le_one m).trans (le_add_of_nonneg_right (by split <;> norm_num))
    rw [ite_eq_right hb, zero_add]
    by_cases hw : 0 < richertWeight Λ y z m
    · obtain ⟨hmA, hmrough⟩ := Finset.mem_filter.mp hm
      have hsq : ∀ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow, ¬ p ^ 2 ∣ m :=
        fun p hp hpm ↦ hb ⟨p, hp, hpm⟩
      have hsupp : m ∈ support := Finset.mem_filter.mpr ⟨hmA, hmrough, hsq, hw,
        primeFactorsList_length_le_of_richertWeight_pos (hA m hmA) hz hΛ hy
          hmrough hsq (hlog m hmA) hw⟩
      simpa only [ite_eq_left hsupp] using weight_le_one m
    · exact (le_of_not_gt hw).trans (by split <;> norm_num)
  have hbad : rough.filter bad ⊆ A.filter bad :=
    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have hsupport : rough.filter (· ∈ support) = support := by
    ext m
    constructor
    · exact fun hm ↦ (Finset.mem_filter.mp hm).2
    · intro hm
      obtain ⟨hmA, hmrough, _⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmA, hmrough⟩, hm⟩
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, hsupport] at h
  exact h.trans (add_le_add (Nat.cast_le.mpr (Finset.card_le_card hbad)) le_rfl)

end Andrica

#print axioms Andrica.richert_sum_le_card_sq_dvd_add_card_support
