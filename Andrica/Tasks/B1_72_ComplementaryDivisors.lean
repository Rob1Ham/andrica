import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace Andrica

/-- Selecting complementary indices divisible by a modulus selects the divisors of the quotient. -/
theorem divisors_filter_dvd_complement {c m : ℕ} (hm : m ∣ c) :
    c.divisors.filter (fun d => m ∣ c / d) = (c / m).divisors := by
  by_cases hc : c = 0
  · simp [hc]
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hc)
  have hquot := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hm) hmpos
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, h⟩
    refine ⟨?_, Nat.ne_of_gt hquot⟩
    rw [Nat.dvd_div_iff_mul_dvd hm, Nat.mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hd).mp h
  · rintro ⟨h, _⟩
    have hd := dvd_trans h (Nat.div_dvd_of_dvd hm)
    refine ⟨⟨hd, hc⟩, (Nat.dvd_div_iff_mul_dvd hd).mpr ?_⟩
    rw [Nat.mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hm).mp h

/-- The large prime-power sum on multiples of a complementary index, including repeated powers. -/
theorem vonMangoldt_sum_dvd_complement_gt {c m : ℕ} (hm : m ∣ c) (D : ℕ) :
    (∑ d ∈ c.divisors.filter (fun d => m ∣ c / d ∧ D < d), ArithmeticFunction.vonMangoldt d) =
      Real.log ((c / m : ℕ) : ℝ) -
        ∑ d ∈ (c / m).divisors.filter (fun d => d ≤ D), ArithmeticFunction.vonMangoldt d := by
  rw [← Finset.filter_filter, divisors_filter_dvd_complement hm, eq_sub_iff_add_eq]
  have h := Finset.sum_filter_add_sum_filter_not (c / m).divisors
    (fun d => D < d) ArithmeticFunction.vonMangoldt
  simpa only [not_lt, ArithmeticFunction.vonMangoldt_sum] using h

end Andrica
