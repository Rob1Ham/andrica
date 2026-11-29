import Andrica.DampedPerronInterval

open Finset

namespace Andrica.Tasks.A1_08j

/-- Finite damped Perron inversion for complex coefficients on a positive
integer support, including the right endpoint of the interval. -/
theorem weighted_dampedPerronInterval_error (S : Finset ℕ) (c : ℕ → ℂ) (a b η T : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hT : 0 ≤ T)
    (hS : ∀ n ∈ S, 0 < n) :
    ‖(∑ n ∈ S.filter (fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b), c n) -
      ∑ n ∈ S, (Andrica.dampedPerronInterval η T (Real.log (a/n)) (Real.log (b/n)) : ℂ) * c n‖ ≤
      (∑ n ∈ S, ‖c n‖ * (Andrica.perronEndpointCharge η (Real.log (a/n)) +
        Andrica.perronEndpointCharge η (Real.log (b/n)))) +
      Real.log (b/a) * Real.exp (-η*T) / (Real.pi*η) * ∑ n ∈ S, ‖c n‖ := by
  classical
  let P := fun n : ℕ => a < (n : ℝ) ∧ (n : ℝ) ≤ b
  let step := fun n : ℕ => if P n then (1 : ℝ) else 0
  let u := fun n : ℕ => Real.log (a/n)
  let v := fun n : ℕ => Real.log (b/n)
  let F := fun n : ℕ => Andrica.dampedPerronInterval η T (u n) (v n)
  let E := fun n : ℕ => Andrica.perronEndpointCharge η (u n) + Andrica.perronEndpointCharge η (v n)
  let R := Real.log (b/a) * Real.exp (-η*T) / (Real.pi*η)
  have hb := ha.trans_le hab
  have hpoint (n : ℕ) (hn : n ∈ S) : |step n - F n| ≤ E n + R := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hS n hn
    have hup : u n < 0 ↔ a < (n : ℝ) :=
      (Real.log_neg_iff (div_pos ha hn')).trans (div_lt_one hn')
    have hvp : 0 ≤ v n ↔ (n : ℝ) ≤ b :=
      (Real.log_nonneg_iff (div_pos hb hn')).trans (one_le_div hn')
    have huv : u n ≤ v n :=
      Real.log_le_log (div_pos ha hn') (div_le_div_of_nonneg_right hab hn'.le)
    have hwidth : v n - u n = Real.log (b/a) := by
      dsimp [u, v]
      rw [Real.log_div hb.ne' hn'.ne', Real.log_div ha.ne' hn'.ne', Real.log_div hb.ne' ha.ne']
      ring
    simpa only [step, P, F, E, R, hup, hvp, hwidth] using
      Andrica.dampedPerronInterval_error η T (u n) (v n) hη hT huv
  have hfilter : (∑ n ∈ S.filter P, c n) = ∑ n ∈ S, (step n : ℂ) * c n := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro n _
    change (if P n then c n else 0) = (step n : ℂ) * c n
    by_cases h : P n
    · simp only [step, ite_eq_left h, Complex.ofReal_one, one_mul]
    · simp only [step, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  change ‖(∑ n ∈ S.filter P, c n) - ∑ n ∈ S, (F n : ℂ) * c n‖ ≤
    (∑ n ∈ S, ‖c n‖ * E n) + R * ∑ n ∈ S, ‖c n‖
  rw [hfilter, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ S, ‖(step n : ℂ) * c n - (F n : ℂ) * c n‖ := norm_sum_le ..
    _ ≤ ∑ n ∈ S, (‖c n‖ * E n + R * ‖c n‖) := by
      apply sum_le_sum
      intro n hn
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hpoint n hn) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, mul_sum]

#print axioms weighted_dampedPerronInterval_error

end Andrica.Tasks.A1_08j
