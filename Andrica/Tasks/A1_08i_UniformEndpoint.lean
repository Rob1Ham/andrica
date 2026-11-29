import Andrica.DampedPerronInterval
import Mathlib.NumberTheory.Divisors

open Filter Finset

namespace Andrica.Tasks.A1_08i

private theorem charge_mem_Icc (η z : ℝ) (hη : 0 ≤ η) :
    0 ≤ Andrica.perronEndpointCharge η z ∧ Andrica.perronEndpointCharge η z ≤ 1/2 := by
  rw [Andrica.perronEndpointCharge]
  split_ifs
  · norm_num
  · exact ⟨le_min (by norm_num) (div_nonneg hη (mul_nonneg Real.pi_pos.le (abs_nonneg _))),
      min_le_left _ _⟩

/-- A bound for the integral ceiling of C at large x extends to the real
divisor exponent C at all x≥2, with the same logarithmic exponent L. -/
theorem uniform_endpoint_of_eventual_ceiling (α C : ℝ) (hα : 0 < α) (_hC : 0 ≤ C)
    (L : ℕ) (K : ℝ) (hK : 0 < K)
    (hev : ∀ᶠ x : ℝ in atTop, ∀ (η a : ℝ) (S : Finset ℕ),
      0 < η → η ≤ 1 → x/2 ≤ a → a ≤ 4*x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x) →
      ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ * Andrica.perronEndpointCharge η (Real.log (a/n)) ≤
        K*(x*η+x^α)*(1+Real.log x)^L) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ (x η a : ℝ) (S : Finset ℕ),
      2 ≤ x → 0 < η → η ≤ 1 → x/2 ≤ a → a ≤ 4*x →
      (∀ n ∈ S, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x) →
      ∑ n ∈ S, (n.divisors.card : ℝ)^C * Andrica.perronEndpointCharge η (Real.log (a/n)) ≤
        K'*(x*η+x^α)*(1+Real.log x)^L := by
  classical
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  let A := Icc 1 ⌈2*X⌉₊
  let M : ℝ := ∑ n ∈ A, (n.divisors.card : ℝ)^⌈C⌉₊
  refine ⟨max K M, hK.trans_le (le_max_left _ _), ?_⟩
  intro x η a S hx hη hη1 hax hxa hS
  have hn (n : ℕ) (hn : n ∈ S) : 0 < n := by
    have hx' := (hS n hn).1
    exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hpow (n : ℕ) (hmem : n ∈ S) :
      (n.divisors.card : ℝ)^C ≤ (n.divisors.card : ℝ)^⌈C⌉₊ := by
    have hdiv : 0 < n.divisors.card := card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (hn n hmem).ne'⟩⟩
    have hone : (1 : ℝ) ≤ n.divisors.card := by exact_mod_cast hdiv
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hone (Nat.le_ceil C)
  have hmajor : ∑ n ∈ S, (n.divisors.card : ℝ)^C * Andrica.perronEndpointCharge η (Real.log (a/n)) ≤
      ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ * Andrica.perronEndpointCharge η (Real.log (a/n)) :=
    sum_le_sum fun n hmem => mul_le_mul_of_nonneg_right (hpow n hmem) (charge_mem_Icc _ _ hη.le).1
  apply hmajor.trans
  have hx1 : 1 ≤ x := by linarith
  have hsize : 1 ≤ x*η + x^α := by
    have := Real.one_le_rpow hx1 hα.le
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) hη.le]
  have hlog : 1 ≤ (1+Real.log x)^L :=
    one_le_pow₀ (by linarith [Real.log_nonneg hx1])
  by_cases hb : X ≤ x
  · apply (hX x hb η a S hη hη1 hax hxa hS).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K M) (by linarith)) (by linarith)
  · have hsub : S ⊆ A := by
      intro n hmem
      apply mem_Icc.mpr
      refine ⟨hn n hmem, ?_⟩
      have hu : (n : ℝ) ≤ 2*X := by linarith [(hS n hmem).2]
      exact_mod_cast hu.trans (Nat.le_ceil _)
    have hm : ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ *
        Andrica.perronEndpointCharge η (Real.log (a/n)) ≤ M := by
      calc
        _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ)^⌈C⌉₊ := by
          apply sum_le_sum
          intro n hmem
          apply mul_le_of_le_one_right (by positivity)
          linarith [(charge_mem_Icc η (Real.log (a/n)) hη.le).2]
        _ ≤ M := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hk' : 0 ≤ max K M := hK.le.trans (le_max_left _ _)
    exact hm.trans ((le_max_right K M).trans
      ((le_mul_of_one_le_right hk' hsize).trans
        (le_mul_of_one_le_right (mul_nonneg hk' (by linarith)) hlog)))

#print axioms uniform_endpoint_of_eventual_ceiling

end Andrica.Tasks.A1_08i
