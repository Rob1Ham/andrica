import Andrica.OptimalSeventeenThirtiethsWeylGateway
import Andrica.Tasks.A1_04f_SquareRecurrence

namespace Andrica

/-- The squared maximum of the divisor counts up to `u² ≤ 4T` costs at most `K T^ε`. -/
theorem maxDivisorsToSquare_sq_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (u : ℕ) (T : ℝ), 1 ≤ u → 1 ≤ T → (u : ℝ)^2 ≤ 4*T →
      (maxDivisorsToSquare u : ℝ)^2 ≤ K*T^ε := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_le_const_mul_rpow_of_pos (half_pos hε)
  have hC2 : 1 ≤ C^2 := by nlinarith [sq_nonneg (C-1)]
  refine ⟨C^2 * (4 : ℝ)^ε,
    one_le_mul_of_one_le_of_one_le hC2 (Real.one_le_rpow (by norm_num) hε.le), ?_⟩
  intro u T hu hT hcut
  have hs : (Finset.Icc 1 (u^2)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow 2 u hu⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup _ hs (fun k : ℕ ↦ k.divisors.card)
  obtain ⟨hk1, hku⟩ := Finset.mem_Icc.mp hk
  have hkT : (k : ℝ) ≤ 4*T := (show (k : ℝ) ≤ (u : ℝ)^2 by exact_mod_cast hku).trans hcut
  have hexp : ε/2 * (2 : ℕ) = ε := by push_cast; ring
  rw [show maxDivisorsToSquare u = k.divisors.card from hmax]
  calc
    _ ≤ (C * (k : ℝ)^(ε/2))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv k hk1) 2
    _ = C^2 * (k : ℝ)^ε := by rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k), hexp]
    _ ≤ C^2 * (4*T)^ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg k) hkT hε.le) (sq_nonneg _)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ T)]; ring

end Andrica
