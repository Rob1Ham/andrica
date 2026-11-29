import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Andrica.Tasks.A1_08a

private theorem card_divisors_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let pairs := a.divisors ×ˢ b.divisors
  have cover : (a * b).divisors ⊆ pairs.image (fun z : ℕ × ℕ => z.1 * z.2) := by
    intro d hd
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx, ha⟩, Nat.mem_divisors.mpr ⟨hy, hb⟩⟩, rfl⟩
  exact (Finset.card_le_card cover).trans
    (Finset.card_image_le.trans (by simp [pairs]))

/-- The k-th power of the divisor count is bounded by the number of ordered
factorizations into 2^k positive factors. -/
theorem divisor_moment_le_convolution_pow (k n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ k ≤ (ArithmeticFunction.zeta ^ (2 ^ k)) n := by
  induction k generalizing n with
  | zero => simp [ArithmeticFunction.zeta_apply_ne hn]
  | succ k ih =>
    let Z := ArithmeticFunction.zeta ^ (2 ^ k)
    have hpower : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    rw [hpower, pow_add ArithmeticFunction.zeta, ArithmeticFunction.mul_apply]
    calc
      n.divisors.card ^ (k + 1) =
          ∑ _z ∈ n.divisorsAntidiagonal, n.divisors.card ^ k := by
            rw [Nat.sum_divisorsAntidiagonal (fun _ _ => n.divisors.card ^ k)]
            simp [pow_succ, Nat.mul_comm]
      _ ≤ ∑ z ∈ n.divisorsAntidiagonal, Z z.1 * Z z.2 := by
          apply Finset.sum_le_sum
          intro z hz
          obtain ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
          have hprod := (Nat.mem_divisorsAntidiagonal.mp hz).1
          calc
            n.divisors.card ^ k ≤ (z.1.divisors.card * z.2.divisors.card) ^ k := by
              rw [← hprod]
              exact Nat.pow_le_pow_left (card_divisors_mul_le ha hb) k
            _ = z.1.divisors.card ^ k * z.2.divisors.card ^ k := by rw [mul_pow]
            _ ≤ Z z.1 * Z z.2 := Nat.mul_le_mul (ih _ ha) (ih _ hb)

#print axioms divisor_moment_le_convolution_pow

end Andrica.Tasks.A1_08a
