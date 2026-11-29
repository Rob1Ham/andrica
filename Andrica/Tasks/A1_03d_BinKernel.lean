import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Andrica

/-- Upper bound for the squared sinc when the two frequencies lie in bins this far apart. -/
noncomputable def tentBinKernel (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else (1/8 : ℝ) * (1 / ((d : ℝ)-1) - 1 / (d : ℝ))

/-- The two tails of the kernel telescope after the three central bins. -/
theorem sum_tentBinKernel_le (s : Finset ℤ) (k : ℤ) :
    (∑ l ∈ s, tentBinKernel (k-l).natAbs) ≤ 13/4 := by
  classical
  let ball (n : ℕ) := Finset.Icc (k - (n : ℤ)) (k + (n : ℤ))
  let row (n : ℕ) := ∑ l ∈ ball n, tentBinKernel (k-l).natAbs
  have step (n : ℕ) : row (n+1) = row n + 2 * tentBinKernel (n+1) := by
    let a : ℤ := k - (n+1 : ℕ)
    let b : ℤ := k + (n+1 : ℕ)
    have hb : ball (n+1) = insert a (insert b (ball n)) := by
      ext l
      simp only [a, b, ball, Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have ha : a ∉ insert b (ball n) := by
      simp only [a, b, ball, Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hb' : b ∉ ball n := by
      simp only [b, ball, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
    have hleft : (k-a).natAbs = n+1 := by
      rw [show k - a = ((n + 1 : ℕ) : ℤ) by dsimp [a]; omega]
      rfl
    have hright : (k-b).natAbs = n+1 := by
      rw [show k - b = -((n + 1 : ℕ) : ℤ) by dsimp [b]; omega, Int.natAbs_neg]
      rfl
    simp only [row, hb, Finset.sum_insert ha, Finset.sum_insert hb', hleft, hright]
    ring
  have telescopes (n : ℕ) : row (n+1) = 13/4 - (1/4 : ℝ) / (n+1) := by
    induction n with
    | zero => rw [step 0]; norm_num [row, ball, tentBinKernel]
    | succ n ih =>
      rw [step, ih, tentBinKernel, ite_eq_right (by omega)]
      push_cast
      ring
  have hnonneg (d : ℕ) : 0 ≤ tentBinKernel d := by
    unfold tentBinKernel
    split_ifs with h
    · norm_num
    · have hd : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
      apply mul_nonneg (by norm_num)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  let R := s.sup (fun l => (k-l).natAbs)
  have hsub : s ⊆ ball (R+1) := by
    intro l hl
    have hdist : (k-l).natAbs ≤ R := Finset.le_sup (f := fun l => (k-l).natAbs) hl
    have habs : |k-l| ≤ (R : ℤ) := by
      simpa only [Int.natCast_natAbs] using (show ((k-l).natAbs : ℤ) ≤ R by exact_mod_cast hdist)
    obtain ⟨_, _⟩ := abs_le.mp habs
    apply Finset.mem_Icc.mpr
    omega
  calc
    _ ≤ row (R+1) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hnonneg _)
    _ ≤ _ := by rw [telescopes]; exact sub_le_self _ (by positivity)

end Andrica
