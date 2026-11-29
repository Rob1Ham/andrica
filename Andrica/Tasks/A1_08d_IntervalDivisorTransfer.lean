import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Andrica.Tasks.A1_08d

open Finset

/-- Even with both endpoints included, the spacing of multiples bounds their count. -/
private theorem card_multiples_le {S : Finset ℕ} {a h : ℝ} {d : ℕ}
    (hd : 0 < d) (hh : 0 ≤ h)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + h) :
    (((S.filter (d ∣ ·)).card : ℕ) : ℝ) ≤ h / d + 1 := by
  classical
  let T := S.filter (d ∣ ·)
  let Q := T.image (· / d)
  have hcard : Q.card = T.card := by
    apply Finset.card_image_of_injOn
    intro n hn m hm heq
    have hnd := (Finset.mem_filter.mp hn).2
    have hmd := (Finset.mem_filter.mp hm).2
    simpa only [Nat.div_mul_cancel hnd, Nat.div_mul_cancel hmd] using
      congrArg (· * d) heq
  change (T.card : ℝ) ≤ h / d + 1
  rw [← hcard]
  by_cases hQ : Q.Nonempty
  · let lo := Q.min' hQ
    let hi := Q.max' hQ
    have hbound (q : ℕ) (hq : q ∈ Q) : a ≤ (q : ℝ) * d ∧ (q : ℝ) * d ≤ a + h := by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      have ⟨hnS, hnd⟩ := Finset.mem_filter.mp hn
      simpa only [← Nat.cast_mul, Nat.div_mul_cancel hnd] using hS n hnS
    have hlo := (hbound lo (Q.min'_mem hQ)).1
    have hhi := (hbound hi (Q.max'_mem hQ)).2
    have hlohi : lo ≤ hi := Q.min'_le hi (Q.max'_mem hQ)
    have hsub : Q ⊆ Finset.Icc lo hi := fun q hq =>
      Finset.mem_Icc.mpr ⟨Q.min'_le _ hq, Q.le_max' _ hq⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hn : Q.card + lo ≤ hi + 1 := by omega
    have hr : (Q.card : ℝ) + lo ≤ hi + 1 := by exact_mod_cast hn
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    have hgap : (Q.card : ℝ) - 1 ≤ h / d := by
      apply (le_div_iff₀ hdr).mpr
      nlinarith [mul_le_mul_of_nonneg_right hr hdr.le]
    linarith
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Transfer a pointwise weight with a small-divisor witness to a short-interval sum. -/
theorem sum_le_small_divisor_harmonic {S : Finset ℕ} {D : ℕ} {a h : ℝ}
    {mass weight : ℕ → ℝ} (hD : (D : ℝ) ≤ h)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + h)
    (hw : ∀ d ∈ Finset.Icc 1 D, 0 ≤ weight d)
    (hwitness : ∀ n ∈ S, ∃ d ∈ Finset.Icc 1 D, d ∣ n ∧ mass n ≤ weight d) :
    ∑ n ∈ S, mass n ≤ 2 * h * ∑ d ∈ Finset.Icc 1 D, weight d / d := by
  classical
  have hh : 0 ≤ h := (Nat.cast_nonneg D).trans hD
  calc
    ∑ n ∈ S, mass n ≤ ∑ n ∈ S, ∑ d ∈ Finset.Icc 1 D,
        if d ∣ n then weight d else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨d, hd, hdvd, hm⟩ := hwitness n hn
      exact hm.trans (by
        simpa only [ite_eq_left hdvd] using
          (Finset.single_le_sum (fun j hj => show 0 ≤ (if j ∣ n then weight j else 0) by
            split_ifs; exacts [hw j hj, le_rfl]) hd))
    _ = ∑ d ∈ Finset.Icc 1 D, (((S.filter (d ∣ ·)).card : ℕ) : ℝ) * weight d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ d ∈ Finset.Icc 1 D, 2 * h * (weight d / d) := by
      apply Finset.sum_le_sum
      intro d hd
      have ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdh : (d : ℝ) ≤ h := (Nat.cast_le.mpr hdD).trans hD
      have hone : 1 ≤ h / d := (le_div_iff₀ hdr).mpr (by simpa using hdh)
      calc
        _ ≤ (h / d + 1) * weight d :=
          mul_le_mul_of_nonneg_right (card_multiples_le hd1 hh hS) (hw d hd)
        _ ≤ (h / d + h / d) * weight d :=
          mul_le_mul_of_nonneg_right (add_le_add_right hone _) (hw d hd)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm

#print axioms sum_le_small_divisor_harmonic

end Andrica.Tasks.A1_08d
