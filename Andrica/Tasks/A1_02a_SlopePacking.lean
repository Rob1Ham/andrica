import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Andrica

/-- Separation of consecutive slopes bounds their total multiplicity. -/
theorem slope_weight_sum_le {s : Finset ℝ} {w : ℝ → ℕ} {C lo hi : ℝ}
    (hcard : 2 ≤ s.card) (hC : 0 ≤ C)
    (hbounds : ∀ x ∈ s, lo ≤ x ∧ x ≤ hi)
    (hw : ∀ x ∈ s, 0 < w x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x < y →
      (w x : ℝ) * (w y : ℝ) ≤ C * (y - x)) :
    (∑ x ∈ s, (w x : ℝ)) ≤ 2 * C * (hi - lo) := by
  classical
  induction s using Finset.induction_on_max generalizing hi with
  | empty => simp at hcard
  | insert a t hlt ih =>
    have ha : a ∉ t := fun h => (lt_irrefl a) (hlt a h)
    have ha' : a ∈ insert a t := Finset.mem_insert_self a t
    have hsub : t ⊆ insert a t := Finset.subset_insert a t
    rw [Finset.card_insert_of_notMem ha] at hcard
    have ht : t.Nonempty := Finset.card_pos.mp (by omega)
    let b := t.max' ht
    have hb : b ∈ t := t.max'_mem ht
    have hba : b < a := hlt b hb
    have hab := hsep b (hsub hb) a ha' hba
    have hwa : (1 : ℝ) ≤ w a := by exact_mod_cast hw a ha'
    have hwb : (1 : ℝ) ≤ w b := by exact_mod_cast hw b (hsub hb)
    have hpay_a : (w a : ℝ) ≤ C * (a - b) :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hwb).trans hab
    have hpay_b : (w b : ℝ) ≤ C * (a - b) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hwa).trans hab
    have hahi := (hbounds a ha').2
    have hlob := (hbounds b (hsub hb)).1
    rw [Finset.sum_insert ha]
    by_cases htwo : 2 ≤ t.card
    · have hsum := ih (hi := b) htwo
          (fun x hx => ⟨(hbounds x (hsub hx)).1, t.le_max' x hx⟩)
          (fun x hx => hw x (hsub hx))
          (fun x hx y hy => hsep x (hsub hx) y (hsub hy))
      nlinarith [mul_nonneg hC (sub_nonneg.mpr hahi),
        mul_nonneg hC (sub_nonneg.mpr hba.le)]
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      have hbc : b = c := by simpa [hc] using hb
      rw [hc, Finset.sum_singleton, ← hbc]
      nlinarith [mul_nonneg hC (sub_nonneg.mpr hahi),
        mul_nonneg hC (sub_nonneg.mpr hlob)]

end Andrica
