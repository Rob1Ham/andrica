import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Andrica

open Finset

/-- Pair a subset avoiding one fixed label with the subset obtained by inserting it. -/
private theorem marked_subset_cancellation {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (u : Finset α) :
    (∑ s ∈ u.powerset, (-1 : ℝ) ^ s.card * ∑ q ∈ s, w q) =
      -(∑ q : α, if u = {q} then w q else 0) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha _ =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    have hpair (s : Finset α) (hs : s ∈ u.powerset) :
        (-1 : ℝ) ^ s.card * (∑ q ∈ s, w q) +
          (-1 : ℝ) ^ (insert a s).card * (∑ q ∈ insert a s, w q) =
        (-1 : ℝ) ^ s.card * (-w a) := by
      have ha' : a ∉ s := fun h ↦ ha (mem_powerset.mp hs h)
      rw [card_insert_of_notMem ha', sum_insert ha', pow_succ]
      ring
    rw [sum_congr rfl hpair, ← sum_mul]
    by_cases hu : u = ∅
    · subst u
      simp
    · have hsign : (∑ s ∈ u.powerset, (-1 : ℝ) ^ s.card) = 0 := by
        exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr hu)
      have hne (q : α) : insert a u ≠ {q} := by
        intro he
        have hc := congrArg Finset.card he
        rw [card_insert_of_notMem ha, card_singleton] at hc
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
        omega
      simp [hsign, hne]

/-- The marked inclusion-exclusion sum is minus the weight of draws missing a single label. -/
theorem marked_powerset_sum_eq_missing_factor {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (m : ℕ) :
    (∑ s : Finset α, (-1 : ℝ) ^ s.card * (∑ q ∈ s, w q) *
        (∑ q ∈ (univ \ s), w q) ^ m) =
      -(∑ x : Fin m → α, (∏ i, w (x i)) *
        ∑ q : α, if (univ \ univ.image x) = {q} then w q else 0) := by
  classical
  let missing := fun x : Fin m → α ↦ univ \ univ.image x
  let mark := fun s : Finset α ↦ (-1 : ℝ) ^ s.card * ∑ q ∈ s, w q
  have hdraw (s : Finset α) :
      (∑ q ∈ (univ \ s), w q) ^ m =
        ∑ x : Fin m → α, if s ⊆ missing x then ∏ i, w (x i) else 0 := by
    rw [sum_pow', ← sum_filter]
    have hsets : Fintype.piFinset (fun _ : Fin m ↦ univ \ s) =
        univ.filter (fun x : Fin m → α ↦ s ⊆ missing x) := by
      ext x
      simp only [Fintype.mem_piFinset, mem_sdiff, mem_univ, true_and, mem_filter]
      constructor
      · intro h q hq
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        rintro hin
        obtain ⟨i, _, rfl⟩ := mem_image.mp hin
        exact h i hq
      · intro h i hi
        exact (mem_sdiff.mp (h hi)).2 (mem_image_of_mem x (mem_univ i))
    rw [hsets]
  change (∑ s : Finset α, mark s * _) = - _
  conv_lhs => simp only [hdraw, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  have hsub : univ.filter (fun s : Finset α ↦ s ⊆ missing x) = (missing x).powerset := by
    ext s
    simp
  rw [← sum_filter, hsub, ← sum_mul]
  change (∑ s ∈ (missing x).powerset, (-1 : ℝ) ^ s.card * ∑ q ∈ s, w q) *
    (∏ i, w (x i)) = -((∏ i, w (x i)) * ∑ q : α, if missing x = {q} then w q else 0)
  rw [marked_subset_cancellation]
  ring

end Andrica

#print axioms Andrica.marked_powerset_sum_eq_missing_factor
