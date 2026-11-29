import Andrica.DampedPerronInterval

namespace Andrica.Tasks.A1_08e

open Finset

private theorem distance_div_le_abs_log {a k M : ℝ} (ha : 0 < a) (hk : 0 < k)
    (haM : a ≤ M) (hkM : k ≤ M) : |a-k|/M ≤ |Real.log (a/k)| := by
  rcases le_total k a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h) ha haM).trans ?_
    refine le_trans ?_ (le_abs_self _)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk ha)
    rw [Real.log_div hk.ne' ha.ne'] at hlog
    rw [Real.log_div ha.ne' hk.ne', sub_div, div_self ha.ne']
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hk hkM).trans ?_
    refine le_trans ?_ (neg_le_abs _)
    rw [sub_div, div_self hk.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos ha hk)]

private theorem shell_charge_le {a k M η s : ℝ} (ha : 0 < a) (hk : 0 < k)
    (haM : a ≤ M) (hkM : k ≤ M) (hη : 0 ≤ η) (hs : 0 < s) (hfar : s ≤ |a-k|) :
    Andrica.perronEndpointCharge η (Real.log (a/k)) ≤ M*η/(Real.pi*s) := by
  have hM := ha.trans_le haM
  have hlog := (div_le_div_of_nonneg_right hfar hM.le).trans
    (distance_div_le_abs_log ha hk haM hkM)
  have hpos := (div_pos hs hM).trans_le hlog
  rw [Andrica.perronEndpointCharge, ite_eq_right (abs_pos.mp hpos)]
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ η / (Real.pi * (s/M)) := div_le_div_of_nonneg_left hη
      (mul_pos Real.pi_pos (div_pos hs hM)) (mul_le_mul_of_nonneg_left hlog Real.pi_pos.le)
    _ = _ := by field_simp

/-- An interval mass bound above scale r controls the middle Perron kernel
at the endpoint and on both sides of every dyadic shell. -/
theorem perronEndpointCharge_sum_le (S : Finset ℕ) (w : ℕ → ℝ) (a r M η A : ℝ) (J : ℕ)
    (ha : 0 < a) (hr : 0 < r) (haM : a ≤ M) (hη : 0 ≤ η) (_hA : 0 ≤ A)
    (hS : ∀ k ∈ S, 0 < k ∧ (k : ℝ) ≤ M) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hmass : ∀ U ⊆ S, ∀ y t : ℝ, r ≤ t →
      (∀ k ∈ U, y ≤ (k : ℝ) ∧ (k : ℝ) ≤ y+t) → ∑ k ∈ U, w k ≤ A*t)
    (hcover : ∀ k ∈ S, |a-(k : ℝ)| ≤ 2^J*r) :
    ∑ k ∈ S, w k * Andrica.perronEndpointCharge η (Real.log (a/k)) ≤
      A*(r+(2*M*η/Real.pi)*J) := by
  classical
  let c := fun k : ℕ => Andrica.perronEndpointCharge η (Real.log (a/k))
  change ∑ k ∈ S, w k * c k ≤ _
  induction J generalizing S with
  | zero =>
    have hhalf (k : ℕ) : c k ≤ 1/2 := by
      dsimp [c, Andrica.perronEndpointCharge]
      split_ifs <;> simp
    have htotal := hmass S Subset.rfl (a-r) (2*r) (by linarith) (by
      intro k hk
      have ⟨hl, hu⟩ := abs_le.mp (hcover k hk)
      constructor <;> linarith [show (2:ℝ)^0 = 1 by norm_num])
    calc
      _ ≤ ∑ k ∈ S, w k * (1/2) := sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hhalf k) (hw k hk)
      _ = (∑ k ∈ S, w k) * (1/2) := (sum_mul ..).symm
      _ ≤ A*(2*r) * (1/2) := by linarith only [htotal]
      _ = _ := by push_cast; ring
  | succ j ih =>
    let s := (2:ℝ)^j * r
    have hrs : r ≤ s := by
      simpa [s] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)) hr.le
    have hs := hr.trans_le hrs
    let inner := S.filter (fun k : ℕ => |a-(k:ℝ)| ≤ s)
    let outer := S.filter (fun k : ℕ => ¬ |a-(k:ℝ)| ≤ s)
    have hinner : inner ⊆ S := filter_subset ..
    have houter : outer ⊆ S := filter_subset ..
    have hcore := ih inner (fun k hk => hS k (hinner hk)) (fun k hk => hw k (hinner hk))
      (fun U hU => hmass U (hU.trans hinner)) (fun _ hk => (mem_filter.mp hk).2)
    have flank (U : Finset ℕ) (hU : U ⊆ outer) (y : ℝ)
        (hpos : ∀ k ∈ U, y ≤ (k:ℝ) ∧ (k:ℝ) ≤ y+s) :
        ∑ k ∈ U, w k * c k ≤ A*(M*η/Real.pi) := by
      have htotal := hmass U (hU.trans houter) y s hrs hpos
      have hb : 0 ≤ M*η/(Real.pi*s) := by
        have := ha.trans_le haM
        positivity
      calc
        _ ≤ ∑ k ∈ U, w k * (M*η/(Real.pi*s)) := by
          apply sum_le_sum
          intro k hk
          have hkS := houter (hU hk)
          have hfar := lt_of_not_ge (mem_filter.mp (hU hk)).2
          exact mul_le_mul_of_nonneg_left
            (shell_charge_le ha (by exact_mod_cast (hS k hkS).1) haM (hS k hkS).2 hη hs hfar.le)
            (hw k hkS)
        _ = (∑ k ∈ U, w k) * (M*η/(Real.pi*s)) := (sum_mul ..).symm
        _ ≤ A*s * (M*η/(Real.pi*s)) := mul_le_mul_of_nonneg_right htotal hb
        _ = A*(M*η/Real.pi) := by field_simp
    have hwide (k : ℕ) (hk : k ∈ outer) : |a-(k:ℝ)| ≤ 2*s := by
      simpa [s, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hcover k (houter hk)
    have hleft := flank (outer.filter (fun k : ℕ => (k:ℝ) ≤ a)) (filter_subset ..) (a-2*s) (by
      intro k hk
      have ⟨ho, hside⟩ := mem_filter.mp hk
      have hfar := lt_of_not_ge (mem_filter.mp ho).2
      have hnear := hwide k ho
      rw [abs_of_nonneg (sub_nonneg.mpr hside)] at hfar hnear
      constructor <;> linarith)
    have hright := flank (outer.filter (fun k : ℕ => ¬ (k:ℝ) ≤ a)) (filter_subset ..) (a+s) (by
      intro k hk
      have ⟨ho, hside⟩ := mem_filter.mp hk
      have hfar := lt_of_not_ge (mem_filter.mp ho).2
      have hnear := hwide k ho
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hside))] at hfar hnear
      constructor <;> linarith)
    have hout : ∑ k ∈ outer, w k * c k ≤ A*(M*η/Real.pi) + A*(M*η/Real.pi) := by
      rw [← sum_filter_add_sum_filter_not outer (fun k : ℕ => (k:ℝ) ≤ a)]
      exact add_le_add hleft hright
    calc
      _ = (∑ k ∈ inner, w k * c k) + ∑ k ∈ outer, w k * c k :=
        (sum_filter_add_sum_filter_not S _ _).symm
      _ ≤ _ := add_le_add hcore hout
      _ = _ := by push_cast; ring

#print axioms perronEndpointCharge_sum_le

end Andrica.Tasks.A1_08e
