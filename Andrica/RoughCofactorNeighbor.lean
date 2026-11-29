import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

namespace Andrica

/-- A prime partner of a composite cofactor sifted through the fourth root has
an adjacent even cofactor in the same full square-root window. -/
theorem exists_even_neighbor_of_fourth_root_rough_cofactor
    {p j r : ℕ} (hp : 16 ≤ p) (hj : 1 < j) (hc : ¬j.Prime)
    (hrough : p.sqrt.sqrt < j.minFac) (hr : r.Prime)
    (hstart : p < j * r) (hend : j * r ≤ p + 1 + (4 * p).sqrt) :
    ∃ k : ℕ, Even k ∧ (k + 1 = j ∨ j + 1 = k) ∧
      p < k * r ∧ k * r ≤ p + 1 + (4 * p).sqrt := by
  have hfour : 4 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have htwo : 2 ≤ p.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
  have hjodd : Odd j := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) he.two_dvd
    omega
  have hlarge : p.sqrt < j :=
    (Nat.sqrt_lt'.mp hrough).trans_le (Nat.minFac_sq_le_self (by omega) hc)
  have hpartner : r ≤ p.sqrt := by
    by_contra! hlarge'
    have hrodd := hr.odd_of_ne_two (by omega)
    have hne : j ≠ r := fun h => hc (h ▸ hr)
    have hp_upper := Nat.sqrt_le_add p
    have hwidth : (4 * p).sqrt < 2 * p.sqrt + 2 := Nat.sqrt_lt'.mpr (by nlinarith)
    obtain ⟨a, ha⟩ := hjodd
    obtain ⟨b, hb⟩ := hrodd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : p.sqrt + 3 ≤ r := by omega
      have := Nat.mul_le_mul (show p.sqrt + 1 ≤ j by omega) hsep
      nlinarith
    · have hsep : p.sqrt + 3 ≤ j := by omega
      have := Nat.mul_le_mul hsep (show p.sqrt + 1 ≤ r by omega)
      nlinarith
  have hwidth : 2 * r ≤ (4 * p).sqrt := by
    apply Nat.le_sqrt'.mpr
    have := Nat.mul_self_le_mul_self hpartner
    nlinarith [Nat.sqrt_le p]
  obtain ⟨a, ha⟩ := hjodd
  have hrpos := hr.pos
  by_cases hprev : p < (2 * a) * r
  · refine ⟨2*a, ⟨a, by omega⟩, Or.inl (by omega), hprev, ?_⟩
    exact (Nat.mul_le_mul_right r (by omega : 2*a ≤ j)).trans hend
  · refine ⟨2*(a+1), ⟨a+1, by omega⟩, Or.inr (by omega), ?_, ?_⟩
    · exact hstart.trans (Nat.mul_lt_mul_of_pos_right (by omega) hrpos)
    · nlinarith

end Andrica
