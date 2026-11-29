import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

namespace Andrica

/-- The positive pairs with near-equal products for the given multipliers. -/
noncomputable def nearProductPairs (m₁ m₂ N : ℕ) (T : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun u : ℕ × ℕ ↦
    |Real.log (((m₁ : ℝ) * u.1) / ((m₂ : ℝ) * u.2))| ≤ 2 * Real.pi / T)

theorem nearProductPairs_swap_card (m₁ m₂ N : ℕ) (T : ℝ) :
    (nearProductPairs m₁ m₂ N T).card = (nearProductPairs m₂ m₁ N T).card := by
  apply Finset.card_bijective Prod.swap (Equiv.prodComm ℕ ℕ).bijective
  rintro ⟨a, b⟩
  have hlog : |Real.log (((m₂ : ℝ) * b) / ((m₁ : ℝ) * a))| =
      |Real.log (((m₁ : ℝ) * a) / ((m₂ : ℝ) * b))| := by
    rw [← inv_div, Real.log_inv, abs_neg]
  simp only [nearProductPairs, Finset.mem_filter, Finset.mem_product, Prod.swap, hlog]
  tauto

theorem nearProduct_log_iff_slope {m₁ m₂ a b : ℕ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ha : 0 < a) (hb : 0 < b) (T : ℝ) :
    |Real.log (((m₁ : ℝ) * a) / ((m₂ : ℝ) * b))| ≤ 2 * Real.pi / T ↔
      (m₂ : ℝ) / m₁ * Real.exp (-(2 * Real.pi / T)) ≤ (a : ℝ) / b ∧
      (a : ℝ) / b ≤ (m₂ : ℝ) / m₁ * Real.exp (2 * Real.pi / T) := by
  have hm₁ : 0 < (m₁ : ℝ) := by exact_mod_cast h₁
  have hm₂ : 0 < (m₂ : ℝ) := by exact_mod_cast h₂
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hpos : 0 < ((m₁ : ℝ) * a) / ((m₂ : ℝ) * b) := by positivity
  have hscale : (a : ℝ) / b =
      ((m₂ : ℝ) / m₁) * (((m₁ : ℝ) * a) / ((m₂ : ℝ) * b)) := by
    field_simp
  have hratio : 0 < (m₂ : ℝ) / m₁ := div_pos hm₂ hm₁
  rw [abs_le, ← Real.exp_le_exp (x := -(2 * Real.pi / T)),
    ← Real.exp_le_exp (y := 2 * Real.pi / T), Real.exp_log hpos, hscale]
  simp only [mul_le_mul_iff_right₀ hratio]

theorem nearProduct_slope_width {m₁ m₂ : ℕ} (h₂ : 0 < m₂) (hm : m₂ ≤ m₁)
    {T : ℝ} (hT : 20 ≤ T) :
    (m₂ : ℝ) / m₁ * Real.exp (2 * Real.pi / T) -
      (m₂ : ℝ) / m₁ * Real.exp (-(2 * Real.pi / T)) ≤ 16 / T := by
  have hT' : 0 < T := by linarith
  have hm₁ : 0 < (m₁ : ℝ) := by exact_mod_cast h₂.trans_le hm
  have hratio : (m₂ : ℝ) / m₁ ≤ 1 := (div_le_one hm₁).2 (by exact_mod_cast hm)
  let x := 2 * Real.pi / T
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 / 3 := by
    apply (div_le_iff₀ hT').2
    linarith [Real.pi_lt_d4]
  have hupper := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    ((abs_of_nonneg hx).trans_le (hx'.trans (by norm_num : (1 : ℝ) / 3 ≤ 1))))).2
  have hwidth : Real.exp x - Real.exp (-x) ≤ (2 + 1 / 3) * x := by
    nlinarith [Real.one_sub_le_exp_neg x, mul_le_mul_of_nonneg_right hx' hx]
  rw [← mul_sub]
  calc
    _ ≤ Real.exp x - Real.exp (-x) := mul_le_of_le_one_left
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) hratio
    _ ≤ (2 + 1 / 3) * x := hwidth
    _ ≤ 16 / T := by
      dsimp [x]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d4]) hT'.le

end Andrica
