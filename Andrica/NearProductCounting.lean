import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Near-equal product counts

For positive integer multipliers, count positive pairs in a square whose products
lie within logarithmic distance `2π/T`. Theorem `nearProductCount_length_reduction`
gives Heath-Brown's length comparison for every `T > 0` and every positive
comparison length. The proof counts primitive slopes and their multiplicities.

Reference: D. R. Heath-Brown, *The differences between consecutive smooth numbers*,
Lemma 6 (https://arxiv.org/abs/1808.02947). The explicit constants here follow
from separation of reduced rational slopes.
-/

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

/-- Positive pairs in the square with a prescribed ratio. -/
noncomputable def slopeFiber (N : ℕ) (x : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun u : ℕ × ℕ ↦ (u.1 : ℝ) / (u.2 : ℝ) = x)

/-- Every populated ray has a primitive representative giving its count at every length. -/
theorem slopeFiber_exists_height {N : ℕ} {x : ℝ} (hx : (slopeFiber N x).Nonempty) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = (a : ℝ) / (b : ℝ) ∧
      ∀ M : ℕ, (slopeFiber M x).card = M / max a b := by
  classical
  obtain ⟨⟨m, n⟩, hmn⟩ := hx
  simp only [slopeFiber, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmn
  obtain ⟨⟨⟨hm, _⟩, ⟨hn, _⟩⟩, hratio⟩ := hmn
  obtain ⟨g, a, b, hg, hab, hm', hn'⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left n hm)
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  have hscale (k : ℕ) (hk : 0 < k) :
      ((a * k : ℕ) : ℝ) / ((b * k : ℕ) : ℝ) = (a : ℝ) / (b : ℝ) := by
    simpa only [Nat.cast_mul] using
      (mul_div_mul_right (a : ℝ) (b : ℝ) (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne'))
  have hx' : x = (a : ℝ) / (b : ℝ) := hratio.symm.trans (by
    rw [hm', hn']
    exact hscale g hg)
  refine ⟨a, b, ha, hb, hx', fun M ↦ ?_⟩
  let f (k : ℕ) := (a * k, b * k)
  have hbounds (k : ℕ) :
      k ≤ M / max a b ↔ a * k ≤ M ∧ b * k ≤ M := by
    rw [Nat.le_div_iff_mul_le (ha.trans_le (le_max_left a b)), Nat.mul_comm k,
      max_mul, max_le_iff]
  have hset : slopeFiber M x = (Finset.Icc 1 (M / max a b)).image f := by
    ext ⟨u, v⟩
    simp only [slopeFiber, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hu, huM⟩, ⟨hv, hvM⟩⟩, huv⟩
      have hcross : u * b = a * v := by
        exact_mod_cast (div_eq_div_iff (show (v : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hv))
          (show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne')).mp (huv.trans hx')
      obtain ⟨k, huk⟩ := hab.dvd_of_dvd_mul_right (hcross ▸ Nat.dvd_mul_right a v)
      have hvk : v = b * k := Nat.mul_left_cancel ha (by
        rw [← hcross, huk]
        ac_rfl)
      subst u
      subst v
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
      exact ⟨k, ⟨hk, (hbounds k).mpr ⟨huM, hvM⟩⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hkM⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨huM, hvM⟩ := (hbounds k).mp hkM
      exact ⟨⟨⟨Nat.mul_pos ha hk, huM⟩, ⟨Nat.mul_pos hb hk, hvM⟩⟩,
        (hscale k hk).trans hx'.symm⟩
  rw [hset, Finset.card_image_of_injective _ (show Function.Injective f from
    fun _ _ h ↦ Nat.mul_left_cancel ha (congrArg Prod.fst h)), Nat.card_Icc]
  exact Nat.add_sub_cancel _ _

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

private noncomputable def slopeIntervalPairs (N : ℕ) (lo hi : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun u : ℕ × ℕ ↦ lo ≤ (u.1 : ℝ) / u.2 ∧ (u.1 : ℝ) / u.2 ≤ hi)

private theorem slopeFiber_spacing {N : ℕ} {x y : ℝ}
    (hx : (slopeFiber N x).Nonempty) (hy : (slopeFiber N y).Nonempty) (hxy : x < y) :
    ((slopeFiber N x).card : ℝ) * (slopeFiber N y).card ≤ (N : ℝ)^2 * (y - x) := by
  obtain ⟨a, b, ha, hb, rfl, hab⟩ := slopeFiber_exists_height hx
  obtain ⟨c, d, hc, hd, rfl, hcd⟩ := slopeFiber_exists_height hy
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcross : a * d < c * b := by
    exact_mod_cast (div_lt_div_iff₀ hb' hd').mp hxy
  have hdet : (a : ℝ)*d + 1 ≤ c*b := by exact_mod_cast Nat.succ_le_of_lt hcross
  have inverse_gap : 1 / ((b : ℝ)*d) ≤ (c : ℝ)/d - (a : ℝ)/b := by
    apply (div_le_iff₀ (mul_pos hb' hd')).2
    field_simp
    linarith
  have denom_bound (a b : ℕ) : (N / max a b) * b ≤ N :=
    (Nat.mul_le_mul_left _ (le_max_right a b)).trans (Nat.div_mul_le_self ..)
  have hprod := Nat.mul_le_mul (denom_bound a b) (denom_bound c d)
  rw [hab N, hcd N]
  calc
    ((N / max a b : ℕ) : ℝ) * (N / max c d : ℕ) ≤ (N : ℝ)^2 / (b*d) := by
      apply (le_div_iff₀ (mul_pos hb' hd')).2
      exact_mod_cast (by simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hprod :
        (N / max a b) * (N / max c d) * (b*d) ≤ N^2)
    _ = (N : ℝ)^2 * (1 / (b*d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left inverse_gap (sq_nonneg _)

private theorem slopeFiber_rescale {N N₀ : ℕ} (hN₀ : 0 < N₀) {x : ℝ}
    (hx : (slopeFiber N x).Nonempty) :
    ((slopeFiber N x).card : ℝ) ≤ (N : ℝ)/N₀ * (1 + (slopeFiber N₀ x).card) := by
  obtain ⟨a, b, ha, _, _, hcard⟩ := slopeFiber_exists_height hx
  rw [hcard, hcard]
  let U := max a b
  have hU : 0 < U := lt_of_lt_of_le ha (le_max_left ..)
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have h₀ : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have hceil : (N₀ : ℝ) ≤ U * (1 + ((N₀ / U : ℕ) : ℝ)) := by
    exact_mod_cast (by simpa only [add_comm 1] using (Nat.lt_mul_div_succ N₀ hU).le :
      N₀ ≤ U * (1 + N₀ / U))
  calc
    ((N / U : ℕ) : ℝ) ≤ (N : ℝ) / U := Nat.cast_div_le
    _ = (N : ℝ)/N₀ * ((N₀ : ℝ)/U) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hU').2 (by linarith)) (by positivity)

private theorem slopeIntervalPairs_card_le (N N₀ : ℕ) (hN₀ : 0 < N₀)
    (lo hi : ℝ) (hlh : lo ≤ hi) :
    ((slopeIntervalPairs N lo hi).card : ℝ) ≤
      2 * (N : ℝ)^2 * (hi - lo) +
      (N : ℝ)/N₀ * (1 + (slopeIntervalPairs N₀ lo hi).card) := by
  classical
  let S := slopeIntervalPairs N lo hi
  let f := fun u : ℕ × ℕ ↦ (u.1 : ℝ)/u.2
  let s := S.image f
  have bounds : ∀ x ∈ s, lo ≤ x ∧ x ≤ hi := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hu).2
  have fiber_subset (x : ℝ) (hx : x ∈ s) (M : ℕ) :
      slopeFiber M x ⊆ slopeIntervalPairs M lo hi := by
    intro u hu
    obtain ⟨hu, he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu, he ▸ bounds x hx⟩
  have populated (x : ℝ) (hx : x ∈ s) : (slopeFiber N x).Nonempty := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩⟩
  have card : (S.card : ℝ) = ∑ x ∈ s, ((slopeFiber N x).card : ℝ) := by
    have h := Finset.card_eq_sum_card_image f S
    have hf (x : ℝ) (hx : x ∈ s) : S.filter (fun u ↦ f u = x) = slopeFiber N x := by
      ext u
      constructor
      · intro hu
        obtain ⟨hS, he⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, he⟩
      · intro hu
        exact Finset.mem_filter.mpr ⟨fiber_subset x hx N hu, (Finset.mem_filter.mp hu).2⟩
    exact_mod_cast h.trans (Finset.sum_congr rfl fun x hx ↦ congrArg Finset.card (hf x hx))
  change (S.card : ℝ) ≤ _
  rw [card]
  by_cases htwo : 2 ≤ s.card
  · have bound := slope_weight_sum_le (w := fun x ↦ (slopeFiber N x).card)
        htwo (sq_nonneg (N : ℝ)) bounds
        (fun x hx ↦ Finset.card_pos.mpr (populated x hx))
        (fun x hx y hy h ↦ slopeFiber_spacing (populated x hx) (populated y hy) h)
    exact bound.trans (le_add_of_nonneg_right (by positivity))
  · have area : 0 ≤ 2 * (N : ℝ)^2 * (hi - lo) := by positivity
    by_cases hpos : s.Nonempty
    · obtain ⟨x, he⟩ := Finset.card_eq_one.mp (show s.card = 1 by
          have := Finset.card_pos.mpr hpos
          omega)
      have hx : x ∈ s := he ▸ Finset.mem_singleton_self _
      have hr := slopeFiber_rescale hN₀ (populated x hx)
      have hc := Finset.card_le_card (fiber_subset x hx N₀)
      rw [he, Finset.sum_singleton]
      apply le_add_of_nonneg_left area |>.trans' ?_
      exact hr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_left hc 1)
        (by positivity))
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hpos, Finset.sum_empty]
      positivity

private theorem nearProductPairs_to_slopes {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (N : ℕ) (T : ℝ) : nearProductPairs m₁ m₂ N T =
      slopeIntervalPairs N ((m₂ : ℝ)/m₁ * Real.exp (-(2*Real.pi/T)))
        ((m₂ : ℝ)/m₁ * Real.exp (2*Real.pi/T)) := by
  classical
  ext u
  simp only [nearProductPairs, slopeIntervalPairs, Finset.mem_filter]
  apply and_congr_right
  intro hu
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hu
  exact nearProduct_log_iff_slope h₁ h₂ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 T

private theorem nearProductPairs_ordered_le {m₁ m₂ : ℕ} (h₂ : 0 < m₂) (hm : m₂ ≤ m₁)
    (N N₀ : ℕ) (hN₀ : 0 < N₀) {T : ℝ} (hT : 0 < T) :
    ((nearProductPairs m₁ m₂ N T).card : ℝ) ≤
      32 * (N : ℝ)^2/T + (N : ℝ)/N₀ * (1 + (nearProductPairs m₁ m₂ N₀ T).card) := by
  classical
  by_cases ht : 20 ≤ T
  · have h₁ := lt_of_lt_of_le h₂ hm
    rw [nearProductPairs_to_slopes h₁ h₂, nearProductPairs_to_slopes h₁ h₂]
    have hδ : 0 ≤ 2 * Real.pi / T := by positivity
    have hlh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_self hδ))
      (show 0 ≤ (m₂ : ℝ)/m₁ by positivity)
    apply (slopeIntervalPairs_card_le N N₀ hN₀ _ _ hlh).trans
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ 2 * (N : ℝ)^2 * (16 / T) := mul_le_mul_of_nonneg_left
        (nearProduct_slope_width h₂ hm ht) (by positivity)
      _ = _ := by ring
  · have hc := Finset.card_le_card (Finset.filter_subset
        (fun u : ℕ × ℕ ↦ |Real.log (((m₁ : ℝ)*u.1)/((m₂ : ℝ)*u.2))| ≤ 2*Real.pi/T)
        ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)))
    have hcard : (nearProductPairs m₁ m₂ N T).card ≤ N^2 := by
      simpa [nearProductPairs, Finset.card_product, Nat.card_Icc, pow_two] using hc
    have ht' : (N : ℝ)^2 ≤ 32 * (N : ℝ)^2/T := by
      apply (le_div_iff₀ hT).2
      nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) (show 0 ≤ 32-T by linarith)]
    exact (show ((nearProductPairs m₁ m₂ N T).card : ℝ) ≤ (N : ℝ)^2 by
      exact_mod_cast hcard).trans (ht'.trans (le_add_of_nonneg_right (by positivity)))

/-- Length reduction for a single pair of positive multipliers in the logarithmic strip. -/
theorem nearProductPairs_card_le {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (N N₀ : ℕ) (hN₀ : 0 < N₀) {T : ℝ} (hT : 0 < T) :
    ((nearProductPairs m₁ m₂ N T).card : ℝ) ≤
      32 * (N : ℝ)^2/T + (N : ℝ)/N₀ * (1 + (nearProductPairs m₁ m₂ N₀ T).card) := by
  rcases le_total m₂ m₁ with h|h
  · exact nearProductPairs_ordered_le h₂ h N N₀ hN₀ hT
  · rw [nearProductPairs_swap_card m₁ m₂ N, nearProductPairs_swap_card m₁ m₂ N₀]
    exact nearProductPairs_ordered_le h₁ h N N₀ hN₀ hT

/-- Number of ordered positive near-equal product pairs after summing over the multipliers. -/
noncomputable def nearProductCount (M : Finset ℕ) (N : ℕ) (T : ℝ) : ℕ :=
  ∑ m₁ ∈ M, ∑ m₂ ∈ M, (nearProductPairs m₁ m₂ N T).card

/-- Heath-Brown's length reduction with explicit constants, for every positive time and
every finite set of positive multipliers. -/
theorem nearProductCount_length_reduction (M : Finset ℕ) (hM : ∀ m ∈ M, 0 < m)
    (N N₀ : ℕ) (hN₀ : 0 < N₀) {T : ℝ} (hT : 0 < T) :
    (nearProductCount M N T : ℝ) ≤ 32 * (N : ℝ)^2 * (M.card : ℝ)^2/T +
      (N : ℝ)/N₀ * ((M.card : ℝ)^2 + nearProductCount M N₀ T) := by
  classical
  simp only [nearProductCount, Nat.cast_sum]
  calc
    _ ≤ ∑ m₁ ∈ M, ∑ m₂ ∈ M, (32 * (N : ℝ)^2/T +
          (N : ℝ)/N₀ * (1 + (nearProductPairs m₁ m₂ N₀ T).card)) :=
      Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun m₂ hm₂ ↦
        nearProductPairs_card_le (hM _ hm₁) (hM _ hm₂) N N₀ hN₀ hT
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
      ring

end Andrica
