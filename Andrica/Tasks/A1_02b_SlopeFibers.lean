import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Andrica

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

end Andrica
