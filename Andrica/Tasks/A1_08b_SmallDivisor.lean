import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Andrica.Tasks.A1_08b

private theorem tau_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let pairs := a.divisors ×ˢ b.divisors
  have h : (a*b).divisors ⊆ pairs.image (fun z : ℕ × ℕ => z.1 * z.2) := by
    intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx,ha⟩, Nat.mem_divisors.mpr ⟨hy,hb⟩⟩, rfl⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp [pairs]))

/-- A least divisor above D is prime or is a product of two smaller divisors. -/
private theorem small_block (D T n : ℕ) (hD : 2 ≤ D) (hT : 1 ≤ T) (hn : D < n)
    (hsmall : ∀ x : ℕ, x ∣ n → x ≤ D → x.divisors.card ≤ T) :
    ∃ e : ℕ, e ∣ n ∧ D < e ∧ e.divisors.card ≤ 2*T^2 := by
  classical
  have hex : ∃ e : ℕ, e ∣ n ∧ D < e := ⟨n,dvd_refl n,hn⟩
  let e := Nat.find hex
  have he : e ∣ n ∧ D < e := Nat.find_spec hex
  refine ⟨e,he.1,he.2,?_⟩
  have hmin (x : ℕ) (hxe : x ∣ e) (hx : x < e) : x ≤ D := by
    by_contra! h
    exact (Nat.not_le_of_lt hx) (Nat.find_min' hex ⟨hxe.trans he.1,h⟩)
  by_cases hp : e.Prime
  · rw [hp.divisors, Finset.card_pair (Ne.symm hp.ne_one)]
    have : 1 ≤ T^2 := Nat.one_le_pow _ _ hT
    omega
  · obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ e by omega)).mp hp
    have hane : a ≠ 0 := by rintro rfl; simp at hab; omega
    have hbne : b ≠ 0 := by rintro rfl; simp at hab; omega
    have hae : a ∣ e := ⟨b,hab.symm⟩
    have hbe : b ∣ e := ⟨a,by rw [Nat.mul_comm b a, hab]⟩
    calc
      e.divisors.card ≤ a.divisors.card * b.divisors.card := hab ▸ tau_mul_le hane hbne
      _ ≤ T*T := Nat.mul_le_mul (hsmall a (hae.trans he.1) (hmin a hae ha))
        (hsmall b (hbe.trans he.1) (hmin b hbe hb))
      _ ≤ 2*T^2 := by rw [pow_two]; omega

private theorem power_bound (D T k : ℕ) (hD : 2 ≤ D) (hT : 1 ≤ T) (n : ℕ)
    (hn : 0 < n) (hbound : n ≤ D^(k+1))
    (hsmall : ∀ x : ℕ, x ∣ n → x ≤ D → x.divisors.card ≤ T) :
    n.divisors.card ≤ (2*T^2)^k*T := by
  induction k generalizing n with
  | zero => simpa using hsmall n (dvd_refl n) (by simpa using hbound)
  | succ k ih =>
    by_cases hs : n ≤ D
    · have hpos : 0 < (2*T^2)^(k+1) := by positivity
      exact (hsmall n (dvd_refl n) hs).trans (Nat.le_mul_of_pos_left T hpos)
    · obtain ⟨e,hed,he,het⟩ := small_block D T n hD hT (by omega) hsmall
      obtain ⟨r, rfl⟩ := hed
      have hr : r ≠ 0 := by rintro rfl; simp at hn
      have hrbound : r ≤ D^(k+1) := by
        have hmul : D*r ≤ D*D^(k+1) := by
          calc
            D*r ≤ e*r := Nat.mul_le_mul_right _ (Nat.le_of_lt he)
            _ ≤ D*D^(k+1) := by simpa only [pow_succ D (k+1), Nat.mul_comm D (D^(k+1))] using hbound
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      have hrτ := ih r (Nat.pos_of_ne_zero hr) hrbound
        (fun x hx hle => hsmall x (hx.trans (dvd_mul_left r e)) hle)
      calc
        (e*r).divisors.card ≤ e.divisors.card * r.divisors.card := tau_mul_le (by omega) hr
        _ ≤ (2*T^2)*((2*T^2)^k*T) := Nat.mul_le_mul het hrτ
        _ = (2*T^2)^(k+1)*T := by rw [pow_succ]; ring

/-- Every integer up to D^B has a divisor up to D witnessing the indicated divisor-count bound. -/
theorem exists_small_divisor_card_bound (D B n : ℕ) (hD : 2 ≤ D) (hB : 1 ≤ B)
    (hn : 1 ≤ n) (hN : n ≤ D^B) :
    ∃ d : ℕ, d ∣ n ∧ d ≤ D ∧ n.divisors.card ≤ 2^(B-1)*d.divisors.card^(2*B-1) := by
  classical
  let ds := n.divisors.filter (· ≤ D)
  have hmem : 1 ∈ ds := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩, by omega⟩
  obtain ⟨d,hd,hm⟩ := ds.exists_max_image (fun x => x.divisors.card) ⟨1,hmem⟩
  obtain ⟨hdn,hdD⟩ := Finset.mem_filter.mp hd
  have hdpos : 1 ≤ d.divisors.card := by simpa using hm 1 hmem
  refine ⟨d,Nat.dvd_of_mem_divisors hdn,hdD,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show B ≠ 0 by omega)
  have h := power_bound D d.divisors.card k hD hdpos n hn hN
    (fun x hx hxD => hm x (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hx, by omega⟩,hxD⟩))
  simpa only [Nat.succ_sub_one, mul_pow, ← pow_mul,
    show 2*(k+1)-1=2*k+1 by omega, pow_succ d.divisors.card (2*k), Nat.mul_assoc] using h

#print axioms exists_small_divisor_card_bound

end Andrica.Tasks.A1_08b
