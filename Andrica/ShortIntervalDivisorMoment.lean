import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Divisor moments in short real intervals
-/

namespace Andrica

open Finset

private theorem card_divisors_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let pairs := a.divisors ×ˢ b.divisors
  have cover : (a * b).divisors ⊆ pairs.image (fun z : ℕ × ℕ => z.1 * z.2) := by
    intro d hd
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx, ha⟩, Nat.mem_divisors.mpr ⟨hy, hb⟩⟩, rfl⟩
  exact (Finset.card_le_card cover).trans
    (Finset.card_image_le.trans (by simp [pairs]))

/-- The k-th power of the divisor count is bounded by the number of ordered
factorizations into 2^k positive factors. -/
theorem divisor_moment_le_convolution_pow (k n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ k ≤ (ArithmeticFunction.zeta ^ (2 ^ k)) n := by
  induction k generalizing n with
  | zero => simp [ArithmeticFunction.zeta_apply_ne hn]
  | succ k ih =>
    let Z := ArithmeticFunction.zeta ^ (2 ^ k)
    have hpower : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    rw [hpower, pow_add ArithmeticFunction.zeta, ArithmeticFunction.mul_apply]
    calc
      n.divisors.card ^ (k + 1) =
          ∑ _z ∈ n.divisorsAntidiagonal, n.divisors.card ^ k := by
            rw [Nat.sum_divisorsAntidiagonal (fun _ _ => n.divisors.card ^ k)]
            simp [pow_succ, Nat.mul_comm]
      _ ≤ ∑ z ∈ n.divisorsAntidiagonal, Z z.1 * Z z.2 := by
          apply Finset.sum_le_sum
          intro z hz
          obtain ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
          have hprod := (Nat.mem_divisorsAntidiagonal.mp hz).1
          calc
            n.divisors.card ^ k ≤ (z.1.divisors.card * z.2.divisors.card) ^ k := by
              rw [← hprod]
              exact Nat.pow_le_pow_left (card_divisors_mul_le ha hb) k
            _ = z.1.divisors.card ^ k * z.2.divisors.card ^ k := by rw [mul_pow]
            _ ≤ Z z.1 * Z z.2 := Nat.mul_le_mul (ih _ ha) (ih _ hb)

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
      e.divisors.card ≤ a.divisors.card * b.divisors.card := hab ▸ card_divisors_mul_le hane hbne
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
        (e*r).divisors.card ≤ e.divisors.card * r.divisors.card := card_divisors_mul_le (by omega) hr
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

/-- The hyperbola of positive factor pairs with product at most D lies in
the square of side D, and its product fibers are disjoint. -/
private theorem sum_factor_pairs_le_rectangle (D : ℕ) (w : ℕ × ℕ → ℝ)
    (hw : ∀ z, 0 ≤ w z) :
    ∑ n ∈ Icc 1 D, ∑ z ∈ n.divisorsAntidiagonal, w z ≤
      ∑ z ∈ (Icc 1 D) ×ˢ (Icc 1 D), w z := by
  classical
  rw [← sum_biUnion]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨n, hn, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hz
      obtain ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
      have h₁ : z.1 ∣ n := ⟨z.2, hprod.symm⟩
      have h₂ : z.2 ∣ n := ⟨z.1, by simpa [Nat.mul_comm] using hprod.symm⟩
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h₁).trans (mem_Icc.mp hn).2⟩,
        mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hb,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h₂).trans (mem_Icc.mp hn).2⟩⟩
    · exact fun z _ _ => hw z
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact hij ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hj).1)

/-- The reciprocal sum of the m-fold divisor function is bounded by the
m-th power of the harmonic sum over the same positive integers. -/
theorem zeta_pow_reciprocal_sum_le (m D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.zeta ^ m) d : ℕ) : ℝ) / d ≤
      (∑ j ∈ Finset.Icc 1 D, (j : ℝ)⁻¹) ^ m := by
  classical
  induction m with
  | zero =>
    simp only [pow_zero, ArithmeticFunction.one_apply]
    by_cases h : 1 ≤ D <;> simp [ite_div, apply_ite, h]
  | succ m ih =>
    let Z := ArithmeticFunction.zeta ^ m
    let w := fun z : ℕ × ℕ => ((Z z.1 : ℝ) / z.1) * (z.2 : ℝ)⁻¹
    have expand (n : ℕ) :
        (((ArithmeticFunction.zeta ^ (m + 1)) n : ℕ) : ℝ) / n =
          ∑ z ∈ n.divisorsAntidiagonal, w z := by
      rw [pow_succ, ArithmeticFunction.mul_apply, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      have hp := (Nat.mem_divisorsAntidiagonal.mp hz).1
      obtain ⟨_, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
      rw [ArithmeticFunction.zeta_apply_ne hb, mul_one, ← hp, Nat.cast_mul]
      simp [w, Z, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    calc
      _ = ∑ n ∈ Icc 1 D, ∑ z ∈ n.divisorsAntidiagonal, w z :=
        sum_congr rfl fun n _ => expand n
      _ ≤ ∑ z ∈ (Icc 1 D) ×ˢ (Icc 1 D), w z :=
        sum_factor_pairs_le_rectangle D w (fun z => by dsimp [w]; positivity)
      _ = (∑ a ∈ Icc 1 D, (Z a : ℝ) / a) * ∑ b ∈ Icc 1 D, (b : ℝ)⁻¹ := by
        rw [sum_product, Finset.sum_mul]
        simp [w, Finset.mul_sum]
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => by positivity)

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

/-- A divisor moment in a closed real interval, truncated at N and D^B. -/
theorem short_interval_divisor_moment_le {S : Finset ℕ} {D B C N : ℕ} {a h : ℝ}
    (hD : 2 ≤ D) (hB : 1 ≤ B) (hDh : (D : ℝ) ≤ h)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ a + h)
    (hsize : ∀ n ∈ S, 1 ≤ n ∧ n ≤ D ^ B ∧ n ≤ N) :
    ∑ n ∈ S, (n.divisors.card : ℝ) ^ C ≤
      (2 : ℝ) ^ ((B - 1) * C + 1) * h *
        (∑ j ∈ Icc 1 (min D N), (j : ℝ)⁻¹) ^ (2 ^ ((2 * B - 1) * C)) := by
  let Q := min D N
  let K := (2 * B - 1) * C
  let L := (2 : ℝ) ^ ((B - 1) * C)
  let Z := ArithmeticFunction.zeta ^ (2 ^ K)
  have hwitness (n : ℕ) (hn : n ∈ S) :
      ∃ d ∈ Icc 1 Q, d ∣ n ∧ (n.divisors.card : ℝ) ^ C ≤ L * (Z d : ℝ) := by
    obtain ⟨hnpos, hnd, hnN⟩ := hsize n hn
    obtain ⟨d, hdvd, hdD, hτ⟩ := exists_small_divisor_card_bound D B n hD hB hnpos hnd
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hnpos
    refine ⟨d, mem_Icc.mpr ⟨hdpos, le_min hdD ((Nat.le_of_dvd hnpos hdvd).trans hnN)⟩, hdvd, ?_⟩
    have hp := Nat.pow_le_pow_left hτ C
    rw [mul_pow, ← pow_mul, ← pow_mul] at hp
    have hz := divisor_moment_le_convolution_pow K d hdpos.ne'
    have hnat := hp.trans (Nat.mul_le_mul_left _ hz)
    dsimp only [L, Z]
    exact_mod_cast hnat
  have hQ : (Q : ℝ) ≤ h := (Nat.cast_le.mpr (min_le_left D N)).trans hDh
  have hh : 0 ≤ h := (Nat.cast_nonneg D).trans hDh
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ ≤ 2 * h * ∑ d ∈ Icc 1 Q, (L * (Z d : ℝ)) / d :=
      sum_le_small_divisor_harmonic hQ hS (fun _ _ => by positivity) hwitness
    _ = (2 * h * L) * ∑ d ∈ Icc 1 Q, (Z d : ℝ) / d := by
      simp only [mul_div_assoc, ← Finset.mul_sum, mul_assoc]
    _ ≤ (2 * h * L) * (∑ j ∈ Icc 1 Q, (j : ℝ)⁻¹) ^ (2 ^ K) :=
      mul_le_mul_of_nonneg_left (zeta_pow_reciprocal_sum_le _ _) (by positivity)
    _ = _ := by dsimp only [L, K, Q]; rw [pow_succ (2:ℝ)]; ring

end Andrica
