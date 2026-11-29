import Andrica.UnconditionalP2AndricaWindow
import Mathlib.Algebra.Order.Chebyshev

namespace Andrica

open Finset Filter

/-- Ordered distinct witnesses in the same residue class occupy the off-diagonal part
of the collision count. The modulus may vary with the window. -/
theorem richertP2Support_residue_pair_bound (X : ℕ) (A : Finset ℕ) (q : ℕ)
    (hq : 0 < q)
    (hsmooth : ∀ r : ℕ, Nat.Prime r → r ∣ q → r < ⌊(X : ℝ) ^ (117 / 800 : ℝ)⌋₊) :
    let S := richertP2WindowSupport X A
    S.card ^ 2 ≤ q.totient * (S.card +
      ((S ×ˢ S).filter (fun ab ↦ ab.1 ≠ ab.2 ∧ ab.1 % q = ab.2 % q)).card) := by
  classical
  let S := richertP2WindowSupport X A
  let T := (range q).filter (Nat.Coprime q)
  let f := fun m : ℕ ↦ m % q
  let B := fun r : ℕ ↦ S.filter (fun m ↦ f m = r)
  let C := (S ×ˢ S).filter (fun ab ↦ f ab.1 = f ab.2)
  have hmap : (S : Set ℕ).MapsTo f T := by
    intro m hm
    have hrough := (mem_richertP2WindowSupport_iff.mp hm).2.1
    have hcop : q.Coprime m := by
      by_contra hn
      obtain ⟨r, hr, hrq, hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact hrough r (Nat.mem_primesBelow.mpr ⟨hsmooth r hr hrq, hr⟩) hrm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m hq), ?_⟩
    change q.Coprime (m % q)
    exact ((ZMod.coprime_mod_iff_coprime m q).mpr hcop.symm).symm
  have hcount : S.card = ∑ r ∈ T, (B r).card :=
    card_eq_sum_card_fiberwise hmap
  have hpairmap : (C : Set (ℕ × ℕ)).MapsTo (fun ab ↦ f ab.1) T := by
    intro ab hab
    exact hmap (mem_product.mp (mem_filter.mp hab).1).1
  have hfiber (r : ℕ) :
      C.filter (fun ab ↦ f ab.1 = r) = B r ×ˢ B r := by
    ext ab
    simp only [C, B, mem_product, mem_filter]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, he⟩, hr⟩
      exact ⟨⟨h₁, hr⟩, ⟨h₂, he.symm.trans hr⟩⟩
    · rintro ⟨⟨h₁, hr⟩, ⟨h₂, hs⟩⟩
      exact ⟨⟨⟨h₁, h₂⟩, hr.trans hs.symm⟩, hr⟩
  have hpair : C.card = ∑ r ∈ T, (B r).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hpairmap]
    apply sum_congr rfl
    intro r _
    rw [hfiber, card_product, sq]
  have hdiag : C.filter (fun ab ↦ ab.1 = ab.2) = S.diag := by
    ext ⟨m, n⟩
    simp only [C, mem_filter, mem_product, mem_diag]
    constructor
    · rintro ⟨⟨⟨hm, _⟩, _⟩, he⟩
      exact ⟨hm, he⟩
    · rintro ⟨hm, rfl⟩
      exact ⟨⟨⟨hm, hm⟩, rfl⟩, rfl⟩
  have hoff : C.filter (fun ab ↦ ab.1 ≠ ab.2) =
      (S ×ˢ S).filter (fun ab ↦ ab.1 ≠ ab.2 ∧ f ab.1 = f ab.2) := by
    ext ab
    simp only [C, mem_filter]
    tauto
  have hsplit := card_filter_add_card_filter_not (s := C) (fun ab ↦ ab.1 = ab.2)
  rw [hdiag, hoff] at hsplit
  simp only [Finset.diag, Finset.card_map] at hsplit
  change S.card ^ 2 ≤ T.card * _
  calc
    S.card ^ 2 = (∑ r ∈ T, (B r).card) ^ 2 := congrArg (· ^ 2) hcount
    _ ≤ T.card * (∑ r ∈ T, (B r).card ^ 2) := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [← hpair, ← hsplit]

/-- Every sufficiently large Andrica window satisfies the quantitative collision
bound simultaneously for every modulus supported below its roughness cutoff. -/
theorem eventually_richertP2_residue_pair_bound {c : ℝ} (hc₀ : 0 < c)
    (hc : c < Real.exp (-Real.eulerMascheroniConstant) / 4000) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (∀ r : ℕ, Nat.Prime r → r ∣ q → r < ⌊(nthPrime n : ℝ) ^ (117 / 800 : ℝ)⌋₊) →
      let A := counterexampleInterval n
      let S := richertP2WindowSupport (nthPrime n) A
      (c * ((A.card : ℝ) / Real.log (nthPrime n : ℝ))) ^ 2 <
        (q.totient : ℝ) * ((S.card : ℝ) +
          (((S ×ˢ S).filter (fun ab ↦ ab.1 ≠ ab.2 ∧ ab.1 % q = ab.2 % q)).card : ℝ)) := by
  filter_upwards [eventually_lt_card_richertP2Support_in_counterexampleInterval hc] with n hn
  intro q hq hsmooth
  dsimp only
  have hlog : 0 ≤ Real.log (nthPrime n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ nthPrime n from by
      have := two_le_nthPrime n
      omega))
  have hnonneg : 0 ≤ c * ((counterexampleInterval n).card / Real.log (nthPrime n : ℝ)) :=
    mul_nonneg hc₀.le (div_nonneg (by positivity) hlog)
  have hsquare := pow_lt_pow_left₀ hn hnonneg (by decide : (2 : ℕ) ≠ 0)
  apply hsquare.trans_le
  exact_mod_cast richertP2Support_residue_pair_bound (nthPrime n) (counterexampleInterval n)
    q hq hsmooth

end Andrica
