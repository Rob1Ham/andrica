import Andrica.UnconditionalP2AndricaWindow
import Mathlib.Algebra.Order.Chebyshev

namespace Andrica

open Finset Filter

/-- Count equal labels by squaring each fiber size. -/
private lemma square_le_label_collisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (hf : (S : Set α).MapsTo f T) :
    S.card ^ 2 ≤ T.card * ((S ×ˢ S).filter (fun ab ↦ f ab.1 = f ab.2)).card := by
  classical
  let B := fun r : β ↦ S.filter (fun m ↦ f m = r)
  let C := (S ×ˢ S).filter (fun ab ↦ f ab.1 = f ab.2)
  have hcount : S.card = ∑ r ∈ T, (B r).card := card_eq_sum_card_fiberwise hf
  have hpairmap : (C : Set (α × α)).MapsTo (fun ab ↦ f ab.1) T := by
    intro ab hab
    exact hf (mem_product.mp (mem_filter.mp hab).1).1
  have hfiber (r : β) : C.filter (fun ab ↦ f ab.1 = r) = B r ×ˢ B r := by
    ext ab
    simp only [C, B, mem_product, mem_filter]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, he⟩, hr⟩
      exact ⟨⟨ha, hr⟩, ⟨hb, he.symm.trans hr⟩⟩
    · rintro ⟨⟨ha, hr⟩, ⟨hb, hs⟩⟩
      exact ⟨⟨⟨ha, hb⟩, hr.trans hs.symm⟩, hr⟩
  have hpair : C.card = ∑ r ∈ T, (B r).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise hpairmap]
    apply sum_congr rfl
    intro r _
    rw [hfiber, card_product, sq]
  calc
    S.card ^ 2 = (∑ r ∈ T, (B r).card) ^ 2 := congrArg (· ^ 2) hcount
    _ ≤ T.card * (∑ r ∈ T, (B r).card ^ 2) := sq_sum_le_card_mul_sum_sq
    _ = T.card * C.card := by rw [hpair]

private lemma richert_support_unit_residue {X m q : ℕ} {A : Finset ℕ}
    (hq : 0 < q)
    (hsmooth : ∀ r : ℕ, Nat.Prime r → r ∣ q → r < ⌊(X : ℝ) ^ (117 / 800 : ℝ)⌋₊)
    (hm : m ∈ richertP2WindowSupport X A) :
    m % q ∈ (range q).filter (Nat.Coprime q) := by
  have hrough := (mem_richertP2WindowSupport_iff.mp hm).2.1
  have hcop : q.Coprime m := by
    by_contra hn
    obtain ⟨r, hr, hrq, hrm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact hrough r (Nat.mem_primesBelow.mpr ⟨hsmooth r hr hrq, hr⟩) hrm
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m hq),
    ((ZMod.coprime_mod_iff_coprime m q).mpr hcop.symm).symm⟩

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
  let C := (S ×ˢ S).filter (fun ab ↦ f ab.1 = f ab.2)
  have hmap : (S : Set ℕ).MapsTo f T := by
    intro m hm
    exact richert_support_unit_residue hq hsmooth hm
  have hcollision : S.card ^ 2 ≤ T.card * C.card :=
    square_le_label_collisions S T f hmap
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
  rw [hsplit]
  exact hcollision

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

/-- A positive shift `k*q ≤ D` attains the indicated bound on the number of translated
Richert witnesses. The diagonal and physical-block terms allow the bound to be
trivial for a sparse support. -/
theorem exists_richertP2_short_shift (X H D q : ℕ) (hq : 0 < q) (hqD : q ≤ D)
    (hsmooth : ∀ r : ℕ, Nat.Prime r → r ∣ q → r < ⌊(X : ℝ) ^ (117 / 800 : ℝ)⌋₊) :
    let S := richertP2WindowSupport X (Finset.Ioc X (X + H))
    ∃ k ∈ Finset.Icc 1 (D / q),
      S.card ^ 2 ≤ (H / D + 1) * q.totient *
        (S.card + 2 * (D / q) * (S.filter (fun m ↦ m + k * q ∈ S)).card) := by
  classical
  let S := richertP2WindowSupport X (Ioc X (X + H))
  let T := range (H / D + 1) ×ˢ (range q).filter (Nat.Coprime q)
  let f := fun m : ℕ ↦ ((m - X) / D, m % q)
  let C := (S ×ˢ S).filter (fun ab ↦ f ab.1 = f ab.2)
  have hmem {m : ℕ} (hm : m ∈ S) : X < m ∧ m ≤ X + H :=
    mem_Ioc.mp (mem_richertP2WindowSupport_iff.mp hm).1
  have hmap : (S : Set ℕ).MapsTo f T := by
    intro m hm
    have hm' := hmem hm
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (by omega : m - X ≤ H))), ?_⟩
    exact richert_support_unit_residue hq hsmooth hm
  have henergy : S.card ^ 2 ≤ ((H / D + 1) * q.totient) * C.card := by
    simpa only [T, C, card_product, card_range, Nat.totient_eq_card_coprime] using
      square_le_label_collisions S T f hmap
  let K := Icc 1 (D / q)
  let starts := fun k : ℕ ↦ S.filter (fun m ↦ m + k * q ∈ S)
  let edges := fun k : ℕ ↦ (starts k).image (fun m ↦ (m, m + k * q))
  let E := K.biUnion edges
  have hD : 0 < D := hq.trans_le hqD
  have hK : K.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hq).mpr
    (by simpa using hqD)⟩⟩
  obtain ⟨k, hk, hmax⟩ := K.exists_max_image (fun j ↦ (starts j).card) hK
  have hE : E.card ≤ (D / q) * (starts k).card := by
    have h := card_biUnion_le_card_mul K edges (starts k).card
      (fun j hj ↦ card_image_le.trans (hmax j hj))
    simpa [K, E] using h
  have hedge {m n : ℕ} (hm : m ∈ S) (hn : n ∈ S) (hlt : m < n) (hlabel : f m = f n) :
      (m, n) ∈ E := by
    have hblock : (m - X) / D = (n - X) / D := congrArg Prod.fst hlabel
    have hres : m % q = n % q := congrArg Prod.snd hlabel
    have hsmall : n - m ≤ D := by
      have hmX := (hmem hm).1
      have hnX := (hmem hn).1
      have ha := Nat.mod_add_div (m - X) D
      rw [hblock] at ha
      have hb := Nat.mod_add_div (n - X) D
      have hr := Nat.mod_lt (n - X) hD
      omega
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hres
    rw [Nat.mul_comm] at hj
    have hjpos : 0 < j := by
      by_contra h
      have : j = 0 := by omega
      simp [this] at hj
      omega
    have heq : m + j * q = n := by omega
    apply mem_biUnion.mpr
    refine ⟨j, mem_Icc.mpr ⟨hjpos, (Nat.le_div_iff_mul_le hq).mpr (hj ▸ hsmall)⟩, ?_⟩
    exact mem_image.mpr ⟨m, mem_filter.mpr ⟨hm, heq ▸ hn⟩, Prod.ext rfl heq⟩
  have hsub : C ⊆ S.diag ∪ E ∪ E.image Prod.swap := by
    rintro ⟨m, n⟩ hab
    obtain ⟨hmn, hlabel⟩ := mem_filter.mp hab
    obtain ⟨hm, hn⟩ := mem_product.mp hmn
    rcases lt_trichotomy m n with h | h | h
    · exact mem_union_left _ (mem_union_right _ (hedge hm hn h hlabel))
    · exact mem_union_left _ (mem_union_left _ (mem_diag.mpr ⟨hm, h⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(n, m), hedge hn hm h hlabel.symm, rfl⟩)
  have hC : C.card ≤ S.card + 2 * (D / q) * (starts k).card := by
    calc
      C.card ≤ (S.diag ∪ E ∪ E.image Prod.swap).card := card_le_card hsub
      _ ≤ (S.diag ∪ E).card + (E.image Prod.swap).card := card_union_le ..
      _ ≤ (S.diag.card + E.card) + E.card := Nat.add_le_add (card_union_le ..) card_image_le
      _ ≤ S.card + 2 * (D / q) * (starts k).card := by
        simp only [Finset.diag, card_map]
        rw [Nat.mul_assoc]
        omega
  exact ⟨k, hk, henergy.trans (Nat.mul_le_mul_left _ hC)⟩

end Andrica
