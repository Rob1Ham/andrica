import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Task `A2_03a` — Richert Weighted Sieve Combinatorics, `p²`-Divisibility Bound & Exact Integrals

Isolated Neon proof task (`Andrica/Tasks/A2_03a_RichertWeightedSieveIdentity.lean`).
Pure Mathlib foundation shared by both Track A2 `P₃` (`A2_03`) and Track A2 `P₂` (`A2_04`).
Incorporates the Gate 0 off-by-one fix (`p ≤ ⌊y⌋₊`, i.e., `(Nat.floor y + 1).primesBelow`,
never strict `< ⌊y⌋₊`).

Establishes 4 clean, self-contained theorems:
1. `primeFactorsList_length_le_of_richertWeight_pos` (`A2_03a.1`):
   If `m ≥ 1` is `z`-rough (`∀ p ∈ z.primesBelow, ¬ p ∣ m`), squarefree on `[z, ⌊y⌋₊]`
   (`∀ p ∈ (⌊y⌋₊ + 1).primesBelow \ z.primesBelow, ¬ p ^ 2 ∣ m`), satisfies
   `Real.log m < ((r + 1 : ℕ) - Λ) * Real.log y`, and `0 < richertWeight Λ y z m`,
   then `m.primeFactorsList.length ≤ r`.
2. `exists_mem_primeFactorsList_length_le_of_richert_sum` (`A2_03a.2`):
   Identity expanding `∑ m ∈ A_z, richertWeight Λ y z m` as
   `|A_z| - (1 / Λ) ∑_{z ≤ p ≤ ⌊y⌋₊} (1 - log p / log y) * |(A_p)_z|`, together with the
   existence deduction: if `|A_z| - (1 / Λ) ∑ ... > #{m ∈ A | ∃ p ∈ [z, ⌊y⌋₊], p² ∣ m}`
   and every `m ∈ A` satisfies `Real.log m < ((r + 1 : ℕ) - Λ) * Real.log y`,
   then `∃ m ∈ A, m.primeFactorsList.length ≤ r`.
3. `card_Ioc_exists_prime_sq_dvd_le` (`A2_03a.3`):
   For any `X H : ℕ` and `2 ≤ z ≤ y_nat`,
   `(((Finset.Ioc X (X + H)).filter (fun m ↦ ∃ p ∈ (y_nat + 1).primesBelow \ z.primesBelow, p ^ 2 ∣ m)).card : ℝ) ≤ 2 * (H : ℝ) / (z : ℝ) + (y_nat : ℝ)`.
4. `richert_integral_exact_and_brackets` (`A2_03a.4`):
   - Exact closed-form evaluation for `1 < u < v`:
     `∫ t in (1 / v)..(1 / u), ((1 - u * t) / t) * (1 / (1 - t)) = u * Real.log (v / u) - (u - 1) * Real.log ((v - 1) / (u - 1))`.
   - Certified positive Richert brackets with `CHAMP-1B` barrier loss `δ_L / M ≤ 13 / 1000`:
     * `P₃` (`v = 199/50, u = 67/50, Λ = 6523/5000`): bracket `≥ 1 / 2` (exact `≈ 0.5311`).
     * `P₂` Opt A (`v = 4, u = 137/100, Λ = 645/1000`): bracket `≥ 8 / 1000` (exact `≈ 0.01071`).
     * `P₂` Opt B (`v = 4, u = 138/100, Λ = 64/100`): bracket `≥ 15 / 1000` (exact `≈ 0.01818`).

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset

/-- Richert's logarithmic almost-prime weight on `[z, ⌊y⌋₊]` (with `p ≤ ⌊y⌋₊` inclusive fix). -/
noncomputable def richertWeight (Λ y : ℝ) (z : ℕ) (m : ℕ) : ℝ :=
  1 - (1 / Λ) * ∑ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow,
    if p ∣ m then (1 - Real.log (p : ℝ) / Real.log y) else 0

private lemma list_prod_pos {L : List ℕ} (hL : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hL a (by simp)) (ih fun p hp ↦ hL p (by simp [hp]))

private lemma log_prod_eq_sum_map_log (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) :
    Real.log ((L.prod : ℕ) : ℝ) = (List.map (fun (p : ℕ) ↦ Real.log (p : ℝ)) L).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : 0 < a := hL a (by simp)
    have hL' : ∀ p ∈ L, 0 < p := fun p hp ↦ hL p (by simp [hp])
    have hprod_pos : 0 < L.prod := list_prod_pos hL'
    rw [List.prod_cons, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      List.map_cons, List.sum_cons, ih hL']

private lemma list_map_one_sub_log_sum (L : List ℕ) (c : ℝ) :
    (List.map (fun (p : ℕ) ↦ 1 - Real.log (p : ℝ) / c) L).sum =
      (L.length : ℝ) - (List.map (fun (p : ℕ) ↦ Real.log (p : ℝ)) L).sum / c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, ih]
    ring

private lemma list_sum_map_le_filter {L : List ℕ} (P : ℕ → Prop) [DecidablePred P]
    {g : ℕ → ℝ} (hnonpos : ∀ p ∈ L, ¬ P p → g p ≤ 0) :
    (L.map g).sum ≤ ((L.filter (fun p ↦ decide (P p))).map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun p hp hnp ↦ hnonpos p (by simp [hp]) hnp
    by_cases ha : P a
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true ha, ite_true]
      linarith
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false ha, Bool.false_eq_true,
        ite_false]
      have hga : g a ≤ 0 := hnonpos a (by simp) ha
      linarith

private lemma list_nodup_sum_map_eq_sum_toFinset {L : List ℕ} (hnd : L.Nodup) (g : ℕ → ℝ) :
    (L.map g).sum = ∑ p ∈ L.toFinset, g p := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ L.toFinset := by simpa using hnd.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hnd.2]

/-- **A2_03a.1 (Richert Almost-Prime Criterion)**:
A positive `z`-rough integer `m`, squarefree on `[z, ⌊y⌋₊]`, with `log m < (r + 1 - Λ) log y`
and `richertWeight Λ y z m > 0`, satisfies `Ω(m) ≤ r`. -/
theorem primeFactorsList_length_le_of_richertWeight_pos {m r z : ℕ} {Λ y : ℝ}
    (hm : 1 ≤ m) (hz : 2 ≤ z) (hΛ : 0 < Λ) (hy : 1 < y)
    (hrough : ∀ p ∈ z.primesBelow, ¬ p ∣ m)
    (hsqf : ∀ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow, ¬ p ^ 2 ∣ m)
    (hlog : Real.log (m : ℝ) < (((r + 1 : ℕ) : ℝ) - Λ) * Real.log y)
    (hw : 0 < richertWeight Λ y z m) :
    m.primeFactorsList.length ≤ r := by
  have _ := hz
  set L := m.primeFactorsList
  have hm0 : m ≠ 0 := by omega
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hL_pos : ∀ p ∈ L, 0 < p := fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).pos
  have hlog_m : Real.log (m : ℝ) = (List.map (fun (p : ℕ) ↦ Real.log (p : ℝ)) L).sum := by
    conv_lhs => rw [← Nat.prod_primeFactorsList hm0]
    exact log_prod_eq_sum_map_log L hL_pos
  set g : ℕ → ℝ := fun p ↦ 1 - Real.log (p : ℝ) / Real.log y
  have hdiff_eq : (L.length : ℝ) - Real.log (m : ℝ) / Real.log y = (L.map g).sum := by
    rw [hlog_m]
    exact (list_map_one_sub_log_sum L (Real.log y)).symm
  set L_le := L.filter (fun p ↦ decide (p ≤ Nat.floor y))
  have hL_le_bound : (L.map g).sum ≤ (L_le.map g).sum := by
    refine list_sum_map_le_filter (· ≤ Nat.floor y) fun p _ hnp ↦ ?_
    have hfloor_lt : Nat.floor y < p := Nat.lt_of_not_le hnp
    have hy_lt_p : y < (p : ℝ) := Nat.lt_of_floor_lt hfloor_lt
    have hlog_le : Real.log y ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by linarith) hy_lt_p.le
    have hdiv_ge1 : 1 ≤ Real.log (p : ℝ) / Real.log y := (one_le_div hlogy_pos).mpr hlog_le
    dsimp [g]
    linarith
  set S := (Nat.floor y + 1).primesBelow \ z.primesBelow
  have hL_le_mem_S : ∀ p ∈ L_le, p ∈ S ∧ p ∣ m := by
    intro p hp
    have hp_filt := List.mem_filter.mp hp
    have hp_L : p ∈ L := hp_filt.1
    have hp_le_fl : p ≤ Nat.floor y := by simpa using hp_filt.2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_L
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp_L
    have hp_not_z : p ∉ z.primesBelow := fun hmem ↦ hrough p hmem hp_dvd
    have hp_mem_S : p ∈ S := Finset.mem_sdiff.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hp_le_fl, hp_prime⟩, hp_not_z⟩
    exact ⟨hp_mem_S, hp_dvd⟩
  have hL_le_nodup : L_le.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro p
    by_cases hp : p ∈ L_le
    · have hp_S := (hL_le_mem_S p hp).1
      have hnot_sq : ¬ p ^ 2 ∣ m := hsqf p hp_S
      have hcount_le_L : L_le.count p ≤ L.count p :=
        List.Sublist.count_le p List.filter_sublist
      have hcount_L : L.count p = m.factorization p := Nat.primeFactorsList_count_eq
      have hfac_le : m.factorization p ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ m.factorization p := by omega
        have hpow : p ^ 2 ∣ p ^ m.factorization p := pow_dvd_pow p h2
        exact hnot_sq (hpow.trans (Nat.ordProj_dvd m p))
      omega
    · rw [List.count_eq_zero.mpr hp]
      omega
  have hL_le_sum :
      (L_le.map g).sum ≤ ∑ p ∈ S, if p ∣ m then g p else 0 := by
    rw [list_nodup_sum_map_eq_sum_toFinset hL_le_nodup g, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      have hp_L : p ∈ L_le := List.mem_toFinset.mp hp
      exact Finset.mem_filter.mpr (hL_le_mem_S p hp_L)
    · intro p hp _
      have hp_S := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
      have hp_lt : p < Nat.floor y + 1 := Nat.lt_of_mem_primesBelow hp_S.1
      have hp_le_fl : p ≤ Nat.floor y := Nat.lt_succ_iff.mp hp_lt
      have hp_le_y : (p : ℝ) ≤ y :=
        (Nat.cast_le (α := ℝ).mpr hp_le_fl).trans (Nat.floor_le (by linarith))
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp_S.1).pos
      have hlog_le : Real.log (p : ℝ) ≤ Real.log y := Real.log_le_log hp_pos hp_le_y
      have hdiv_le1 : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlog_le
      dsimp [g]
      linarith
  have hw_lt : ∑ p ∈ S, (if p ∣ m then g p else 0) < Λ := by
    rw [richertWeight] at hw
    have h1 : (1 / Λ) * ∑ p ∈ S, (if p ∣ m then g p else 0) < 1 := by linarith
    rw [one_div, inv_mul_eq_div] at h1
    exact (div_lt_one hΛ).mp h1
  have hlog_div : Real.log (m : ℝ) / Real.log y < ((r + 1 : ℕ) : ℝ) - Λ :=
    (div_lt_iff₀ hlogy_pos).mpr hlog
  have hlen_lt : (L.length : ℝ) < ((r + 1 : ℕ) : ℝ) := by
    linarith [hdiff_eq, hL_le_bound, hL_le_sum, hw_lt, hlog_div]
  have hlen_nat : L.length < r + 1 := Nat.cast_lt.mp hlen_lt
  exact Nat.lt_succ_iff.mp hlen_nat

/-- **A2_03a.2 (Richert Weighted Sieve Expansion & Almost-Prime Existence)**:
Expands `∑_{m ∈ A_z} richertWeight Λ y z m` and deduces `∃ m ∈ A, Ω(m) ≤ r` whenever the
expanded Richert sum strictly exceeds the count of `m ∈ A` divisible by `p²` (`z ≤ p ≤ ⌊y⌋₊`). -/
theorem exists_mem_primeFactorsList_length_le_of_richert_sum (A : Finset ℕ) (hA : ∀ m ∈ A, 1 ≤ m)
    {r z : ℕ} {Λ y : ℝ} (hz : 2 ≤ z) (hΛ : 0 < Λ) (hy : 1 < y)
    (hlog : ∀ m ∈ A, Real.log (m : ℝ) < (((r + 1 : ℕ) : ℝ) - Λ) * Real.log y) :
    (∑ m ∈ A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m), richertWeight Λ y z m =
      ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) -
        (1 / Λ) * ∑ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow,
          (1 - Real.log (p : ℝ) / Real.log y) *
            (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ)) ∧
    ((((A.filter (fun m ↦ ∃ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow, p ^ 2 ∣ m)).card : ℝ) <
        ((A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) -
          (1 / Λ) * ∑ p ∈ (Nat.floor y + 1).primesBelow \ z.primesBelow,
            (1 - Real.log (p : ℝ) / Real.log y) *
              (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ)) →
      ∃ m ∈ A, m.primeFactorsList.length ≤ r) := by
  set A_z := A.filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)
  set S := (Nat.floor y + 1).primesBelow \ z.primesBelow
  set g : ℕ → ℝ := fun p ↦ 1 - Real.log (p : ℝ) / Real.log y
  have hid :
      ∑ m ∈ A_z, richertWeight Λ y z m =
        (A_z.card : ℝ) - (1 / Λ) * ∑ p ∈ S, g p *
          (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) := by
    calc
      ∑ m ∈ A_z, richertWeight Λ y z m
        = ∑ m ∈ A_z, ((1 : ℝ) - (1 / Λ) * ∑ p ∈ S, if p ∣ m then g p else 0) := rfl
      _ = ∑ _ ∈ A_z, (1 : ℝ) - ∑ m ∈ A_z, (1 / Λ) * ∑ p ∈ S, if p ∣ m then g p else 0 :=
          Finset.sum_sub_distrib _ _
      _ = (A_z.card : ℝ) - (1 / Λ) * ∑ m ∈ A_z, ∑ p ∈ S, if p ∣ m then g p else 0 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ = (A_z.card : ℝ) - (1 / Λ) * ∑ p ∈ S, ∑ m ∈ A_z, if p ∣ m then g p else 0 := by
          rw [Finset.sum_comm]
      _ = (A_z.card : ℝ) - (1 / Λ) * ∑ p ∈ S,
            g p * (((A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m)).card : ℝ) := by
          congr 2
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hfilt_eq :
              A_z.filter (p ∣ ·) =
                (A.filter (p ∣ ·)).filter (fun m ↦ ∀ q ∈ z.primesBelow, ¬ q ∣ m) := by
            ext m
            simp only [A_z, Finset.mem_filter]
            tauto
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hfilt_eq]
  refine ⟨hid, ?_⟩
  intro hgt
  rw [← hid] at hgt
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  have hg_nonneg : ∀ p ∈ S, 0 ≤ g p := by
    intro p hp
    have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    have hp_le_fl : p ≤ Nat.floor y := Nat.lt_succ_iff.mp hp_mem.1
    have hp_le_y : (p : ℝ) ≤ y :=
      (Nat.cast_le (α := ℝ).mpr hp_le_fl).trans (Nat.floor_le (by linarith))
    have hlog_le : Real.log (p : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast hp_mem.2.pos) hp_le_y
    have hdiv_le1 : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlog_le
    dsimp [g]
    linarith
  have hw_le_one : ∀ m : ℕ, richertWeight Λ y z m ≤ 1 := by
    intro m
    rw [richertWeight]
    have hsum_nonneg : 0 ≤ ∑ p ∈ S, if p ∣ m then g p else 0 :=
      Finset.sum_nonneg fun p hp ↦ by
        by_cases hpm : p ∣ m
        · rw [ite_eq_left hpm]; exact hg_nonneg p hp
        · rw [ite_eq_right hpm]
    have hprod_nonneg : 0 ≤ (1 / Λ) * ∑ p ∈ S, if p ∣ m then g p else 0 :=
      mul_nonneg (one_div_nonneg.mpr hΛ.le) hsum_nonneg
    linarith
  set P_sq := fun m : ℕ ↦ ∃ p ∈ S, p ^ 2 ∣ m
  set B := A_z.filter P_sq
  set G := A_z.filter (fun m ↦ ¬ P_sq m)
  have hsplit :
      ∑ m ∈ A_z, richertWeight Λ y z m =
        ∑ m ∈ B, richertWeight Λ y z m + ∑ m ∈ G, richertWeight Λ y z m :=
    (Finset.sum_filter_add_sum_filter_not A_z P_sq (richertWeight Λ y z)).symm
  have hB_le : ∑ m ∈ B, richertWeight Λ y z m ≤
      ((A.filter (fun m ↦ ∃ p ∈ S, p ^ 2 ∣ m)).card : ℝ) := by
    have hsum_card : ∑ m ∈ B, richertWeight Λ y z m ≤ (B.card : ℝ) := by
      calc
        ∑ m ∈ B, richertWeight Λ y z m ≤ ∑ _ ∈ B, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ hw_le_one m
        _ = (B.card : ℝ) := by simp
    have hB_sub : B ⊆ A.filter (fun m ↦ ∃ p ∈ S, p ^ 2 ∣ m) := by
      intro m hm
      have hm_B := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm_B.1).1, hm_B.2⟩
    exact hsum_card.trans (Nat.cast_le.mpr (Finset.card_le_card hB_sub))
  have hG_pos : 0 < ∑ m ∈ G, richertWeight Λ y z m := by linarith
  have hex_pos : ∃ m ∈ G, 0 < richertWeight Λ y z m := by
    by_contra h
    push Not at h
    have hle : ∑ m ∈ G, richertWeight Λ y z m ≤ 0 := Finset.sum_nonpos h
    linarith
  obtain ⟨m, hm_G, hm_w⟩ := hex_pos
  have hm_G' := Finset.mem_filter.mp hm_G
  have hm_Az := Finset.mem_filter.mp hm_G'.1
  have hm_A : m ∈ A := hm_Az.1
  have hm_rough : ∀ p ∈ z.primesBelow, ¬ p ∣ m := hm_Az.2
  have hm_sqf : ∀ p ∈ S, ¬ p ^ 2 ∣ m := by
    intro p hp hpdvd
    exact hm_G'.2 ⟨p, hp, hpdvd⟩
  exact ⟨m, hm_A, primeFactorsList_length_le_of_richertWeight_pos (hA m hm_A) hz hΛ hy
    hm_rough hm_sqf (hlog m hm_A) hm_w⟩

private lemma sum_Icc_inv_mul_pred {z n : ℕ} :
    ∑ k ∈ Finset.Icc z (z + n), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / ((z : ℝ) - 1) - 1 / ((z + n : ℕ) : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hIcc : Finset.Icc z (z + (n + 1)) = insert (z + n + 1) (Finset.Icc z (z + n)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : z + n + 1 ∉ Finset.Icc z (z + n) := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast
    ring

/-- **A2_03a.3 (Elementary Prime-Square Divisibility Bound on `(X, X + H]`)**:
At most `2 H / z + y_nat` integers in `Finset.Ioc X (X + H)` are divisible by `p²` for some
prime `z ≤ p ≤ y_nat`. -/
theorem card_Ioc_exists_prime_sq_dvd_le (X H : ℕ) {z y_nat : ℕ} (hz : 2 ≤ z) :
    (((Finset.Ioc X (X + H)).filter
        (fun m ↦ ∃ p ∈ (y_nat + 1).primesBelow \ z.primesBelow, p ^ 2 ∣ m)).card : ℝ) ≤
      2 * (H : ℝ) / (z : ℝ) + (y_nat : ℝ) := by
  set S := (y_nat + 1).primesBelow \ z.primesBelow
  have hsub :
      (Finset.Ioc X (X + H)).filter (fun m ↦ ∃ p ∈ S, p ^ 2 ∣ m) ⊆
        S.biUnion (fun p ↦ (Finset.Ioc X (X + H)).filter (p ^ 2 ∣ ·)) := by
    intro m hm
    have hm_filt := Finset.mem_filter.mp hm
    obtain ⟨p, hp_S, hp_dvd⟩ := hm_filt.2
    exact Finset.mem_biUnion.mpr ⟨p, hp_S, Finset.mem_filter.mpr ⟨hm_filt.1, hp_dvd⟩⟩
  have hcard_union :
      (((Finset.Ioc X (X + H)).filter (fun m ↦ ∃ p ∈ S, p ^ 2 ∣ m)).card : ℝ) ≤
        ∑ p ∈ S, (((Finset.Ioc X (X + H)).filter (p ^ 2 ∣ ·)).card : ℝ) := by
    have hle : ((Finset.Ioc X (X + H)).filter (fun m ↦ ∃ p ∈ S, p ^ 2 ∣ m)).card ≤
        ∑ p ∈ S, ((Finset.Ioc X (X + H)).filter (p ^ 2 ∣ ·)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hle
  have hdvd_card : ∀ d : ℕ, 0 < d →
      (((Finset.Ioc X (X + H)).filter (d ∣ ·)).card : ℝ) ≤ (H : ℝ) / (d : ℝ) + 1 := by
    intro d hd
    have hcard_nat : ((Finset.Ioc X (X + H)).filter (d ∣ ·)).card ≤
        (Finset.Ioc (X / d) ((X + H) / d)).card := by
      refine Finset.card_le_card_of_injOn (fun m ↦ m / d) ?_ ?_
      · intro m hm
        have hm_filt := Finset.mem_filter.mp hm
        have hm_ioc := Finset.mem_Ioc.mp hm_filt.1
        have hm_eq : d * (m / d) = m := Nat.mul_div_cancel' hm_filt.2
        have hlt : X / d < m / d := by
          by_contra hle
          have hle' : m / d ≤ X / d := Nat.le_of_not_lt hle
          have hmul : m ≤ d * (X / d) := by
            rw [← hm_eq]
            exact Nat.mul_le_mul_left d hle'
          have := hmul.trans (Nat.mul_div_le X d)
          omega
        exact Finset.mem_Ioc.mpr ⟨hlt, Nat.div_le_div_right hm_ioc.2⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        have hm1_dvd : d ∣ m₁ := (Finset.mem_filter.mp hm₁).2
        have hm2_dvd : d ∣ m₂ := (Finset.mem_filter.mp hm₂).2
        calc
          m₁ = d * (m₁ / d) := (Nat.mul_div_cancel' hm1_dvd).symm
          _ = d * (m₂ / d) := by rw [heq]
          _ = m₂ := Nat.mul_div_cancel' hm2_dvd
    rw [Nat.card_Ioc] at hcard_nat
    have hmul_le : d * ((X + H) / d - X / d) ≤ H + d := by
      have h1 : X < d * (X / d + 1) := Nat.lt_mul_div_succ X hd
      have h2 : d * ((X + H) / d) ≤ X + H := Nat.mul_div_le (X + H) d
      have h3 : X / d ≤ (X + H) / d := Nat.div_le_div_right (Nat.le_add_right X H)
      rw [Nat.mul_sub_left_distrib]
      have h4 : d * ((X + H) / d) ≤ d * (X / d) + d + H := by
        have : d * (X / d + 1) = d * (X / d) + d := by ring
        omega
      have h5 : d * (X / d) ≤ d * ((X + H) / d) := Nat.mul_le_mul_left d h3
      omega
    have hmul_real : (d : ℝ) * (((X + H) / d - X / d : ℕ) : ℝ) ≤ (H : ℝ) + (d : ℝ) := by
      exact_mod_cast hmul_le
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hdiv_le : (((X + H) / d - X / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) + 1 := by
      rw [← div_add_same hd_pos.ne']
      exact (le_div_iff₀ hd_pos).mpr (by linarith)
    exact (Nat.cast_le.mpr hcard_nat).trans hdiv_le
  have hsum_le :
      ∑ p ∈ S, (((Finset.Ioc X (X + H)).filter (p ^ 2 ∣ ·)).card : ℝ) ≤
        (H : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + (S.card : ℝ) := by
    calc
      ∑ p ∈ S, (((Finset.Ioc X (X + H)).filter (p ^ 2 ∣ ·)).card : ℝ)
        ≤ ∑ p ∈ S, ((H : ℝ) / (p : ℝ) ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_prime := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1
          have h := hdvd_card (p ^ 2) (pow_pos hp_prime.pos 2)
          push_cast at h
          exact h
      _ = (H : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + (S.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
  have hS_card : (S.card : ℝ) ≤ (y_nat : ℝ) := by
    have hS_sub : S ⊆ Finset.Icc 1 y_nat := by
      intro p hp
      have hp_mem := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hp_mem.2.one_le, Nat.lt_succ_iff.mp hp_mem.1⟩
    have hle : S.card ≤ (Finset.Icc 1 y_nat).card := Finset.card_le_card hS_sub
    rw [Nat.card_Icc] at hle
    have hy_eq : y_nat + 1 - 1 = y_nat := by omega
    rw [hy_eq] at hle
    exact_mod_cast hle
  have hsum_inv_sq : ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ 2 / (z : ℝ) := by
    by_cases hzy : z ≤ y_nat
    · have hS_sub : S ⊆ Finset.Icc z y_nat := by
        intro p hp
        have hp_sdiff := Finset.mem_sdiff.mp hp
        have hp_mem := Nat.mem_primesBelow.mp hp_sdiff.1
        have hp_ge : z ≤ p := by
          by_contra hlt
          exact hp_sdiff.2 (Nat.mem_primesBelow.mpr ⟨Nat.lt_of_not_le hlt, hp_mem.2⟩)
        exact Finset.mem_Icc.mpr ⟨hp_ge, Nat.lt_succ_iff.mp hp_mem.1⟩
      have hle_icc : ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ ∑ k ∈ Finset.Icc z y_nat, 1 / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
      have hle_tel :
          ∑ k ∈ Finset.Icc z y_nat, 1 / (k : ℝ) ^ 2 ≤
            ∑ k ∈ Finset.Icc z y_nat, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_ge : 2 ≤ k := hz.trans (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge
          linarith
        have hdiff_eq : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
          field_simp [hk_pos.ne', hk1_pos.ne']
          ring
        rw [hdiff_eq]
        refine one_div_le_one_div_of_le (mul_pos hk_pos hk1_pos) ?_
        nlinarith
      have htel_eq :
          ∑ k ∈ Finset.Icc z y_nat, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
            1 / ((z : ℝ) - 1) - 1 / (y_nat : ℝ) := by
        have hy_eq : y_nat = z + (y_nat - z) := by omega
        conv_lhs => rw [hy_eq]
        rw [sum_Icc_inv_mul_pred, ← hy_eq]
      have hz1_le : 1 / ((z : ℝ) - 1) ≤ 2 / (z : ℝ) := by
        have hz_pos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
        have hz1_pos : (0 : ℝ) < (z : ℝ) - 1 := by
          have : (2 : ℝ) ≤ z := by exact_mod_cast hz
          linarith
        rw [div_le_div_iff₀ hz1_pos hz_pos]
        have : (2 : ℝ) ≤ z := by exact_mod_cast hz
        linarith
      have hy_nonneg : (0 : ℝ) ≤ 1 / (y_nat : ℝ) := by positivity
      linarith [hle_icc, hle_tel, htel_eq, hz1_le, hy_nonneg]
    · have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hp_sdiff := Finset.mem_sdiff.mp hp
        have hp_mem := Nat.mem_primesBelow.mp hp_sdiff.1
        have hp_lt : p ≤ y_nat := Nat.lt_succ_iff.mp hp_mem.1
        have hp_ge : z ≤ p := by
          by_contra hlt
          exact hp_sdiff.2 (Nat.mem_primesBelow.mpr ⟨Nat.lt_of_not_le hlt, hp_mem.2⟩)
        omega
      rw [hS_empty, Finset.sum_empty]
      positivity
  have hH_mul : (H : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 2 * (H : ℝ) / (z : ℝ) := by
    calc
      (H : ℝ) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2)
        ≤ (H : ℝ) * (2 / (z : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv_sq (Nat.cast_nonneg H)
      _ = 2 * (H : ℝ) / (z : ℝ) := by ring
  linarith [hcard_union, hsum_le, hH_mul, hS_card]

private lemma log_one_sub_bounds {x : ℝ} (hx : |x| < 1) :
    -(x + x ^ 2 / 2 + x ^ 3 / 3 + |x| ^ 4 / (1 - |x|)) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(x + x ^ 2 / 2 + x ^ 3 / 3) + |x| ^ 4 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 3
  have hsum : ∑ i ∈ Finset.range 3, x ^ (i + 1) / (i + 1) =
      x + x ^ 2 / 2 + x ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  rw [hsum] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

private lemma log_rat_eq_log3_add {x c : ℝ} (hc : 0 < c) (heq : x = 3 * c) :
    Real.log x = Real.log 3 + Real.log c := by
  rw [heq, Real.log_mul (by norm_num) hc.ne']

private lemma log_rat_eq_two_log3_add {x c : ℝ} (hc : 0 < c) (heq : x = 9 * c) :
    Real.log x = 2 * Real.log 3 + Real.log c := by
  rw [heq, show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) hc.ne',
    Real.log_mul (by norm_num) (by norm_num)]
  ring

private lemma log_rat_eq_three_log2_add {x c : ℝ} (hc : 0 < c) (heq : x = 8 * c) :
    Real.log x = 3 * Real.log 2 + Real.log c := by
  rw [heq, Real.log_mul (by norm_num) hc.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num

/-- **A2_03a.4 (Exact Richert Integral Identity & Certified `P₃` / `P₂` Brackets)**:
Evaluates `∫_{1/v}^{1/u} ((1 - u t) / t) * (1 / (1 - t)) dt` in closed form and certifies
strictly positive Richert brackets for `P₃`, `P₂` Option A (`α = 0.585`), and `P₂` Option B
(`α = 0.588`) including the `CHAMP-1B` barrier loss `13 / 1000`. -/
theorem richert_integral_exact_and_brackets :
    (∀ u v : ℝ, 1 < u → u < v →
      ∫ t in (1 / v)..(1 / u), ((1 - u * t) / t) * (1 / (1 - t)) =
        u * Real.log (v / u) - (u - 1) * Real.log ((v - 1) / (u - 1))) ∧
    ((1 / 2 : ℝ) ≤
      (Real.log ((199 / 50 : ℝ) - 1) - 13 / 1000) -
        (5000 / 6523 : ℝ) *
          ((67 / 50 : ℝ) * Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) -
            ((67 / 50 : ℝ) - 1) * Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1)))) ∧
    ((8 / 1000 : ℝ) ≤
      (Real.log ((4 : ℝ) - 1) - 13 / 1000) -
        (1000 / 645 : ℝ) *
          ((137 / 100 : ℝ) * Real.log ((4 : ℝ) / (137 / 100 : ℝ)) -
            ((137 / 100 : ℝ) - 1) * Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1)))) ∧
    ((15 / 1000 : ℝ) ≤
      (Real.log ((4 : ℝ) - 1) - 13 / 1000) -
        (100 / 64 : ℝ) *
          ((138 / 100 : ℝ) * Real.log ((4 : ℝ) / (138 / 100 : ℝ)) -
            ((138 / 100 : ℝ) - 1) * Real.log (((4 : ℝ) - 1) / ((138 / 100 : ℝ) - 1)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu huv
    have hv : 1 < v := hu.trans huv
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := by linarith
    have hu1_pos : 0 < u - 1 := by linarith
    have hv1_pos : 0 < v - 1 := by linarith
    have hinv_le : 1 / v ≤ 1 / u := one_div_le_one_div_of_le hu_pos huv.le
    have ht_bounds : ∀ t ∈ Set.uIcc (1 / v) (1 / u), 0 < t ∧ t < 1 := by
      intro t ht
      rw [Set.uIcc_of_le hinv_le, Set.mem_Icc] at ht
      have h1 : 0 < 1 / v := one_div_pos.mpr hv_pos
      have h2 : 1 / u < 1 := (div_lt_one hu_pos).mpr hu
      exact ⟨h1.trans_le ht.1, ht.2.trans_lt h2⟩
    let F : ℝ → ℝ := fun t ↦ Real.log t + (u - 1) * Real.log (1 - t)
    have hderiv : ∀ t ∈ Set.uIcc (1 / v) (1 / u),
        HasDerivAt F (((1 - u * t) / t) * (1 / (1 - t))) t := by
      intro t ht
      obtain ⟨ht0, ht1⟩ := ht_bounds t ht
      have h1t : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t.ne').comp t hd2
      have hd4 : HasDerivAt (fun x : ℝ ↦ (u - 1) * Real.log (1 - x))
          ((u - 1) * ((1 - t)⁻¹ * (-1))) t := hd3.const_mul (u - 1)
      have hdF := hd1.add hd4
      convert hdF using 1
      field_simp [ht0.ne', h1t.ne']
      ring
    have hcont : ContinuousOn (fun t : ℝ ↦ ((1 - u * t) / t) * (1 / (1 - t)))
        (Set.uIcc (1 / v) (1 / u)) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.div (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
          continuousOn_id fun t ht ↦ (ht_bounds t ht).1.ne'
      · refine ContinuousOn.div continuousOn_const
          (continuous_const.sub continuous_id).continuousOn fun t ht ↦
          sub_ne_zero.mpr (ht_bounds t ht).2.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h1u : 1 - 1 / u = (u - 1) / u := by field_simp [hu_pos.ne']
    have h1v : 1 - 1 / v = (v - 1) / v := by field_simp [hv_pos.ne']
    dsimp [F]
    rw [h1u, h1v, Real.log_div one_ne_zero hu_pos.ne', Real.log_div one_ne_zero hv_pos.ne',
      Real.log_one, Real.log_div hu1_pos.ne' hu_pos.ne', Real.log_div hv1_pos.ne' hv_pos.ne',
      Real.log_div hv_pos.ne' hu_pos.ne', Real.log_div hv1_pos.ne' hu1_pos.ne']
    ring
  · have h3_gt := Real.log_three_gt_d9
    have h3_lt := Real.log_three_lt_d9
    have h149_50 : Real.log ((199 / 50 : ℝ) - 1) = Real.log 3 + Real.log (149 / 150) :=
      log_rat_eq_log3_add (by norm_num) (by norm_num)
    have h199_67 : Real.log ((199 / 50 : ℝ) / (67 / 50 : ℝ)) = Real.log 3 + Real.log (199 / 201) :=
      log_rat_eq_log3_add (by norm_num) (by norm_num)
    have h149_17 : Real.log (((199 / 50 : ℝ) - 1) / ((67 / 50 : ℝ) - 1)) =
        2 * Real.log 3 + Real.log (149 / 153) :=
      log_rat_eq_two_log3_add (by norm_num) (by norm_num)
    have hb1 := (log_one_sub_bounds (x := 1 / 150) (by norm_num)).1
    have hb2 := (log_one_sub_bounds (x := 2 / 201) (by norm_num)).2
    have hb3 := (log_one_sub_bounds (x := 4 / 153) (by norm_num)).1
    norm_num at hb1 hb2 hb3
    rw [h149_50, h199_67, h149_17]
    linarith
  · have h2_gt := Real.log_two_gt_d9
    have h2_lt := Real.log_two_lt_d9
    have h3_gt := Real.log_three_gt_d9
    have h3_lt := Real.log_three_lt_d9
    have h4_1 : (4 : ℝ) - 1 = 3 := by norm_num
    have h400_137 : Real.log ((4 : ℝ) / (137 / 100 : ℝ)) = Real.log 3 + Real.log (400 / 411) :=
      log_rat_eq_log3_add (by norm_num) (by norm_num)
    have h300_37 : Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1)) =
        3 * Real.log 2 - Real.log (74 / 75) := by
      have hsub : Real.log (((4 : ℝ) - 1) / ((137 / 100 : ℝ) - 1)) =
          Real.log (8 : ℝ) - Real.log (74 / 75) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        congr 1
        norm_num
      rw [hsub, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have hb1 := (log_one_sub_bounds (x := 11 / 411) (by norm_num)).2
    have hb2 := (log_one_sub_bounds (x := 1 / 75) (by norm_num)).2
    norm_num at hb1 hb2
    rw [h400_137, h300_37, h4_1]
    linarith
  · have h2_gt := Real.log_two_gt_d9
    have h2_lt := Real.log_two_lt_d9
    have h3_gt := Real.log_three_gt_d9
    have h3_lt := Real.log_three_lt_d9
    have h4_1 : (4 : ℝ) - 1 = 3 := by norm_num
    have h200_69 : Real.log ((4 : ℝ) / (138 / 100 : ℝ)) = Real.log 3 + Real.log (200 / 207) :=
      log_rat_eq_log3_add (by norm_num) (by norm_num)
    have h150_19 : Real.log (((4 : ℝ) - 1) / ((138 / 100 : ℝ) - 1)) =
        3 * Real.log 2 + Real.log (75 / 76) :=
      log_rat_eq_three_log2_add (by norm_num) (by norm_num)
    have hb1 := (log_one_sub_bounds (x := 7 / 207) (by norm_num)).2
    have hb2 := (log_one_sub_bounds (x := 1 / 76) (by norm_num)).1
    norm_num at hb1 hb2
    rw [h200_69, h150_19, h4_1]
    linarith

end Andrica
