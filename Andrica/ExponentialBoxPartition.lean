import Andrica.IwaniecEpsBoxDiscretization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Task `A2_04c1` — Exponential `(1 + η)`-Box Partition, Tuple-Count Bound & Dyadic Splitting

Isolated Neon proof task (`Andrica/Tasks/A2_04c1_ExponentialBoxPartition.lean`).
Connects `Andrica.IwaniecEpsBoxDiscretization` (`A2_04a`) to `Andrica.LevelPointFiveEightFiveEngine`
(`A2_04b2`) for Track A2 `P₂` (`A2_04`):

1. `expBox_properties` (`A2_04c1.1`):
   Defines `expBoxEnd z₀ η j := (z₀ : ℝ) ^ ((1 + η) ^ j)`, `expBoxIdx z₀ z η p` (returning `0`
   for `p < z₀`, `1 + ⌊log(log p / log z₀) / log(1 + η)⌋₊` for `z₀ ≤ p < z`, and `J_max + 1` for
   `z ≤ p` so that `1 ≤ idx p ≤ J_max ↔ z₀ ≤ p < z`!), and `expBoxUpper z₀ z η p`, proving
   monotonicity, `p ≤ expBoxUpper p`, `p ≥ z₀ → expBoxUpper p ≤ p ^ (1 + η)`, and `p < z → idx p ≤ J_max`.
2. `riBox_rough_partition_into_boxTuples` (`A2_04c1.2`):
   Partitions the `z₀`-rough part of `riBoxUpperSet D E z` and `riBoxLowerSet D E z` into disjoint
   `boxTupleSet ⌊D⌋₊ idx T` fibers indexed by `validTuples : Finset (List ℕ)` with:
   - every `T ∈ validTuples` descending (`T.Pairwise (· ≥ ·)`), all entries in `[1, J_max]`,
     length `≤ L_max := ⌊Real.log D / Real.log z₀⌋₊`, and satisfying the box-level upper (resp.
     lower) Rosser–Iwaniec condition with `B j := if j = 0 then (z₀ : ℝ) else expBoxEnd z₀ η j`,
   - exact tuple-count ceiling `validTuples.card ≤ (J_max + 2) ^ (L_max + 1)` (a pure constant
     independent of `D` when `log z / log z₀` and `log D / log z₀` are bounded!).
3. `sum_subset_Icc_eq_dyadic_blocks` (`A2_04c1.3`):
   Exact dyadic partition of any `S ⊆ Finset.Icc 1 N` (`1 ≤ N`):
   `∑ m ∈ S, f m = ∑ k ∈ Finset.range (Nat.log 2 N + 1), ∑ m ∈ S.filter (fun m ↦ 2 ^ k ≤ m ∧ m < 2 * 2 ^ k), f m`.

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset

/-- Exponential box endpoint `(z₀ : ℝ) ^ ((1 + η) ^ j)`. -/
noncomputable def expBoxEnd (z₀ : ℕ) (η : ℝ) (j : ℕ) : ℝ :=
  (z₀ : ℝ) ^ ((1 + η) ^ j)

/-- Number of exponential boxes covering `[z₀, z)`. -/
noncomputable def expBoxCount (z₀ z : ℕ) (η : ℝ) : ℕ :=
  Nat.ceil (Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η)) + 1

/-- Monotone box-index assignment satisfying `1 ≤ expBoxIdx z₀ z η p ≤ expBoxCount z₀ z η ↔ z₀ ≤ p < z`. -/
noncomputable def expBoxIdx (z₀ z : ℕ) (η : ℝ) (p : ℕ) : ℕ :=
  if p < z₀ then 0
  else if p < z then
    1 + Nat.floor (Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η))
  else
    expBoxCount z₀ z η + 1 + p

/-- Box upper-bound function `B(j)` matching `expBoxIdx` for ALL `p ≥ 1` (`A2_04a.2` compatible). -/
noncomputable def expBoxBound (z₀ z : ℕ) (η : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (z₀ : ℝ)
  else if j ≤ expBoxCount z₀ z η then expBoxEnd z₀ η j
  else max (expBoxEnd z₀ η (expBoxCount z₀ z η)) (j : ℝ)

/-- Prime majorant `E(p)` equal to `p` below `z₀` and `expBoxEnd z₀ η (idx p)` on `[z₀, z)`. -/
noncomputable def expBoxUpper (z₀ z : ℕ) (η : ℝ) (p : ℕ) : ℝ :=
  if p < z₀ then (p : ℝ)
  else if p < z then expBoxBound z₀ z η (expBoxIdx z₀ z η p)
  else (p : ℝ)

/-! ### Internal Helpers for `A2_04c1` -/

private lemma expBoxEnd_mono {z₀ : ℕ} (hz₀ : 2 ≤ z₀) {η : ℝ} (hη : 0 < η) :
    Monotone (expBoxEnd z₀ η) := by
  intro i j hij
  unfold expBoxEnd
  have hz1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
  have h1η : (1 : ℝ) ≤ 1 + η := by linarith
  exact Real.rpow_le_rpow_of_exponent_le hz1 (pow_le_pow_right₀ h1η hij)

private lemma expBoxEnd_one_ge {z₀ : ℕ} (hz₀ : 2 ≤ z₀) {η : ℝ} (hη : 0 < η) :
    (z₀ : ℝ) ≤ expBoxEnd z₀ η 1 := by
  unfold expBoxEnd
  have hz1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
  have h1η : (1 : ℝ) ≤ (1 + η) ^ 1 := by simpa using (by linarith : (1 : ℝ) ≤ 1 + η)
  simpa using Real.rpow_le_rpow_of_exponent_le hz1 h1η

private lemma nat_floor_le_ceil_of_le {x y : ℝ} (hxy : x ≤ y) :
    Nat.floor x ≤ Nat.ceil y := by
  by_cases hx : 0 ≤ x
  · have hcast : ((Nat.floor x : ℕ) : ℝ) ≤ ((Nat.ceil y : ℕ) : ℝ) :=
      (Nat.floor_le hx).trans (hxy.trans (Nat.le_ceil y))
    exact_mod_cast hcast
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx)]
    exact Nat.zero_le _

/-- **A2_04c1.1 (Properties of the Exponential `(1 + η)`-Box Grid)**:
Certifies monotonicity, exact range characterization `1 ≤ idx p ≤ J ↔ z₀ ≤ p < z`, majorization
`p ≤ expBoxUpper p ≤ p ^ (1 + η)` on `[z₀, z)`, and global `p ≤ B (idx p)` for `A2_04a.2`. -/
theorem expBox_properties {z₀ z : ℕ} {η : ℝ} (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z) (hη : 0 < η) :
    Monotone (expBoxBound z₀ z η) ∧
    (∀ j : ℕ, 1 ≤ expBoxBound z₀ z η j) ∧
    Monotone (expBoxIdx z₀ z η) ∧
    (∀ p : ℕ, (1 ≤ expBoxIdx z₀ z η p ∧ expBoxIdx z₀ z η p ≤ expBoxCount z₀ z η) ↔
      z₀ ≤ p ∧ p < z) ∧
    (∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ expBoxUpper z₀ z η p) ∧
    (∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ expBoxBound z₀ z η (expBoxIdx z₀ z η p)) ∧
    (∀ p : ℕ, z₀ ≤ p → p < z → expBoxUpper z₀ z η p ≤ (p : ℝ) ^ (1 + η)) := by
  set J := expBoxCount z₀ z η
  have _ := hz
  have hJ1 : 1 ≤ J := by dsimp [J, expBoxCount]; omega
  have hz₀_gt1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 1 < z₀)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos hz₀_gt1
  have h1η_gt1 : (1 : ℝ) < 1 + η := by linarith
  have h1η_pos : (0 : ℝ) < 1 + η := by linarith
  have hlog1η_pos : 0 < Real.log (1 + η) := Real.log_pos h1η_gt1
  have hEnd_mono : Monotone (expBoxEnd z₀ η) := expBoxEnd_mono hz₀ hη
  have hEnd1 : (z₀ : ℝ) ≤ expBoxEnd z₀ η 1 := expBoxEnd_one_ge hz₀ hη
  have hB_mono : Monotone (expBoxBound z₀ z η) := by
    intro a b hab
    unfold expBoxBound
    change (if a = 0 then (z₀ : ℝ) else if a ≤ J then expBoxEnd z₀ η a
        else max (expBoxEnd z₀ η J) (a : ℝ)) ≤
      (if b = 0 then (z₀ : ℝ) else if b ≤ J then expBoxEnd z₀ η b
        else max (expBoxEnd z₀ η J) (b : ℝ))
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      by_cases hb0 : b = 0
      · simp [hb0]
      · simp only [hb0, ↓reduceIte]
        by_cases hbJ : b ≤ J
        · simp only [hbJ, ↓reduceIte]
          exact hEnd1.trans (hEnd_mono (by omega))
        · simp only [hbJ, ↓reduceIte]
          exact le_max_of_le_left (hEnd1.trans (hEnd_mono hJ1))
    · simp only [ha0, ↓reduceIte]
      have hb0 : b ≠ 0 := by omega
      simp only [hb0, ↓reduceIte]
      by_cases haJ : a ≤ J
      · simp only [haJ, ↓reduceIte]
        by_cases hbJ : b ≤ J
        · simp only [hbJ, ↓reduceIte]
          exact hEnd_mono hab
        · simp only [hbJ, ↓reduceIte]
          exact le_max_of_le_left (hEnd_mono haJ)
      · have hbJ : ¬ b ≤ J := by omega
        simp only [haJ, hbJ, ↓reduceIte]
        exact max_le (le_max_left _ _) (le_max_of_le_right (Nat.cast_le.mpr hab))
  have hB_ge1 : ∀ j : ℕ, 1 ≤ expBoxBound z₀ z η j := fun j ↦ by
    have h0 : (1 : ℝ) ≤ expBoxBound z₀ z η 0 := by
      unfold expBoxBound
      simp only [↓reduceIte]
      linarith
    exact h0.trans (hB_mono (Nat.zero_le j))
  have hidx_lt_z : ∀ p : ℕ, z₀ ≤ p → p < z →
      1 ≤ expBoxIdx z₀ z η p ∧ expBoxIdx z₀ z η p ≤ J := by
    intro p hpz₀ hpz
    have hpnz₀ : ¬ p < z₀ := not_lt.mpr hpz₀
    unfold expBoxIdx
    change 1 ≤ (if p < z₀ then 0 else if p < z then
        1 + Nat.floor (Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η))
        else J + 1 + p) ∧
      (if p < z₀ then 0 else if p < z then
        1 + Nat.floor (Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η))
        else J + 1 + p) ≤ J
    simp only [hpnz₀, hpz, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hz₀_pos (Nat.cast_le.mpr hpz₀)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith [show (z₀ : ℝ) ≤ (p : ℝ) by exact_mod_cast hpz₀])
    have hlogp_le_logz : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log hp_pos (Nat.cast_le.mpr hpz.le)
    have hratio_pos : 0 < Real.log (p : ℝ) / Real.log (z₀ : ℝ) := div_pos hlogp_pos hlogz₀_pos
    have hratio_le : Real.log (p : ℝ) / Real.log (z₀ : ℝ) ≤ Real.log (z : ℝ) / Real.log (z₀ : ℝ) :=
      div_le_div_of_nonneg_right hlogp_le_logz hlogz₀_pos.le
    have hlog2_le : Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) ≤
        Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) :=
      Real.log_le_log hratio_pos hratio_le
    have harg_le : Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η) ≤
        Real.log (Real.log (z : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η) :=
      div_le_div_of_nonneg_right hlog2_le hlog1η_pos.le
    have hfl := nat_floor_le_ceil_of_le harg_le
    dsimp [J, expBoxCount]
    omega
  have hidx_mono : Monotone (expBoxIdx z₀ z η) := by
    intro a b hab
    by_cases haz₀ : a < z₀
    · unfold expBoxIdx
      simp [haz₀]
    · have hbz₀ : ¬ b < z₀ := by omega
      have haz₀_le : z₀ ≤ a := not_lt.mp haz₀
      by_cases haz : a < z
      · by_cases hbz : b < z
        · unfold expBoxIdx
          simp only [haz₀, hbz₀, haz, hbz, ↓reduceIte]
          refine Nat.add_le_add_left (Nat.floor_mono ?_) 1
          have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hz₀_pos (Nat.cast_le.mpr haz₀_le)
          have hloga_pos : 0 < Real.log (a : ℝ) :=
            Real.log_pos (by linarith [show (z₀ : ℝ) ≤ (a : ℝ) by exact_mod_cast haz₀_le])
          have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
            Real.log_le_log ha_pos (Nat.cast_le.mpr hab)
          have hratio_pos : 0 < Real.log (a : ℝ) / Real.log (z₀ : ℝ) := div_pos hloga_pos hlogz₀_pos
          have hratio_le : Real.log (a : ℝ) / Real.log (z₀ : ℝ) ≤ Real.log (b : ℝ) / Real.log (z₀ : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hlogz₀_pos.le
          exact div_le_div_of_nonneg_right (Real.log_le_log hratio_pos hratio_le) hlog1η_pos.le
        · have h1 := (hidx_lt_z a haz₀_le haz).2
          have h2 : expBoxIdx z₀ z η b = J + 1 + b := by
            unfold expBoxIdx
            simp [hbz₀, hbz, J]
          omega
      · have hbz : ¬ b < z := by omega
        unfold expBoxIdx
        simp only [haz₀, hbz₀, haz, hbz, ↓reduceIte]
        omega
  have hidx_range : ∀ p : ℕ, (1 ≤ expBoxIdx z₀ z η p ∧ expBoxIdx z₀ z η p ≤ J) ↔ z₀ ≤ p ∧ p < z := by
    intro p
    constructor
    · rintro ⟨h1, hJ⟩
      by_cases hpz₀ : p < z₀
      · unfold expBoxIdx at h1
        simp [hpz₀] at h1
      · have hpz₀_le : z₀ ≤ p := not_lt.mp hpz₀
        refine ⟨hpz₀_le, ?_⟩
        by_contra hpz
        unfold expBoxIdx at hJ
        simp only [hpz₀, hpz, ↓reduceIte] at hJ
        change J + 1 + p ≤ J at hJ
        omega
    · rintro ⟨hpz₀, hpz⟩
      exact hidx_lt_z p hpz₀ hpz
  have hmid_bounds : ∀ p : ℕ, z₀ ≤ p → p < z →
      (p : ℝ) ≤ expBoxBound z₀ z η (expBoxIdx z₀ z η p) ∧
      expBoxBound z₀ z η (expBoxIdx z₀ z η p) ≤ (p : ℝ) ^ (1 + η) := by
    intro p hpz₀ hpz
    obtain ⟨h1, hJ⟩ := hidx_lt_z p hpz₀ hpz
    have hpnz₀ : ¬ p < z₀ := not_lt.mpr hpz₀
    set x := Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) / Real.log (1 + η)
    set k := Nat.floor x
    have hidx_eq : expBoxIdx z₀ z η p = 1 + k := by
      unfold expBoxIdx
      simp [hpnz₀, hpz, x, k]
    have hB_eq : expBoxBound z₀ z η (expBoxIdx z₀ z η p) = (z₀ : ℝ) ^ ((1 + η) ^ (k + 1)) := by
      rw [hidx_eq]
      unfold expBoxBound
      have hne0 : k + 1 ≠ 0 := by omega
      have hleJ : k + 1 ≤ expBoxCount z₀ z η := by
        have h1k : 1 + k ≤ J := by rw [← hidx_eq]; exact hJ
        dsimp [J] at h1k
        omega
      rw [add_comm 1 k]
      simp only [hne0, hleJ, ↓reduceIte, expBoxEnd]
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp_ge : Real.log (z₀ : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hz₀_pos (Nat.cast_le.mpr hpz₀)
    have hratio_ge1 : 1 ≤ Real.log (p : ℝ) / Real.log (z₀ : ℝ) :=
      (one_le_div hlogz₀_pos).mpr hlogp_ge
    have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg hratio_ge1) hlog1η_pos.le
    rw [hB_eq]
    constructor
    · have hlt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have hlog_lt : Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) <
          ((k + 1 : ℕ) : ℝ) * Real.log (1 + η) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hlog1η_pos).mp hlt
      rw [← Real.log_pow (1 + η) (k + 1)] at hlog_lt
      have hratio_pos : 0 < Real.log (p : ℝ) / Real.log (z₀ : ℝ) := by linarith
      have hexp_lt : Real.log (p : ℝ) / Real.log (z₀ : ℝ) < (1 + η) ^ (k + 1) := by
        calc Real.log (p : ℝ) / Real.log (z₀ : ℝ)
          _ = Real.exp (Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ))) :=
                (Real.exp_log hratio_pos).symm
          _ < Real.exp (Real.log ((1 + η) ^ (k + 1))) := Real.exp_lt_exp.mpr hlog_lt
          _ = (1 + η) ^ (k + 1) := Real.exp_log (pow_pos h1η_pos _)
      have hlogp_lt : Real.log (p : ℝ) < (1 + η) ^ (k + 1) * Real.log (z₀ : ℝ) :=
        (div_lt_iff₀ hlogz₀_pos).mp hexp_lt
      rw [Real.rpow_def_of_pos hz₀_pos]
      calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp (Real.log (z₀ : ℝ) * (1 + η) ^ (k + 1)) := by
              exact (Real.exp_lt_exp.mpr (by linarith)).le
    · have hle : (k : ℝ) ≤ x := Nat.floor_le hx_nn
      have hlog_le : (k : ℝ) * Real.log (1 + η) ≤
          Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) :=
        (le_div_iff₀ hlog1η_pos).mp hle
      rw [← Real.log_pow (1 + η) k] at hlog_le
      have hratio_pos : 0 < Real.log (p : ℝ) / Real.log (z₀ : ℝ) := by linarith
      have hexp_le : (1 + η) ^ k ≤ Real.log (p : ℝ) / Real.log (z₀ : ℝ) := by
        calc (1 + η) ^ k = Real.exp (Real.log ((1 + η) ^ k)) := (Real.exp_log (pow_pos h1η_pos _)).symm
          _ ≤ Real.exp (Real.log (Real.log (p : ℝ) / Real.log (z₀ : ℝ))) :=
                Real.exp_le_exp.mpr hlog_le
          _ = Real.log (p : ℝ) / Real.log (z₀ : ℝ) := Real.exp_log hratio_pos
      have hmul1 : (1 + η) ^ (k + 1) ≤ (1 + η) * (Real.log (p : ℝ) / Real.log (z₀ : ℝ)) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left hexp_le h1η_pos.le
      have hmul2 : Real.log (z₀ : ℝ) * (1 + η) ^ (k + 1) ≤ Real.log (p : ℝ) * (1 + η) := by
        have h := mul_le_mul_of_nonneg_left hmul1 hlogz₀_pos.le
        have heq : Real.log (z₀ : ℝ) * ((1 + η) * (Real.log (p : ℝ) / Real.log (z₀ : ℝ))) =
            Real.log (p : ℝ) * (1 + η) := by
          field_simp [hlogz₀_pos.ne']
        linarith
      rw [Real.rpow_def_of_pos hz₀_pos, Real.rpow_def_of_pos hp_pos]
      exact Real.exp_le_exp.mpr hmul2
  have hE_ge : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ expBoxUpper z₀ z η p := by
    intro p _
    unfold expBoxUpper
    by_cases hpz₀ : p < z₀
    · simp [hpz₀]
    · by_cases hpz : p < z
      · simp only [hpz₀, hpz, ↓reduceIte]
        exact (hmid_bounds p (not_lt.mp hpz₀) hpz).1
      · simp [hpz₀, hpz]
  have hp_le_Bidx : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ expBoxBound z₀ z η (expBoxIdx z₀ z η p) := by
    intro p _
    by_cases hpz₀ : p < z₀
    · have hidx0 : expBoxIdx z₀ z η p = 0 := by unfold expBoxIdx; simp [hpz₀]
      rw [hidx0]
      unfold expBoxBound
      simp only [↓reduceIte]
      exact_mod_cast hpz₀.le
    · by_cases hpz : p < z
      · exact (hmid_bounds p (not_lt.mp hpz₀) hpz).1
      · have hidx_eq : expBoxIdx z₀ z η p = J + 1 + p := by
          unfold expBoxIdx; simp [hpz₀, hpz, J]
        rw [hidx_eq]
        unfold expBoxBound
        change (p : ℝ) ≤ if J + 1 + p = 0 then (z₀ : ℝ)
          else if J + 1 + p ≤ J then expBoxEnd z₀ η (J + 1 + p)
          else max (expBoxEnd z₀ η J) ((J + 1 + p : ℕ) : ℝ)
        have hne0 : J + 1 + p ≠ 0 := by omega
        have hnle : ¬ J + 1 + p ≤ J := by omega
        simp only [hne0, hnle, ↓reduceIte]
        exact le_max_of_le_right (by exact_mod_cast (by omega : p ≤ J + 1 + p))
  have hE_le : ∀ p : ℕ, z₀ ≤ p → p < z → expBoxUpper z₀ z η p ≤ (p : ℝ) ^ (1 + η) := by
    intro p hpz₀ hpz
    unfold expBoxUpper
    have hpnz₀ : ¬ p < z₀ := not_lt.mpr hpz₀
    simp only [hpnz₀, hpz, ↓reduceIte]
    exact (hmid_bounds p hpz₀ hpz).2
  exact ⟨hB_mono, hB_ge1, hidx_mono, hidx_range, hE_ge, hp_le_Bidx, hE_le⟩

/-! ### Internal Helpers for `A2_04c1.2` -/

private lemma tupleSet_card_le_pow (U : Finset (List ℕ)) (J L : ℕ)
    (hU : ∀ T ∈ U, T.length ≤ L ∧ ∀ j ∈ T, j ≤ J) :
    U.card ≤ (J + 2) ^ (L + 1) := by
  let pad : List ℕ → Fin (L + 1) → Fin (J + 2) := fun T i ↦
    ⟨min (T[i.1]?.getD (J + 1)) (J + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hinj : Set.InjOn pad (U : Set (List ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    obtain ⟨hL₁, hJ₁⟩ := hU T₁ (Finset.mem_coe.mp hT₁)
    obtain ⟨hL₂, hJ₂⟩ := hU T₂ (Finset.mem_coe.mp hT₂)
    apply List.ext_getElem?
    intro i
    by_cases hi : i < L + 1
    · have hval := congr_arg Fin.val (congr_fun heq ⟨i, hi⟩)
      dsimp only [pad] at hval
      have hget_le : ∀ (T : List ℕ), (∀ j ∈ T, j ≤ J) →
          min (T[i]?.getD (J + 1)) (J + 1) = T[i]?.getD (J + 1) := by
        intro T hT
        cases hopt : T[i]? with
        | none => simp
        | some a =>
          have ha_mem : a ∈ T := List.mem_of_getElem? hopt
          have haJ : a ≤ J := hT a ha_mem
          simp [Nat.min_eq_left (by omega : a ≤ J + 1)]
      rw [hget_le T₁ hJ₁, hget_le T₂ hJ₂] at hval
      cases h1 : T₁[i]? with
      | none =>
        cases h2 : T₂[i]? with
        | none => rfl
        | some b =>
          rw [h1, h2] at hval
          have hb_mem : b ∈ T₂ := List.mem_of_getElem? h2
          have hbJ : b ≤ J := hJ₂ b hb_mem
          simp at hval
          omega
      | some a =>
        cases h2 : T₂[i]? with
        | none =>
          rw [h1, h2] at hval
          have ha_mem : a ∈ T₁ := List.mem_of_getElem? h1
          have haJ : a ≤ J := hJ₁ a ha_mem
          simp at hval
          omega
        | some b =>
          rw [h1, h2] at hval
          simp at hval
          rw [hval]
    · have hi1 : T₁.length ≤ i := by omega
      have hi2 : T₂.length ≤ i := by omega
      rw [List.getElem?_eq_none hi1, List.getElem?_eq_none hi2]
  have hsub : U.image pad ⊆ (Finset.univ : Finset (Fin (L + 1) → Fin (J + 2))) :=
    Finset.subset_univ _
  calc U.card = (U.image pad).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (L + 1) → Fin (J + 2))).card := Finset.card_le_card hsub
    _ = (J + 2) ^ (L + 1) := by simp

private lemma expBoxUpper_eq_bound_idx {z₀ z : ℕ} {η : ℝ} {p : ℕ}
    (hpz₀ : z₀ ≤ p) (hpz : p < z) :
    expBoxUpper z₀ z η p = expBoxBound z₀ z η (expBoxIdx z₀ z η p) := by
  unfold expBoxUpper
  simp [not_lt.mpr hpz₀, hpz]

private lemma length_le_floor_div_log {z₀ : ℕ} (hz₀ : 2 ≤ z₀) {D : ℝ} (_hD : (z₀ : ℝ) ≤ D)
    {d : ℕ} (hd_pos : 1 ≤ d) (hd_le : (d : ℝ) ≤ D) (hd_sq : Squarefree d)
    (hrough : ∀ p ∈ d.primeFactors, z₀ ≤ p) :
    (riDescPrimes d).length ≤ Nat.floor (Real.log D / Real.log (z₀ : ℝ)) := by
  have hz₀_gt1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 1 < z₀)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos hz₀_gt1
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hprod_eq : (riDescPrimes d).prod = d := by
    rw [← Multiset.prod_coe, riDescPrimes, Finset.sort_eq]
    have h := Nat.prod_primeFactors_of_squarefree hd_sq
    rwa [Finset.prod_eq_multiset_prod, Multiset.map_id'] at h
  have hpow_le_prod : ∀ L' : List ℕ, (∀ p ∈ L', z₀ ≤ p) → z₀ ^ L'.length ≤ L'.prod := by
    intro L' hL'
    induction L' with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      have ha : z₀ ≤ a := hL' a List.mem_cons_self
      have ht : z₀ ^ t.length ≤ t.prod := ih fun p hp ↦ hL' p (List.mem_cons_of_mem a hp)
      exact Nat.mul_le_mul ha ht
  have hrough_list : ∀ p ∈ riDescPrimes d, z₀ ≤ p := fun p hp ↦ by
    have : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
    exact hrough p this
  have hzpow : (z₀ : ℝ) ^ (riDescPrimes d).length ≤ D := by
    have h1 : (z₀ : ℝ) ^ (riDescPrimes d).length ≤ ((riDescPrimes d).prod : ℝ) := by
      exact_mod_cast hpow_le_prod (riDescPrimes d) hrough_list
    rw [hprod_eq] at h1
    exact h1.trans hd_le
  have hlog_pow : ((riDescPrimes d).length : ℝ) * Real.log (z₀ : ℝ) ≤ Real.log D := by
    have hlog := Real.log_le_log (pow_pos hz₀_pos _) hzpow
    simpa [Real.log_pow] using hlog
  have hdiv : ((riDescPrimes d).length : ℝ) ≤ Real.log D / Real.log (z₀ : ℝ) :=
    (le_div_iff₀ hlogz₀_pos).mpr hlog_pow
  exact Nat.le_floor hdiv

private lemma list_map_take_B_eq_E {L : List ℕ} {E B : ℕ → ℝ} {idx : ℕ → ℕ}
    (hEB : ∀ p ∈ L, E p = B (idx p)) (i : ℕ) :
    ((L.take i).map E).prod = (((L.map idx).take i).map B).prod := by
  have htake : (L.take i).map E = ((L.map idx).take i).map B := by
    rw [← List.map_take, List.map_map]
    refine List.map_congr_left fun p hp ↦ ?_
    exact hEB p (List.mem_of_mem_take hp)
  rw [htake]

/-- **A2_04c1.2 (Exact Disjoint Partition of `z₀`-Rough `riBoxUpperSet` / `riBoxLowerSet` into `O(1)` Box-Tuples)**:
Partitions the `z₀`-rough divisors of `riBoxUpperSet D E z` and `riBoxLowerSet D E z` into
`≤ (J + 2) ^ (L + 1)` disjoint `boxTupleSet ⌊D⌋₊ idx T` fibers, each satisfying the box-level
Rosser–Iwaniec conditions with `B := expBoxBound z₀ z η`. -/
theorem riBox_rough_partition_into_boxTuples {z₀ z : ℕ} {η D : ℝ}
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z) (hη : 0 < η) (hD : (z₀ : ℝ) ≤ D) :
    let E := expBoxUpper z₀ z η
    let idx := expBoxIdx z₀ z η
    let B := expBoxBound z₀ z η
    let J := expBoxCount z₀ z η
    let L := Nat.floor (Real.log D / Real.log (z₀ : ℝ))
    (∃ (U : Finset (List ℕ)),
      U.card ≤ (J + 2) ^ (L + 1) ∧
      (∀ T ∈ U, T.Pairwise (· ≥ ·) ∧ T.length ≤ L ∧ (∀ j ∈ T, 1 ≤ j ∧ j ≤ J) ∧
        (∀ i : ℕ, (hi : i < T.length) → i % 2 = 0 →
          ((T.take i).map B).prod * (B (T[i]'hi)) ^ 3 < D)) ∧
      (∀ f : ℕ → ℝ,
        ∑ d ∈ (riBoxUpperSet D E z).filter (fun d ↦ ∀ p ∈ d.primeFactors, z₀ ≤ p), f d =
          ∑ T ∈ U, ∑ d ∈ boxTupleSet ⌊D⌋₊ idx T, f d)) ∧
    (∃ (V : Finset (List ℕ)),
      V.card ≤ (J + 2) ^ (L + 1) ∧
      (∀ T ∈ V, T.Pairwise (· ≥ ·) ∧ T.length ≤ L ∧ (∀ j ∈ T, 1 ≤ j ∧ j ≤ J) ∧
        (∀ i : ℕ, (hi : i < T.length) → i % 2 = 1 →
          ((T.take i).map B).prod * (B (T[i]'hi)) ^ 3 < D)) ∧
      (∀ f : ℕ → ℝ,
        ∑ d ∈ (riBoxLowerSet D E z).filter (fun d ↦ ∀ p ∈ d.primeFactors, z₀ ≤ p), f d =
          ∑ T ∈ V, ∑ d ∈ boxTupleSet ⌊D⌋₊ idx T, f d)) := by
  intro E idx B J L
  obtain ⟨_, _, hidx_mono, hidx_range, _, _, _⟩ := expBox_properties hz₀ hz hη
  have hD_nn : 0 ≤ D := le_trans (Nat.cast_nonneg z₀) hD
  let A_up := (riBoxUpperSet D E z).filter (fun d ↦ ∀ p ∈ d.primeFactors, z₀ ≤ p)
  let A_lo := (riBoxLowerSet D E z).filter (fun d ↦ ∀ p ∈ d.primeFactors, z₀ ≤ p)
  let U := A_up.image (fun d ↦ (riDescPrimes d).map idx)
  let V := A_lo.image (fun d ↦ (riDescPrimes d).map idx)
  constructor
  · refine ⟨U, ?_, ?_, ?_⟩
    · refine tupleSet_card_le_pow U J L fun T hT ↦ ?_
      rw [Finset.mem_image] at hT
      obtain ⟨d, hd, rfl⟩ := hT
      simp only [A_up, Finset.mem_filter, riBoxUpperSet, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨⟨hd1, hd_fl⟩, hd_sq, hd_lt, _⟩, hrough⟩
      have hd_le : (d : ℝ) ≤ D := (Nat.le_floor_iff hD_nn).mp hd_fl
      refine ⟨by simpa [List.length_map] using length_le_floor_div_log hz₀ hD hd1 hd_le hd_sq hrough, ?_⟩
      intro j hj
      rw [List.mem_map] at hj
      obtain ⟨p, hp, rfl⟩ := hj
      have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
      exact ((hidx_range p).mpr ⟨hrough p hp_pf, hd_lt p hp_pf⟩).2
    · intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨d, hd, rfl⟩ := hT
      simp only [A_up, Finset.mem_filter, riBoxUpperSet, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨⟨hd1, hd_fl⟩, hd_sq, hd_lt, hup⟩, hrough⟩
      have hd_le : (d : ℝ) ≤ D := (Nat.le_floor_iff hD_nn).mp hd_fl
      have hpair : ((riDescPrimes d).map idx).Pairwise (· ≥ ·) :=
        (Finset.pairwise_sort _ _).map idx (fun {a b} (h : a ≥ b) ↦ (hidx_mono h : idx a ≥ idx b))
      have hlen : ((riDescPrimes d).map idx).length ≤ L := by
        simpa [List.length_map] using length_le_floor_div_log hz₀ hD hd1 hd_le hd_sq hrough
      have hrange : ∀ j ∈ (riDescPrimes d).map idx, 1 ≤ j ∧ j ≤ J := by
        intro j hj
        rw [List.mem_map] at hj
        obtain ⟨p, hp, rfl⟩ := hj
        have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
        exact (hidx_range p).mpr ⟨hrough p hp_pf, hd_lt p hp_pf⟩
      have hEB : ∀ p ∈ riDescPrimes d, E p = B (idx p) := fun p hp ↦ by
        have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
        exact expBoxUpper_eq_bound_idx (hrough p hp_pf) (hd_lt p hp_pf)
      refine ⟨hpair, hlen, hrange, ?_⟩
      intro i hi hmod
      have hi' : i < (riDescPrimes d).length := by simpa [List.length_map] using hi
      have hcond := hup i hi' hmod
      rw [list_map_take_B_eq_E hEB i] at hcond
      simpa [hEB _ (List.getElem_mem hi')] using hcond
    · intro f
      have hfib_eq : ∀ T ∈ U, boxTupleSet ⌊D⌋₊ idx T =
          A_up.filter (fun d ↦ (riDescPrimes d).map idx = T) := by
        intro T hT
        rw [Finset.mem_image] at hT
        obtain ⟨d₀, hd₀, rfl⟩ := hT
        simp only [A_up, Finset.mem_filter, riBoxUpperSet, Finset.mem_Icc] at hd₀
        rcases hd₀ with ⟨⟨_, _, hd₀_lt, hup₀⟩, h₀_rough⟩
        have hEB₀ : ∀ p ∈ riDescPrimes d₀, E p = B (idx p) := fun p hp ↦ by
          have hp_pf : p ∈ d₀.primeFactors := by simpa [riDescPrimes] using hp
          exact expBoxUpper_eq_bound_idx (h₀_rough p hp_pf) (hd₀_lt p hp_pf)
        ext d
        simp only [boxTupleSet, A_up, Finset.mem_filter, riBoxUpperSet, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd1, hd_fl⟩, hd_sq, hd_map⟩
          have h_bounds : ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z := fun p hp ↦ by
            have hmem : idx p ∈ (riDescPrimes d).map idx :=
              List.mem_map.mpr ⟨p, by simpa [riDescPrimes] using hp, rfl⟩
            rw [hd_map, List.mem_map] at hmem
            obtain ⟨q, hq, hidx_eq⟩ := hmem
            have hq_pf : q ∈ d₀.primeFactors := by simpa [riDescPrimes] using hq
            have hq_range := (hidx_range q).mpr ⟨h₀_rough q hq_pf, hd₀_lt q hq_pf⟩
            change 1 ≤ idx q ∧ idx q ≤ J at hq_range
            rw [hidx_eq] at hq_range
            exact (hidx_range p).mp hq_range
          have hEB_d : ∀ p ∈ riDescPrimes d, E p = B (idx p) := fun p hp ↦ by
            have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
            exact expBoxUpper_eq_bound_idx (h_bounds p hp_pf).1 (h_bounds p hp_pf).2
          have hup_d : riBoxUpperList D E (riDescPrimes d) := by
            intro i hi hmod
            have hi₀ : i < (riDescPrimes d₀).length := by
              have hlen_eq : (riDescPrimes d).length = (riDescPrimes d₀).length := by
                have := congr_arg List.length hd_map
                simpa [List.length_map] using this
              omega
            have hcond := hup₀ i hi₀ hmod
            rw [list_map_take_B_eq_E hEB₀ i, ← hd_map, ← list_map_take_B_eq_E hEB_d i] at hcond
            have hget_idx : idx ((riDescPrimes d)[i]'hi) = idx ((riDescPrimes d₀)[i]'hi₀) := by
              have := congr_arg (fun l ↦ l[i]?) hd_map
              simpa [hi, hi₀] using this
            rw [hEB_d _ (List.getElem_mem hi), hget_idx, ← hEB₀ _ (List.getElem_mem hi₀)]
            exact hcond
          refine ⟨⟨⟨⟨hd1, hd_fl⟩, hd_sq, fun p hp ↦ (h_bounds p hp).2, hup_d⟩,
            fun p hp ↦ (h_bounds p hp).1⟩, hd_map⟩
        · rintro ⟨⟨⟨hd_icc, hd_sq, _, _⟩, _⟩, hd_map⟩
          exact ⟨hd_icc, hd_sq, hd_map⟩
      calc ∑ d ∈ A_up, f d
        _ = ∑ T ∈ U, ∑ d ∈ A_up.filter (fun d ↦ (riDescPrimes d).map idx = T), f d :=
              (Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem _ h) f).symm
        _ = ∑ T ∈ U, ∑ d ∈ boxTupleSet ⌊D⌋₊ idx T, f d := by
              refine Finset.sum_congr rfl fun T hT ↦ ?_
              rw [hfib_eq T hT]
  · refine ⟨V, ?_, ?_, ?_⟩
    · refine tupleSet_card_le_pow V J L fun T hT ↦ ?_
      rw [Finset.mem_image] at hT
      obtain ⟨d, hd, rfl⟩ := hT
      simp only [A_lo, Finset.mem_filter, riBoxLowerSet, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨⟨hd1, hd_fl⟩, hd_sq, hd_lt, _⟩, hrough⟩
      have hd_le : (d : ℝ) ≤ D := (Nat.le_floor_iff hD_nn).mp hd_fl
      refine ⟨by simpa [List.length_map] using length_le_floor_div_log hz₀ hD hd1 hd_le hd_sq hrough, ?_⟩
      intro j hj
      rw [List.mem_map] at hj
      obtain ⟨p, hp, rfl⟩ := hj
      have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
      exact ((hidx_range p).mpr ⟨hrough p hp_pf, hd_lt p hp_pf⟩).2
    · intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨d, hd, rfl⟩ := hT
      simp only [A_lo, Finset.mem_filter, riBoxLowerSet, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨⟨hd1, hd_fl⟩, hd_sq, hd_lt, hlo⟩, hrough⟩
      have hd_le : (d : ℝ) ≤ D := (Nat.le_floor_iff hD_nn).mp hd_fl
      have hpair : ((riDescPrimes d).map idx).Pairwise (· ≥ ·) :=
        (Finset.pairwise_sort _ _).map idx (fun {a b} (h : a ≥ b) ↦ (hidx_mono h : idx a ≥ idx b))
      have hlen : ((riDescPrimes d).map idx).length ≤ L := by
        simpa [List.length_map] using length_le_floor_div_log hz₀ hD hd1 hd_le hd_sq hrough
      have hrange : ∀ j ∈ (riDescPrimes d).map idx, 1 ≤ j ∧ j ≤ J := by
        intro j hj
        rw [List.mem_map] at hj
        obtain ⟨p, hp, rfl⟩ := hj
        have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
        exact (hidx_range p).mpr ⟨hrough p hp_pf, hd_lt p hp_pf⟩
      have hEB : ∀ p ∈ riDescPrimes d, E p = B (idx p) := fun p hp ↦ by
        have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
        exact expBoxUpper_eq_bound_idx (hrough p hp_pf) (hd_lt p hp_pf)
      refine ⟨hpair, hlen, hrange, ?_⟩
      intro i hi hmod
      have hi' : i < (riDescPrimes d).length := by simpa [List.length_map] using hi
      have hcond := hlo i hi' hmod
      rw [list_map_take_B_eq_E hEB i] at hcond
      simpa [hEB _ (List.getElem_mem hi')] using hcond
    · intro f
      have hfib_eq : ∀ T ∈ V, boxTupleSet ⌊D⌋₊ idx T =
          A_lo.filter (fun d ↦ (riDescPrimes d).map idx = T) := by
        intro T hT
        rw [Finset.mem_image] at hT
        obtain ⟨d₀, hd₀, rfl⟩ := hT
        simp only [A_lo, Finset.mem_filter, riBoxLowerSet, Finset.mem_Icc] at hd₀
        rcases hd₀ with ⟨⟨_, _, hd₀_lt, hlo₀⟩, h₀_rough⟩
        have hEB₀ : ∀ p ∈ riDescPrimes d₀, E p = B (idx p) := fun p hp ↦ by
          have hp_pf : p ∈ d₀.primeFactors := by simpa [riDescPrimes] using hp
          exact expBoxUpper_eq_bound_idx (h₀_rough p hp_pf) (hd₀_lt p hp_pf)
        ext d
        simp only [boxTupleSet, A_lo, Finset.mem_filter, riBoxLowerSet, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hd1, hd_fl⟩, hd_sq, hd_map⟩
          have h_bounds : ∀ p ∈ d.primeFactors, z₀ ≤ p ∧ p < z := fun p hp ↦ by
            have hmem : idx p ∈ (riDescPrimes d).map idx :=
              List.mem_map.mpr ⟨p, by simpa [riDescPrimes] using hp, rfl⟩
            rw [hd_map, List.mem_map] at hmem
            obtain ⟨q, hq, hidx_eq⟩ := hmem
            have hq_pf : q ∈ d₀.primeFactors := by simpa [riDescPrimes] using hq
            have hq_range := (hidx_range q).mpr ⟨h₀_rough q hq_pf, hd₀_lt q hq_pf⟩
            change 1 ≤ idx q ∧ idx q ≤ J at hq_range
            rw [hidx_eq] at hq_range
            exact (hidx_range p).mp hq_range
          have hEB_d : ∀ p ∈ riDescPrimes d, E p = B (idx p) := fun p hp ↦ by
            have hp_pf : p ∈ d.primeFactors := by simpa [riDescPrimes] using hp
            exact expBoxUpper_eq_bound_idx (h_bounds p hp_pf).1 (h_bounds p hp_pf).2
          have hlo_d : riBoxLowerList D E (riDescPrimes d) := by
            intro i hi hmod
            have hi₀ : i < (riDescPrimes d₀).length := by
              have hlen_eq : (riDescPrimes d).length = (riDescPrimes d₀).length := by
                have := congr_arg List.length hd_map
                simpa [List.length_map] using this
              omega
            have hcond := hlo₀ i hi₀ hmod
            rw [list_map_take_B_eq_E hEB₀ i, ← hd_map, ← list_map_take_B_eq_E hEB_d i] at hcond
            have hget_idx : idx ((riDescPrimes d)[i]'hi) = idx ((riDescPrimes d₀)[i]'hi₀) := by
              have := congr_arg (fun l ↦ l[i]?) hd_map
              simpa [hi, hi₀] using this
            rw [hEB_d _ (List.getElem_mem hi), hget_idx, ← hEB₀ _ (List.getElem_mem hi₀)]
            exact hcond
          refine ⟨⟨⟨⟨hd1, hd_fl⟩, hd_sq, fun p hp ↦ (h_bounds p hp).2, hlo_d⟩,
            fun p hp ↦ (h_bounds p hp).1⟩, hd_map⟩
        · rintro ⟨⟨⟨hd_icc, hd_sq, _, _⟩, _⟩, hd_map⟩
          exact ⟨hd_icc, hd_sq, hd_map⟩
      calc ∑ d ∈ A_lo, f d
        _ = ∑ T ∈ V, ∑ d ∈ A_lo.filter (fun d ↦ (riDescPrimes d).map idx = T), f d :=
              (Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem _ h) f).symm
        _ = ∑ T ∈ V, ∑ d ∈ boxTupleSet ⌊D⌋₊ idx T, f d := by
              refine Finset.sum_congr rfl fun T hT ↦ ?_
              rw [hfib_eq T hT]

/-- **A2_04c1.3 (Exact Dyadic Partition of Any `S ⊆ Finset.Icc 1 N`)**:
Splits any sum over `S ⊆ Finset.Icc 1 N` (`1 ≤ N`) into `Nat.log 2 N + 1` disjoint dyadic blocks
`[2^k, 2 * 2^k)`. -/
theorem sum_subset_Icc_eq_dyadic_blocks {N : ℕ} (hN : 1 ≤ N) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (f : ℕ → ℝ) :
    ∑ m ∈ S, f m =
      ∑ k ∈ Finset.range (Nat.log 2 N + 1),
        ∑ m ∈ S.filter (fun m ↦ 2 ^ k ≤ m ∧ m < 2 * 2 ^ k), f m := by
  have _ := hN
  have hmaps : ∀ m ∈ S, Nat.log 2 m ∈ Finset.range (Nat.log 2 N + 1) := fun m hm ↦ by
    have hm_le : m ≤ N := (Finset.mem_Icc.mp (hS hm)).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm_le))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hm, hlog⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hS hm)).1
    have hiff := Nat.log_eq_iff (m := k) (n := m) (b := 2) (Or.inr ⟨by norm_num, by omega⟩)
    rw [pow_succ'] at hiff
    exact ⟨hm, hiff.mp hlog⟩
  · rintro ⟨hm, hk1, hk2⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hS hm)).1
    have hiff := Nat.log_eq_iff (m := k) (n := m) (b := 2) (Or.inr ⟨by norm_num, by omega⟩)
    rw [pow_succ'] at hiff
    exact ⟨hm, hiff.mpr ⟨hk1, hk2⟩⟩

end Andrica
