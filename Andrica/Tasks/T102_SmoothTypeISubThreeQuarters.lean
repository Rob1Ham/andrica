import Andrica.HyperbolicKusminLandauDivisor
import Andrica.JacksonFejerSawtoothMajorant

/-!
# Task `T102` — Sub-Quarter-Square Single-Piece Kusmin–Landau & Smooth Type-I Extension Past `√X` up to `X^{2/3}`

Isolated Neon proof task (`Andrica/Tasks/T102_SmoothTypeISubThreeQuarters.lean`).
Read `Andrica/KusminLandauAndWeylDiff.lean` (`T90.3`: `norm_sum_e_le_kusmin_landau`),
`Andrica/HyperbolicKusminLandauDivisor.lean` (`T93.1`: `norm_sum_e_div_dyadic_le`), and
`Andrica/JacksonFejerSawtoothMajorant.lean` (`T92.1`: `abs_sum_fract_sub_half_le_trig_sum`) first!

Verified with `0` violations in `research/scratch/wave22_gate0_t102_typeI_two_thirds.py` and
`Explorer W22-1` (`Part 2.1A`):
1. `norm_sum_e_div_dyadic_sub_quarter_sq_le`: Complementary regime `0 < y ≤ D^2 / 4` (`5 ≤ D ≤ B ≤ 2 * D`) to
   `T93.1` (`y ≥ D^2 / 4`): here the discrete derivative `y / (m * (m - 1))` lies strictly inside `(0, 5 / 16] ⊂ (0, 1 / 2)`
   across the **entire** dyadic block with **zero integer crossings**, so `T90.3` applies in one single piece to give
   `‖∑_{d ∈ Ico D B} e(y / d)‖ ≤ 8 * (D^2 / y)`!
2. `norm_sum_e_div_dyadic_all_pos_le`: Unified all-scale (`∀ y > 0`) dyadic hyperbolic exponential-sum inequality
   combining `T102.1` (`y ≤ D^2 / 4`) and `T93.1` (`y ≥ D^2 / 4`).
3. `exists_abs_sum_sawtooth_Ioc_sqrt_le_rpow_eleven_twenty_fourths`: Extends unconditional power-saving smooth Type-I
   sawtooth cancellation strictly **beyond `√X` all the way to `M ≤ X ^ (2 / 3)`** (`exponent 11 / 24 < 1 / 2`)!

Proof Guide:
1. **`norm_sum_e_div_dyadic_sub_quarter_sq_le`**:
   - Handle `B ≤ D` (`Finset.Ico_eq_empty_of_le`, `positivity`). Now assume `D < B ≤ 2 * D` (`5 ≤ D`).
   - Set `N := B - D ≥ 1`. Reflect `Finset.Ico D B` via `j ∈ Finset.Ico 0 N ↦ B - 1 - j`:
     define `h_fn (j : ℕ) : ℝ := y / max 1 ((B - 1 : ℝ) - (j : ℝ))`.
     For `j ∈ Finset.Ico 0 N`, `B - 1 - j ≥ D ≥ 5 ≥ 1`, so `h_fn j = y / ((B - 1 - j : ℕ) : ℝ)` and
     `∑ d ∈ Finset.Ico D B, e (y / d) = ∑ j ∈ Finset.Ico 0 N, e (h_fn j)` (`Finset.sum_bij`).
   - Even at `j = N - 1`, `B - 1 - (j + 1) = D - 1 ≥ 4 ≥ 1`, so for ALL `j ∈ Finset.Ico 0 N`,
     setting `m := B - 1 - j` (`D ≤ m ≤ B - 1 < 2 * D`),
     `h_fn (j + 1) - h_fn j = y / ((m : ℝ) - 1) - y / (m : ℝ) = y / ((m : ℝ) * ((m : ℝ) - 1))`!
   - Set `δ := y / (4 * (D : ℝ) ^ 2)`. Since `0 < y ≤ D^2 / 4`, `0 < δ ≤ 1 / 16 ≤ 1 / 2`!
   - For `j ∈ Finset.Ico 0 N` (`D ≤ m < 2 * D`, `5 ≤ D`):
     * Lower bound: `(m : ℝ) * ((m : ℝ) - 1) ≤ (2 * D) * (2 * D) = 4 * D^2`, so `δ ≤ h_fn (j + 1) - h_fn j`!
     * Upper bound: `4 * (D : ℝ) ≤ 5 * ((D : ℝ) - 1)` (`since 5 ≤ D`), so `(m : ℝ) * (m - 1) ≥ D * (D - 1) ≥ (4 / 5) * D^2`,
       hence `h_fn (j + 1) - h_fn j ≤ (5 / 4) * (y / D^2) ≤ 5 / 16 ≤ 15 / 16 ≤ 1 - δ`!
   - Monotonicity (`i ≤ j < N`): `B - 1 - j ≤ B - 1 - i` (`both ≥ 5`), so `m_j * (m_j - 1) ≤ m_i * (m_i - 1)`,
     giving `h_fn (i + 1) - h_fn i ≤ h_fn (j + 1) - h_fn j`!
   - Apply `norm_sum_e_le_kusmin_landau 0 N h_fn hδ_pos hδ_half` → `≤ 2 / δ = 8 * ((D : ℝ) ^ 2 / y)`!
2. **`norm_sum_e_div_dyadic_all_pos_le`**:
   - `rcases le_or_gt y ((D : ℝ) ^ 2 / 4) with hle | hgt` → apply `T102.1` or `T93.1` (`norm_sum_e_div_dyadic_le`), plus `positivity`!
3. **`exists_abs_sum_sawtooth_Ioc_sqrt_le_rpow_eleven_twenty_fourths`**:
   - Handle `X < 64` (`pigeonhole into constant: |sum| ≤ M ≤ 64 ≤ 64 * X ^ (11 / 24)`!).
   - Now assume `64 ≤ X` (`so Nat.sqrt X ≥ 8`, hence `D₀ := Nat.sqrt X + 1 ≥ 9 ≥ 5` and `(D₀ : ℝ) > Real.sqrt (X : ℝ)`!).
   - Handle `M < D₀` (`Ioc (Nat.sqrt X) M = ∅`). For `D₀ ≤ M` (`with (M : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ)`):
     partition `Finset.Ico D₀ (M + 1)` into dyadic blocks `Ico D' B'` (`D' = 2^k * D₀ ≤ M`, `B' = min (M + 1) (2^(k+1) * D₀) ≤ 2 * D'`,
     at most `Nat.log 2 M + 2 ≤ 2 * (1 + Real.log X)` blocks!).
   - Set `J : ℕ := max 2 (Nat.floor ((X : ℝ) ^ (1 / 4 : ℝ)))`!
     WAIT — CHECK `J ≈ X ^ (1 / 4)` (`EVEN BETTER THAN 5/24`!!):
     With `J = Nat.floor (X ^ (1 / 4))` (`since X ≥ 64 > 16 = 2^4, J ≥ 2`, `(1/2) * X^{1/4} ≤ J ≤ X^{1/4}`!):
     On each nonempty block `Ico D' B'` (`√X < D' ≤ X^{2/3}`):
     Apply `T92.1` (`abs_sum_fract_sub_half_le_trig_sum`) + `T102.2` (`norm_sum_e_div_dyadic_all_pos_le` at `y = h * X > 0`):
     * `200 * (B' - D') / J ≤ 200 * D' / ((1/2) * X^{1/4}) ≤ 400 * X^{2/3 - 1/4} = 400 * X^{5/12} = 400 * X^{10/24}`!
     * Term 1 (`8 * D'^2 / (h * X)` multiplied by `1 / h`, summed over `h ∈ Icc 1 (2 * J)`):
       using `∑_{h=1}^{2J} 1 / h^2 ≤ 2` (`telescoping 1 / h^2 ≤ 1 / (h - 1) - 1 / h` for `h ≥ 2`), gives
       `≤ 16 * D'^2 / X ≤ 16 * X^{4/3 - 1} = 16 * X^{1/3} = 16 * X^{8/24}`!
     * Term 2 (`16 * (h * X / D'^2)` multiplied by `1 / h`, summed over `h ∈ Icc 1 (2 * J)`):
       `= 32 * J * X / D'^2 ≤ 32 * J ≤ 32 * X^{1/4} = 32 * X^{6/24}` (`since D' > √X → X / D'^2 ≤ 1`!)!
     * Term 3 (`400 * √(h * X / D')` multiplied by `1 / h`, summed over `h ∈ Icc 1 (2 * J)`):
       using `∑_{h=1}^{2J} 1 / √h ≤ 2 * √(2 * J) ≤ 4 * X^{1/8}` and `X / D' ≤ √X`, gives
       `≤ 400 * X^{1/4} * 4 * X^{1/8} = 1600 * X^{3/8} = 1600 * X^{9/24}`!
     EVERY SINGLE BLOCK TERM IS AT MOST `O(X^{10/24})`, AND MULTIPLYING BY `≤ 2 * (1 + Real.log X) ≤ 96 * X^{1/24}`
     (`via Real.log (X^{1/24}) ≤ X^{1/24} - 1`) GIVES `≤ C * X^{10/24 + 1/24} = C * X^{11/24}` IN ONE CLEAN SHOT!!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T102.1 (Sub-Quarter-Square Single-Piece Hyperbolic Kusmin–Landau Bound)**:
For `5 ≤ D ≤ B ≤ 2 * D` and `0 < y ≤ D^2 / 4`, the discrete derivative of `y / d` lies in `(0, 5/16] ⊂ (0, 1/2)`
with zero integer crossings, giving `‖∑_{d ∈ Ico D B} e(y / d)‖ ≤ 8 * (D^2 / y)`. -/
theorem norm_sum_e_div_dyadic_sub_quarter_sq_le {D B : ℕ} {y : ℝ}
    (hD : 5 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hy0 : 0 < y) (hy : y ≤ (D : ℝ) ^ 2 / 4) :
    ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))‖ ≤
      8 * ((D : ℝ) ^ 2 / y) := by
  let _ := hDB
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  by_cases hBD : B ≤ D
  · rw [Finset.Ico_eq_empty_of_le hBD, Finset.sum_empty, norm_zero]
    positivity
  · have hDB_lt : D < B := Nat.lt_of_not_le hBD
    set N : ℕ := B - D
    have hN_pos : 1 ≤ N := by omega
    let m : ℕ → ℝ := fun j ↦ max 1 ((B - 1 : ℝ) - (j : ℝ))
    let h_fn : ℕ → ℝ := fun j ↦ y / m j
    have hm_eq : ∀ j : ℕ, j ≤ N → m j = (B - 1 : ℝ) - (j : ℝ) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      have hB_eq : (B : ℝ) = (D : ℝ) + (N : ℝ) := by exact_mod_cast (by omega : B = D + N)
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      exact max_eq_right (by linarith)
    have hsum_refl :
        (∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))) =
          ∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h_fn j) := by
      refine Finset.sum_nbij' (fun d ↦ B - 1 - d) (fun j ↦ B - 1 - j) ?_ ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro d hd; rw [Finset.mem_Ico] at hd; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; omega
      · intro d hd
        rw [Finset.mem_Ico] at hd
        have hj_le : B - 1 - d ≤ N := by omega
        have hm_val : m (B - 1 - d) = (d : ℝ) := by
          rw [hm_eq (B - 1 - d) hj_le]
          have hcast : ((B - 1 - d : ℕ) : ℝ) = (B : ℝ) - 1 - (d : ℝ) := by
            have hle1 : d ≤ B - 1 := by omega
            have hle2 : 1 ≤ B := by omega
            rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_one]
          linarith
        dsimp [h_fn]
        rw [hm_val]
    have hm_ge : ∀ j : ℕ, j < N → (D : ℝ) ≤ m j := by
      intro j hj
      rw [hm_eq j hj.le]
      have hB_eq : (B : ℝ) = (D : ℝ) + (N : ℝ) := by exact_mod_cast (by omega : B = D + N)
      have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
      linarith
    have hm_lt : ∀ j : ℕ, j < N → m j < 2 * (D : ℝ) := by
      intro j hj
      rw [hm_eq j hj.le]
      have hB2R : (B : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hB2
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hm_succ : ∀ j : ℕ, j < N → m (j + 1) = m j - 1 := by
      intro j hj
      rw [hm_eq (j + 1) hj, hm_eq j hj.le]
      push_cast
      ring
    have hΔ_eq : ∀ j : ℕ, j < N → h_fn (j + 1) - h_fn j = y / (m j * (m j - 1)) := by
      intro j hj
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hm5 : 5 ≤ m j := by linarith [hm_ge j hj]
      dsimp [h_fn]
      rw [hm_succ j hj]
      have hm0 : m j ≠ 0 := by linarith
      have hm_sub0 : m j - 1 ≠ 0 := by linarith
      field_simp [hm0, hm_sub0]
      ring
    set δ : ℝ := y / (4 * (D : ℝ) ^ 2)
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hδ_inv : 2 / δ = 8 * ((D : ℝ) ^ 2 / y) := by
      dsimp [δ]
      field_simp [hy0.ne', hD_pos.ne']
      ring
    have hmem : ∀ j ∈ Finset.Ico 0 N,
        δ ≤ h_fn (j + 1) - h_fn j ∧ h_fn (j + 1) - h_fn j ≤ 1 - δ := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjN : j < N := hj.2
      rw [hΔ_eq j hjN]
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hmD : (D : ℝ) ≤ m j := hm_ge j hjN
      have hm2D : m j < 2 * (D : ℝ) := hm_lt j hjN
      have hm5 : 5 ≤ m j := by linarith
      have hprod_pos : 0 < m j * (m j - 1) := by nlinarith
      have hprod_ub : m j * (m j - 1) ≤ 4 * (D : ℝ) ^ 2 := by
        have h1 : m j ≤ 2 * (D : ℝ) := hm2D.le
        have h2 : m j - 1 ≤ 2 * (D : ℝ) := by linarith
        have h3 : 0 ≤ m j - 1 := by linarith
        nlinarith
      have hprod_lb : (4 / 5 : ℝ) * (D : ℝ) ^ 2 ≤ m j * (m j - 1) := by
        have hD1 : (4 / 5 : ℝ) * (D : ℝ) ≤ (D : ℝ) - 1 := by linarith
        have hsub : (4 / 5 : ℝ) * (D : ℝ) ≤ m j - 1 := by linarith
        nlinarith
      refine ⟨?_, ?_⟩
      · dsimp [δ]
        exact div_le_div_of_nonneg_left hy0.le hprod_pos hprod_ub
      · have hle_5_16 : y / (m j * (m j - 1)) ≤ 5 / 16 := by
          calc y / (m j * (m j - 1))
              ≤ y / ((4 / 5 : ℝ) * (D : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left hy0.le (by positivity) hprod_lb
            _ ≤ ((D : ℝ) ^ 2 / 4) / ((4 / 5 : ℝ) * (D : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right hy (by positivity)
            _ = 5 / 16 := by
                field_simp [hD_pos.ne']
                ring
        have hδ_16 : δ ≤ 1 / 16 := by
          dsimp [δ]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
    have hmono : ∀ j ∈ Finset.Ico 0 (N - 1),
        h_fn (j + 1) - h_fn j ≤ h_fn (j + 2) - h_fn (j + 1) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1N : j + 1 < N := by omega
      have hjN : j < N := by omega
      rw [hΔ_eq j hjN, hΔ_eq (j + 1) hj1N, hm_succ j hjN]
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hm_ge_D1 : (D : ℝ) + 1 ≤ m j := by
        have := hm_ge (j + 1) hj1N
        rw [hm_succ j hjN] at this
        linarith
      have hpos1 : 0 < (m j - 1) * (m j - 1 - 1) := by nlinarith
      have hle_prod : (m j - 1) * (m j - 1 - 1) ≤ m j * (m j - 1) := by nlinarith
      exact div_le_div_of_nonneg_left hy0.le hpos1 hle_prod
    rw [hsum_refl, ← hδ_inv]
    exact norm_sum_e_le_kusmin_landau 0 N h_fn hδ0 hδ1 hmem hmono

/-- **T102.2 (Unified All-Scale Dyadic Hyperbolic Exponential-Sum Bound)**:
Combines `norm_sum_e_div_dyadic_sub_quarter_sq_le` (`y ≤ D^2 / 4`) and `norm_sum_e_div_dyadic_le` (`y ≥ D^2 / 4`)
to hold unconditionally for every `y > 0` and `5 ≤ D ≤ B ≤ 2 * D`. -/
theorem norm_sum_e_div_dyadic_all_pos_le {D B : ℕ} {y : ℝ}
    (hD : 5 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D) (hy0 : 0 < y) :
    ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))‖ ≤
      8 * ((D : ℝ) ^ 2 / y) + 16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  rcases le_or_gt y ((D : ℝ) ^ 2 / 4) with hle | hgt
  · have h1 := norm_sum_e_div_dyadic_sub_quarter_sq_le hD hDB hB2 hy0 hle
    have h2 : 0 ≤ 16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ)) := by positivity
    linarith
  · have h1 := norm_sum_e_div_dyadic_le (by omega : 1 ≤ D) hDB hB2 hgt.le
    have h2 : 0 ≤ 8 * ((D : ℝ) ^ 2 / y) := by positivity
    linarith

private lemma sum_inv_sq_le (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ∑ h ∈ Finset.Icc 1 n, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hk_pos.ne']
          ring
        rw [hdiff]
        refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hk_pos hk1_pos) ?_
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle hk1_pos.le
      linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith [hbound N hN, show (0 : ℝ) < 1 / (N : ℝ) by positivity]

private lemma sum_inv_sqrt_le_t102 (K : ℕ) :
    ∑ h ∈ Finset.Icc 1 K, (1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
    set a : ℝ := Real.sqrt (K : ℝ)
    set b : ℝ := Real.sqrt ((K + 1 : ℕ) : ℝ)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K)
    have hsq_diff : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hstep : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb_pos]
      have h1 : (b + a) * (b - a) = 1 := by linear_combination hsq_diff
      have h2 : (b + a) * (b - a) ≤ (2 * b) * (b - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hab)
      linarith
    linarith

private lemma sum_Ico_dyadic_prefix_t102 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top) (g : ℕ → ℝ) (k : ℕ) :
    ∑ d ∈ Finset.Ico D₀ (min B_top (2 ^ k * D₀)), g d =
      ∑ m ∈ Finset.range k,
        ∑ d ∈ Finset.Ico (min B_top (2 ^ m * D₀)) (min B_top (2 ^ (m + 1) * D₀)), g d := by
  induction k with
  | zero =>
    simp [min_eq_right hDB]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : D₀ ≤ min B_top (2 ^ k * D₀) := by
      refine le_min hDB ?_
      exact Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) k)
    have h2 : min B_top (2 ^ k * D₀) ≤ min B_top (2 ^ (k + 1) * D₀) := by
      refine min_le_min_left B_top ?_
      exact Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    exact (Finset.sum_Ico_consecutive g h1 h2).symm

private lemma abs_sum_sawtooth_dyadic_block_rpow_le {X D B : ℕ}
    (hX : 64 ≤ X) (hD5 : 5 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hsqrt_lt_D : Real.sqrt (X : ℝ) < (D : ℝ))
    (hD_le_X23 : (D : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ)) :
    |∑ d ∈ Finset.Ico D B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      1978000 * (X : ℝ) ^ (5 / 12 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hX14_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
    have h2_eq : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2_eq]
    exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
  set J : ℕ := max 2 (Nat.floor ((X : ℝ) ^ (1 / 4 : ℝ)))
  have hJ2 : 2 ≤ J := le_max_left 2 _
  have hJ_eq : J = Nat.floor ((X : ℝ) ^ (1 / 4 : ℝ)) :=
    max_eq_right (Nat.le_floor hX14_ge2)
  have hJ_le_X14 : (J : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hJ_eq]
    exact Nat.floor_le (by positivity)
  have hX14_le_2J : (X : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (J : ℝ) := by
    have hlt : (X : ℝ) ^ (1 / 4 : ℝ) < (J : ℝ) + 1 := by
      rw [hJ_eq]
      exact_mod_cast Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
    linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hsaw := abs_sum_fract_sub_half_le_trig_sum (Finset.Ico D B)
    (fun d ↦ (X : ℝ) / (d : ℝ)) hJ2
  have hterm_card : 200 * (((Finset.Ico D B).card : ℝ) / (J : ℝ)) ≤
      400 * (X : ℝ) ^ (5 / 12 : ℝ) := by
    have hcard_le : ((Finset.Ico D B).card : ℝ) ≤ (D : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : B - D ≤ D)
    have hD_div_J : (D : ℝ) / (J : ℝ) ≤ 2 * (X : ℝ) ^ (5 / 12 : ℝ) := by
      calc (D : ℝ) / (J : ℝ)
          ≤ (X : ℝ) ^ (2 / 3 : ℝ) / ((X : ℝ) ^ (1 / 4 : ℝ) / 2) := by
            refine div_le_div₀ (by positivity) hD_le_X23 (by positivity) (by linarith)
        _ = 2 * ((X : ℝ) ^ (2 / 3 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 2 * (X : ℝ) ^ (5 / 12 : ℝ) := by
            have hadd : (X : ℝ) ^ (2 / 3 : ℝ) = (X : ℝ) ^ (5 / 12 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hX_pos]
              norm_num
            have hne : (X : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
            rw [hadd, mul_div_cancel_right₀ _ hne]
    have hdiv_le : ((Finset.Ico D B).card : ℝ) / (J : ℝ) ≤ (D : ℝ) / (J : ℝ) :=
      div_le_div_of_nonneg_right hcard_le hJ_pos.le
    linarith
  have hX_div_D2_le1 : (X : ℝ) / (D : ℝ) ^ 2 ≤ 1 := by
    have hX_lt_D2 : (X : ℝ) < (D : ℝ) ^ 2 := by
      have h1 : Real.sqrt (X : ℝ) ^ 2 < (D : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt_D (Real.sqrt_nonneg _) (by norm_num)
      rwa [Real.sq_sqrt hX_pos.le] at h1
    exact (div_le_one (by positivity)).mpr hX_lt_D2.le
  have hD2_div_X_le : (D : ℝ) ^ 2 / (X : ℝ) ≤ (X : ℝ) ^ (5 / 12 : ℝ) := by
    have hD2_le : (D : ℝ) ^ 2 ≤ ((X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hD_pos.le hD_le_X23 2
    have hrhs : ((X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      calc (X : ℝ) ^ ((2 / 3 : ℝ) * (2 : ℕ))
          = (X : ℝ) ^ ((1 / 3 : ℝ) + 1) := by norm_num
        _ = (X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) := Real.rpow_add_one hX_pos.ne' (1 / 3)
    rw [hrhs] at hD2_le
    have hdiv : (D : ℝ) ^ 2 / (X : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hX_pos]
      exact hD2_le
    exact hdiv.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have hX_div_D_le : Real.sqrt ((X : ℝ) / (D : ℝ)) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (X : ℝ) / (D : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [div_le_iff₀ hD_pos]
      have hmul : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) * (D : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_lt_D.le (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hX_pos.le] at hmul
    have h2 : Real.sqrt ((X : ℝ) / (D : ℝ)) ≤ Real.sqrt (Real.sqrt (X : ℝ)) :=
      Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (Real.sqrt (X : ℝ)) = (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
      norm_num
    linarith
  have hterm_h : ∀ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (d : ℝ)))‖ ≤
        8 * ((D : ℝ) ^ 2 / (X : ℝ)) * (1 / (h : ℝ) ^ 2) +
          16 * ((X : ℝ) / (D : ℝ) ^ 2) +
            400 * Real.sqrt ((X : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hy_pos : 0 < (h : ℝ) * (X : ℝ) := mul_pos hh_pos hX_pos
    have hcongr :
        (∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (d : ℝ)))) =
          ∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (d : ℝ)) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring_nf
    rw [hcongr]
    have hdy := norm_sum_e_div_dyadic_all_pos_le hD5 hDB hB2 hy_pos
    have hmul := mul_le_mul_of_nonneg_left hdy (by positivity : 0 ≤ 1 / (h : ℝ))
    have hsqrt_split : Real.sqrt (((h : ℝ) * (X : ℝ)) / (D : ℝ)) =
        Real.sqrt (h : ℝ) * Real.sqrt ((X : ℝ) / (D : ℝ)) := by
      rw [mul_div_assoc, Real.sqrt_mul hh_pos.le]
    have hrhs_eq :
        (1 / (h : ℝ)) * (8 * ((D : ℝ) ^ 2 / ((h : ℝ) * (X : ℝ))) +
            16 * (((h : ℝ) * (X : ℝ)) / (D : ℝ) ^ 2) +
              400 * Real.sqrt (((h : ℝ) * (X : ℝ)) / (D : ℝ))) =
          8 * ((D : ℝ) ^ 2 / (X : ℝ)) * (1 / (h : ℝ) ^ 2) +
            16 * ((X : ℝ) / (D : ℝ) ^ 2) +
              400 * Real.sqrt ((X : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
      rw [hsqrt_split]
      have hsqrt_h_sq : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) :=
        Real.mul_self_sqrt hh_pos.le
      have hsqrt_h_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
      field_simp [hh_pos.ne', hX_pos.ne', hD_pos.ne', hsqrt_h_pos.ne']
      calc Real.sqrt (h : ℝ) * (8 * (D : ℝ) ^ 4 + (h : ℝ) ^ 2 * (X : ℝ) ^ 2 * 16 +
              (h : ℝ) * (D : ℝ) ^ 2 * (X : ℝ) * 400 * Real.sqrt (h : ℝ) *
                Real.sqrt ((X : ℝ) / (D : ℝ)))
          = (8 * (D : ℝ) ^ 4 + (h : ℝ) ^ 2 * (X : ℝ) ^ 2 * 16) * Real.sqrt (h : ℝ) +
              (h : ℝ) * (D : ℝ) ^ 2 * (X : ℝ) * 400 * (Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ)) *
                Real.sqrt ((X : ℝ) / (D : ℝ)) := by ring
        _ = (8 * (D : ℝ) ^ 4 + (h : ℝ) ^ 2 * (X : ℝ) ^ 2 * 16) * Real.sqrt (h : ℝ) +
              (h : ℝ) ^ 2 * (D : ℝ) ^ 2 * (X : ℝ) * 400 * Real.sqrt ((X : ℝ) / (D : ℝ)) := by
            rw [hsqrt_h_sq]; ring
    linarith [hmul, hrhs_eq]
  have hsum1 :
      ∑ h ∈ Finset.Icc 1 (2 * J), 8 * ((D : ℝ) ^ 2 / (X : ℝ)) * (1 / (h : ℝ) ^ 2) ≤
        16 * (X : ℝ) ^ (5 / 12 : ℝ) := by
    rw [← Finset.mul_sum]
    calc 8 * ((D : ℝ) ^ 2 / (X : ℝ)) * ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ) ^ 2)
        ≤ 8 * ((D : ℝ) ^ 2 / (X : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le (2 * J)) (by positivity)
      _ = 16 * ((D : ℝ) ^ 2 / (X : ℝ)) := by ring
      _ ≤ 16 * (X : ℝ) ^ (5 / 12 : ℝ) := by linarith
  have hsum2 :
      ∑ _h ∈ Finset.Icc 1 (2 * J), 16 * ((X : ℝ) / (D : ℝ) ^ 2) ≤
        32 * (X : ℝ) ^ (5 / 12 : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard_eq : 2 * J + 1 - 1 = 2 * J := by omega
    rw [hcard_eq, Nat.cast_mul, Nat.cast_ofNat]
    have hJ_le_512 : (J : ℝ) ≤ (X : ℝ) ^ (5 / 12 : ℝ) :=
      hJ_le_X14.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
    calc 2 * (J : ℝ) * (16 * ((X : ℝ) / (D : ℝ) ^ 2))
        ≤ 2 * (J : ℝ) * (16 * 1) := by gcongr
      _ = 32 * (J : ℝ) := by ring
      _ ≤ 32 * (X : ℝ) ^ (5 / 12 : ℝ) := by linarith
  have hsum3 :
      ∑ h ∈ Finset.Icc 1 (2 * J),
          400 * Real.sqrt ((X : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) ≤
        1600 * (X : ℝ) ^ (5 / 12 : ℝ) := by
    rw [← Finset.mul_sum]
    have hinv_bd : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ)) ≤
        4 * (X : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := sum_inv_sqrt_le_t102 (2 * J)
      have h2 : Real.sqrt ((2 * J : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ) ^ (1 / 4 : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        push_cast
        linarith
      have h3 : Real.sqrt (2 * (X : ℝ) ^ (1 / 4 : ℝ)) =
          Real.sqrt 2 * (X : ℝ) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
        norm_num
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        have hsq : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ))
          ≤ 2 * Real.sqrt ((2 * J : ℕ) : ℝ) := h1
        _ ≤ 2 * (Real.sqrt 2 * (X : ℝ) ^ (1 / 8 : ℝ)) := by linarith
        _ ≤ 2 * (2 * (X : ℝ) ^ (1 / 8 : ℝ)) := by
            gcongr
        _ = 4 * (X : ℝ) ^ (1 / 8 : ℝ) := by ring
    have hprod_le : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) ^ (5 / 12 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
      norm_num
    calc 400 * Real.sqrt ((X : ℝ) / (D : ℝ)) *
            ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ))
        ≤ 400 * (X : ℝ) ^ (1 / 4 : ℝ) * (4 * (X : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul (by linarith) hinv_bd
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 1600 * ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ 1600 * (X : ℝ) ^ (5 / 12 : ℝ) := by linarith
  have hsum_tot :
      ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (d : ℝ)))‖ ≤
        1648 * (X : ℝ) ^ (5 / 12 : ℝ) := by
    calc ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (d : ℝ)))‖
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
            (8 * ((D : ℝ) ^ 2 / (X : ℝ)) * (1 / (h : ℝ) ^ 2) +
              16 * ((X : ℝ) / (D : ℝ) ^ 2) +
                400 * Real.sqrt ((X : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ))) :=
          Finset.sum_le_sum hterm_h
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), 8 * ((D : ℝ) ^ 2 / (X : ℝ)) * (1 / (h : ℝ) ^ 2)) +
            (∑ _h ∈ Finset.Icc 1 (2 * J), 16 * ((X : ℝ) / (D : ℝ) ^ 2)) +
              (∑ h ∈ Finset.Icc 1 (2 * J),
                400 * Real.sqrt ((X : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 16 * (X : ℝ) ^ (5 / 12 : ℝ) + 32 * (X : ℝ) ^ (5 / 12 : ℝ) +
            1600 * (X : ℝ) ^ (5 / 12 : ℝ) :=
          add_le_add (add_le_add hsum1 hsum2) hsum3
      _ = 1648 * (X : ℝ) ^ (5 / 12 : ℝ) := by ring
  linarith

/-- **T102.3 (Unconditional Smooth Type-I Discrepancy Bound Past `√X` up to `X ^ (2 / 3)`)**:
There exists `C > 0` such that for all `X ≥ 1` and `M : ℕ` with `(M : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ)`,
`|∑_{d ∈ Ioc ⌊√X⌋ M} (Int.fract (X / d) - 1 / 2)| ≤ C * X ^ (11 / 24)`. -/
theorem exists_abs_sum_sawtooth_Ioc_sqrt_le_rpow_eleven_twenty_fourths :
    ∃ C : ℝ, 0 < C ∧ ∀ (X M : ℕ), 1 ≤ X → (M : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) →
      |∑ d ∈ Finset.Ioc (Nat.sqrt X) M, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        C * (X : ℝ) ^ (11 / 24 : ℝ) := by
  refine ⟨94944000, by norm_num, fun X M hX hM_le ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX11_ge1 : 1 ≤ (X : ℝ) ^ (11 / 24 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
  have hM_le_X : M ≤ X := by
    have h1 : (M : ℝ) ≤ (X : ℝ) :=
      hM_le.trans ((Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast h1
  by_cases hX64 : X < 64
  · have hterm_bd : ∀ d ∈ Finset.Ioc (Nat.sqrt X) M,
        |Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2| ≤ 1 / 2 := by
      intro d _
      have h0 : 0 ≤ Int.fract ((X : ℝ) / (d : ℝ)) := Int.fract_nonneg _
      have h1 : Int.fract ((X : ℝ) / (d : ℝ)) < 1 := Int.fract_lt_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |∑ d ∈ Finset.Ioc (Nat.sqrt X) M, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
        ≤ ∑ d ∈ Finset.Ioc (Nat.sqrt X) M, |Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Ioc (Nat.sqrt X) M, (1 / 2 : ℝ) := Finset.sum_le_sum hterm_bd
      _ = ((Finset.Ioc (Nat.sqrt X) M).card : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M - Nat.sqrt X : ℕ) : ℝ) * (1 / 2) := by rw [Nat.card_Ioc]
      _ ≤ 64 := by
          have h1 : ((M - Nat.sqrt X : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (by omega : M - Nat.sqrt X ≤ 64)
          linarith
      _ ≤ 94944000 * (X : ℝ) ^ (11 / 24 : ℝ) := by linarith
  · have hX64' : 64 ≤ X := by omega
    set D₀ : ℕ := Nat.sqrt X + 1
    have hD₀_ge9 : 9 ≤ D₀ := by
      have h8 : 8 ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by omega)
      omega
    have hsqrt_lt_D₀ : Real.sqrt (X : ℝ) < (D₀ : ℝ) := by
      have hnat : X < D₀ ^ 2 := by
        dsimp [D₀]
        simpa [sq] using Nat.lt_succ_sqrt X
      have hreal : (X : ℝ) < (D₀ : ℝ) ^ 2 := by exact_mod_cast hnat
      have hsq : Real.sqrt (X : ℝ) < Real.sqrt ((D₀ : ℝ) ^ 2) := Real.sqrt_lt_sqrt hX_pos.le hreal
      rwa [Real.sqrt_sq (Nat.cast_nonneg D₀)] at hsq
    have hIoc_eq : Finset.Ioc (Nat.sqrt X) M = Finset.Ico D₀ (M + 1) := by
      ext d
      rw [Finset.mem_Ioc, Finset.mem_Ico]
      dsimp [D₀]
      omega
    rw [hIoc_eq]
    by_cases hM_lt_D₀ : M < D₀
    · have h0 : Finset.Ico D₀ (M + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [h0, Finset.sum_empty, abs_zero]
      positivity
    · have hD₀_le_M : D₀ ≤ M := by omega
      set q : ℕ := M / D₀
      have hq_pos : 1 ≤ q := Nat.div_pos hD₀_le_M (by omega)
      set k : ℕ := Nat.log 2 q
      set K : ℕ := k + 1
      have h2k_le_q : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega : q ≠ 0)
      have hq_lt_2K : q < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) q
      have h2kD₀_le_M : 2 ^ k * D₀ ≤ M := by
        calc 2 ^ k * D₀ ≤ q * D₀ := Nat.mul_le_mul_right D₀ h2k_le_q
          _ ≤ M := Nat.div_mul_le_self M D₀
      have hM1_le_2KD₀ : M + 1 ≤ 2 ^ K * D₀ := by
        have h1 : M < (q + 1) * D₀ := by
          have hdm := Nat.div_add_mod M D₀
          have hmod := Nat.mod_lt M (by omega : 0 < D₀)
          rw [show M / D₀ = q from rfl] at hdm
          nlinarith
        have h2 : (q + 1) * D₀ ≤ 2 ^ K * D₀ := Nat.mul_le_mul_right D₀ hq_lt_2K
        omega
      have hdyadic := sum_Ico_dyadic_prefix_t102 D₀ (M + 1) (by omega)
        (fun d ↦ Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) K
      rw [min_eq_left hM1_le_2KD₀] at hdyadic
      have hK_le : (K : ℝ) ≤ 48 * (X : ℝ) ^ (1 / 24 : ℝ) := by
        set r : ℕ := k / 24
        have hk_le : k ≤ 24 * r + 23 := by omega
        have h2r_le : (2 ^ r : ℝ) ≤ (X : ℝ) ^ (1 / 24 : ℝ) := by
          have hnat : (2 ^ r) ^ 24 ≤ X := by
            calc (2 ^ r) ^ 24 = 2 ^ (24 * r) := by rw [← pow_mul, mul_comm]
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ ≤ q := h2k_le_q
              _ ≤ M := Nat.div_le_self M D₀
              _ ≤ X := hM_le_X
          have hreal : ((2 : ℝ) ^ r) ^ ((24 : ℕ) : ℝ) ≤ (X : ℝ) := by
            rw [Real.rpow_natCast]
            exact_mod_cast hnat
          have hrpow : (2 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ (((24 : ℕ) : ℝ) * (1 / 24 : ℝ)) := by
            rw [show ((24 : ℕ) : ℝ) * (1 / 24 : ℝ) = 1 by norm_num, Real.rpow_one]
          rw [hrpow, Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hreal (by norm_num)
        have hr_le_2r : (r : ℝ) ≤ (2 ^ r : ℝ) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        have hX124_ge1 : 1 ≤ (X : ℝ) ^ (1 / 24 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
        have hK_R : (K : ℝ) ≤ 24 * (r : ℝ) + 24 := by
          exact_mod_cast (by omega : K ≤ 24 * r + 24)
        linarith
      have hblk_bd : ∀ m ∈ Finset.range K,
          |∑ d ∈ Finset.Ico (min (M + 1) (2 ^ m * D₀)) (min (M + 1) (2 ^ (m + 1) * D₀)),
              (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
            1978000 * (X : ℝ) ^ (5 / 12 : ℝ) := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hm_le_k : m ≤ k := by omega
        have hDm_le_M : 2 ^ m * D₀ ≤ M := by
          calc 2 ^ m * D₀ ≤ 2 ^ k * D₀ :=
                Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) hm_le_k)
            _ ≤ M := h2kD₀_le_M
        rw [min_eq_right (by omega : 2 ^ m * D₀ ≤ M + 1)]
        set D := 2 ^ m * D₀
        set B := min (M + 1) (2 ^ (m + 1) * D₀)
        have hD5 : 5 ≤ D := by
          dsimp [D]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          nlinarith
        have hDB : D ≤ B := by
          refine le_min (by omega) ?_
          exact Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
        have hB2 : B ≤ 2 * D := by
          refine (min_le_right _ _).trans_eq ?_
          dsimp [D]
          ring
        have hD₀_le_D : (D₀ : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast (Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) m) : D₀ ≤ D)
        have hsqrt_lt_D : Real.sqrt (X : ℝ) < (D : ℝ) := lt_of_lt_of_le hsqrt_lt_D₀ hD₀_le_D
        have hD_le_X23 : (D : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) :=
          (Nat.cast_le.mpr hDm_le_M).trans hM_le
        exact abs_sum_sawtooth_dyadic_block_rpow_le hX64' hD5 hDB hB2 hsqrt_lt_D hD_le_X23
      calc |∑ d ∈ Finset.Ico D₀ (M + 1), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
          = |∑ m ∈ Finset.range K,
                ∑ d ∈ Finset.Ico (min (M + 1) (2 ^ m * D₀)) (min (M + 1) (2 ^ (m + 1) * D₀)),
                  (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| := by rw [hdyadic]
        _ ≤ ∑ m ∈ Finset.range K,
              |∑ d ∈ Finset.Ico (min (M + 1) (2 ^ m * D₀)) (min (M + 1) (2 ^ (m + 1) * D₀)),
                  (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.range K, (1978000 * (X : ℝ) ^ (5 / 12 : ℝ)) :=
            Finset.sum_le_sum hblk_bd
        _ = (K : ℝ) * (1978000 * (X : ℝ) ^ (5 / 12 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (48 * (X : ℝ) ^ (1 / 24 : ℝ)) * (1978000 * (X : ℝ) ^ (5 / 12 : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 94944000 * ((X : ℝ) ^ (1 / 24 : ℝ) * (X : ℝ) ^ (5 / 12 : ℝ)) := by ring
        _ = 94944000 * (X : ℝ) ^ (11 / 24 : ℝ) := by
            rw [← Real.rpow_add hX_pos]
            norm_num

end Andrica
