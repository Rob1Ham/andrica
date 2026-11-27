import Andrica.HyperbolicKusminLandauDivisor
import Mathlib.Algebra.Order.Chebyshev

/-!
# Task `T98` — Type-I Monotone-Weight & Type-II Subinterval-Dispersion Hyperbolic Exponential Sums

Isolated Neon proof task (`Andrica/Tasks/T98_BilinearHyperbolicExpSum.lean`).
Read `Andrica/HyperbolicKusminLandauDivisor.lean` (`T93.1`: `norm_sum_e_div_dyadic_le`),
`Andrica/Vendor/ExpAdditive.lean` (`e`, `e_add`, `norm_e`, `conj_e`), and
`Andrica/Tasks/T96_ExplicitDivisorSevenSixteenths.lean` (lines `148–380` for complex norm-square expansion idioms) first!

Establishes the Type-I and Type-II hyperbolic exponential-sum engines built directly on top of `T93.1`
(`norm_sum_e_div_dyadic_le`, requiring ZERO Perron/Fourier variable separation!):
1. `norm_sum_mul_mono_le`: Discrete Abel partial summation on `Finset.Ico A B` for monotone nonnegative weights.
2. `norm_sum_typeI_hyperbolic_le`: Type-I hyperbolic exponential-sum bound with monotone nonnegative weight `w`.
3. `norm_sum_typeII_hyperbolic_sq_le`: Subinterval-dispersion Cauchy–Schwarz + `T93.1` bilinear hyperbolic
   exponential-sum bound over coupled hyperbolic regions `K₁ < m * r ≤ K₂`!

Proof Guide:
1. **`norm_sum_mul_mono_le`**:
   - Handle `B ≤ A` (`Finset.Ico_eq_empty_of_le`, `positivity`).
   - For `A < B`, write `B = A + N` with `1 ≤ N` (`or induct on k = B - A`!).
     Even cleaner: prove by induction on `k : ℕ` (`with B = A + k`) that for `k ≥ 1`, let `S (j : ℕ) : ℂ := ∑ n ∈ Finset.Ico A (A + j), u n`:
     `∑ n ∈ Finset.Ico A (A + k), (w n : ℂ) * u n = (w (A + k - 1) : ℂ) * S k - ∑ j ∈ Finset.Ico 1 k, ((w (A + j) - w (A + j - 1) : ℝ) : ℂ) * S j`!
     (Check `k = 1`: `w A * u A = w A * S 1 - 0`; step `k → k + 1`: `S (k + 1) - S k = u (A + k)`, `ring`!)
   - Take norms: since `‖S j‖ ≤ M_u` for all `j ∈ Icc 0 k` and `0 ≤ w (A + j) - w (A + j - 1)`,
     `‖LHS‖ ≤ w (A + k - 1) * M_u + (∑ j ∈ Ico 1 k, (w (A + j) - w (A + j - 1))) * M_u = (2 * w (A + k - 1) - w A) * M_u ≤ 2 * w B * M_u`
     (using `Finset.sum_Ico_eq_sub` / telescoping, `0 ≤ w A` since `A ∈ Ico A B`, and `w (A + k - 1) ≤ w B`!).
2. **`norm_sum_typeI_hyperbolic_le`**:
   - Apply `norm_sum_mul_mono_le` with `A := D`, `B := B`, `M_u := 16 * (y / (D : ℝ)^2) + 400 * Real.sqrt (y / (D : ℝ))`.
   - For each `B' ∈ Icc D B`: if `B' = D`, `Ico D D = ∅` (`norm = 0 ≤ M_u`); if `D < B' ≤ B ≤ 2 * D`, apply `norm_sum_e_div_dyadic_le` (`T93.1`)!
3. **`norm_sum_typeII_hyperbolic_sq_le`**:
   - Partition `Finset.Ico R₁ R₂` into `B_cnt := (R₂ - R₁ + Q - 1) / Q` sub-blocks
     `I_blk (j : ℕ) := Finset.Ico (min R₂ (R₁ + j * Q)) (min R₂ (R₁ + (j + 1) * Q))` for `j ∈ Finset.range B_cnt`
     (check `(R₂ - R₁) ≤ B_cnt * Q` by `Nat.div_mul_cancel` / `Nat.mul_div_le` + `omega`, and since `1 ≤ Q ≤ R₂ - R₁`,
     `1 ≤ B_cnt` and `(B_cnt : ℝ) ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)`!).
   - Swap `∑ m ∈ Ico M₁ M₂` and `∑ j ∈ range B_cnt`: write the full sum as
     `∑ jm ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, (α jm.2 : ℂ) * Z jm.1 jm.2` where
     `Z j m := ∑ r ∈ (I_blk j).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂), (β r : ℂ) * e (y / (m * r))`.
   - Apply Cauchy–Schwarz (`norm_sum_le` + `Finset.sum_mul_sq_le_sq_mul_sq` on `range B_cnt ×ˢ Ico M₁ M₂`):
     `‖∑‖^2 ≤ (B_cnt * ∑ m ∈ Ico M₁ M₂, α m ^ 2) * ∑ j ∈ range B_cnt, ∑ m ∈ Ico M₁ M₂, ‖Z j m‖^2`!
   - For each fixed `j ∈ range B_cnt`, expand `∑ m ∈ Ico M₁ M₂, ‖Z j m‖^2` using `‖z‖^2 = (z * star z).re` (`Complex.mul_conj'`):
     `= ∑ r₁ ∈ I_blk j, ∑ r₂ ∈ I_blk j, β r₁ * β r₂ * (∑ m ∈ M_int r₁ r₂, e (y / (m * r₁) - y / (m * r₂))).re`
     where `M_int r₁ r₂ := (Finset.Ico M₁ M₂).filter (fun m ↦ (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂))`!
   - Observe `M_int r₁ r₂` is an **interval** `Finset.Ico A' B'` (`for r₁, r₂ ≥ R₁ ≥ 1`, `K₁ < m * r ↔ K₁ / r + 1 ≤ m` and
     `m * r ≤ K₂ ↔ m ≤ K₂ / r`, so `A' = max M₁ (max (K₁ / r₁ + 1) (K₁ / r₂ + 1))` and `B' = min M₂ (min (K₂ / r₁ + 1) (K₂ / r₂ + 1))`!)!
   - Split `(r₁, r₂) ∈ I_blk j ×ˢ I_blk j` into:
     * `r₁ = r₂`: `(M_int r₁ r₁).card ≤ M₂ - M₁`, contributing `≤ (M₂ - M₁) * ∑ r ∈ I_blk j, (β r)^2`.
     * `r₁ ≠ r₂`: let `q := if r₁ < r₂ then r₂ - r₁ else r₁ - r₂` (`so 1 ≤ q < Q`, since `(I_blk j)` has width `≤ Q`!).
       Note `|y / (m * r₁) - y / (m * r₂)| = (y * q / (r₁ * r₂)) / m` (`conjugate invariance of norm: ‖∑ e(-Y/m)‖ = ‖∑ e(Y/m)‖` via `conj_e` + `Complex.norm_conj`!).
       Set `Y := y * (q : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))`. If `A' < B'`, then `1 ≤ M₁ ≤ A' < B' ≤ M₂ ≤ 2 * M₁ ≤ 2 * A'`, AND
       since `r₁, r₂ < R₂`, `q ≥ 1`, and `(M₂^2 * R₂^2) / 4 ≤ y`, we have `(A' : ℝ)^2 / 4 ≤ (M₂ : ℝ)^2 / 4 ≤ y / (R₂ : ℝ)^2 ≤ Y`!
       So `T93.1` (`norm_sum_e_div_dyadic_le`) gives `‖∑ m ∈ Ico A' B', e (±Y / m)‖ ≤ 16 * (Y / A'^2) + 400 * √(Y / A') ≤ 16 * (y * Q / (M₁^2 * R₁^2)) + 400 * √(y * Q / (M₁ * R₁^2)) =: E`!
       Bound `β r₁ * β r₂ * (...).re ≤ |β r₁| * |β r₂| * E`, and sum over `(r₁, r₂) ∈ I_blk j ×ˢ I_blk j` (`r₁ ≠ r₂`):
       `∑_{r₁ ≠ r₂} |β r₁| * |β r₂| ≤ (∑_{r ∈ I_blk j} |β r|)^2 ≤ Q * ∑_{r ∈ I_blk j} (β r)^2` (`sq_sum_le_card_mul_sum_sq`, `(I_blk j).card ≤ Q`)!
   - Sum over `j ∈ range B_cnt` using `∑ j ∈ range B_cnt, ∑ r ∈ I_blk j, (β r)^2 = ∑ r ∈ Ico R₁ R₂, (β r)^2`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma abel_sum_Ico_step (A : ℕ) (w : ℕ → ℝ) (u : ℕ → ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ Finset.Ico A (A + k), (w n : ℂ) * u n =
        (w (A + k - 1) : ℂ) * (∑ n ∈ Finset.Ico A (A + k), u n) -
          ∑ j ∈ Finset.Ico 1 k,
            ((w (A + j) - w (A + j - 1) : ℝ) : ℂ) * (∑ n ∈ Finset.Ico A (A + j), u n)
  | 0, hk => by omega
  | 1, _ => by
      have h1 : Finset.Ico A (A + 1) = {A} := Nat.Ico_succ_singleton A
      simp [h1]
  | k + 2, _ => by
      have hk1 : 1 ≤ k + 1 := by omega
      have ih := abel_sum_Ico_step A w u (k + 1) hk1
      have hsub1 : A ≤ A + (k + 1) := by omega
      have hsub2 : 1 ≤ k + 1 := by omega
      rw [show A + (k + 2) = (A + (k + 1)) + 1 by omega]
      rw [Finset.sum_Ico_succ_top hsub1]
      rw [Finset.sum_Ico_succ_top hsub1]
      rw [Finset.sum_Ico_succ_top hsub2]
      rw [ih]
      have heq1 : A + (k + 1) + 1 - 1 = A + (k + 1) := by omega
      rw [heq1]
      push_cast
      ring

private lemma sum_Ico_sub_telescope (A : ℕ) (w : ℕ → ℝ) :
    ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.Ico 1 k, (w (A + j) - w (A + j - 1)) = w (A + k - 1) - w A
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have hk1 : 1 ≤ k + 1 := by omega
      have ih := sum_Ico_sub_telescope A w (k + 1) hk1
      rw [Finset.sum_Ico_succ_top hk1, ih]
      have heq1 : A + (k + 1) - 1 = A + (k + 1) - 1 := rfl
      have heq2 : A + (k + 2) - 1 = A + (k + 1) := by omega
      rw [heq2]
      ring

/-- **T98.1 (Discrete Abel Summation for Monotone Nonnegative Weights)**:
If `w` is nonnegative on `Ico A B` (`and 0 ≤ w B`), monotone on `[A, B]`, and all prefix sums of `u` on
`Ico A B'` (`B' ∈ Icc A B`) have norm `≤ M_u`, then `‖∑_{n ∈ Ico A B} w n * u n‖ ≤ 2 * w B * M_u`. -/
theorem norm_sum_mul_mono_le {A B : ℕ} (w : ℕ → ℝ) (u : ℕ → ℂ) {M_u : ℝ}
    (hw_nn : ∀ n ∈ Finset.Ico A B, 0 ≤ w n) (hwB : 0 ≤ w B)
    (hw_mono : ∀ ⦃i j : ℕ⦄, A ≤ i → i ≤ j → j ≤ B → w i ≤ w j)
    (hMu_nn : 0 ≤ M_u)
    (hpartial : ∀ B' ∈ Finset.Icc A B, ‖∑ n ∈ Finset.Ico A B', u n‖ ≤ M_u) :
    ‖∑ n ∈ Finset.Ico A B, (w n : ℂ) * u n‖ ≤ 2 * w B * M_u := by
  by_cases hBA : B ≤ A
  · rw [Finset.Ico_eq_empty_of_le hBA, Finset.sum_empty, norm_zero]
    positivity
  · have hAB : A < B := Nat.lt_of_not_ge hBA
    set k := B - A
    have hk : 1 ≤ k := by omega
    have hBk : A + k = B := by omega
    let S : ℕ → ℂ := fun j ↦ ∑ n ∈ Finset.Ico A (A + j), u n
    have hS_bd : ∀ j, j ≤ k → ‖S j‖ ≤ M_u := by
      intro j hj
      exact hpartial (A + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have habel := abel_sum_Ico_step A w u k hk
    rw [hBk] at habel
    have hw_last_nn : 0 ≤ w (B - 1) := hw_nn (B - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hw_A_nn : 0 ≤ w A := hw_nn A (Finset.mem_Ico.mpr ⟨le_rfl, hAB⟩)
    have hw_last_le : w (B - 1) ≤ w B := hw_mono (by omega) (by omega) le_rfl
    have hB1 : A + k - 1 = B - 1 := by omega
    calc
      ‖∑ n ∈ Finset.Ico A B, (w n : ℂ) * u n‖
          = ‖(w (B - 1) : ℂ) * S k -
              ∑ j ∈ Finset.Ico 1 k, ((w (A + j) - w (A + j - 1) : ℝ) : ℂ) * S j‖ := by
            simp only [S, hBk, habel]
      _ ≤ ‖(w (B - 1) : ℂ) * S k‖ +
            ‖∑ j ∈ Finset.Ico 1 k, ((w (A + j) - w (A + j - 1) : ℝ) : ℂ) * S j‖ :=
            norm_sub_le _ _
      _ ≤ ‖(w (B - 1) : ℂ)‖ * ‖S k‖ +
            ∑ j ∈ Finset.Ico 1 k, ‖((w (A + j) - w (A + j - 1) : ℝ) : ℂ) * S j‖ := by
            gcongr
            · rw [norm_mul]
            · exact norm_sum_le _ _
      _ ≤ w (B - 1) * M_u + ∑ j ∈ Finset.Ico 1 k, (w (A + j) - w (A + j - 1)) * M_u := by
            refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
            · rw [Complex.norm_real, Real.norm_of_nonneg hw_last_nn]
              exact mul_le_mul_of_nonneg_left (hS_bd k le_rfl) hw_last_nn
            · rw [Finset.mem_Ico] at hj
              have hdiff_nn : 0 ≤ w (A + j) - w (A + j - 1) :=
                sub_nonneg.mpr (hw_mono (by omega) (by omega) (by omega))
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
              exact mul_le_mul_of_nonneg_left (hS_bd j (by omega)) hdiff_nn
      _ = w (B - 1) * M_u + (∑ j ∈ Finset.Ico 1 k, (w (A + j) - w (A + j - 1))) * M_u := by
            rw [Finset.sum_mul]
      _ = w (B - 1) * M_u + (w (B - 1) - w A) * M_u := by
            rw [sum_Ico_sub_telescope A w k hk, hB1]
      _ = (2 * w (B - 1) - w A) * M_u := by ring
      _ ≤ (2 * w B) * M_u := by nlinarith

/-- **T98.2 (Type-I Monotone-Weight Hyperbolic Exponential-Sum Bound)**:
Combines `norm_sum_mul_mono_le` with `norm_sum_e_div_dyadic_le` (`T93.1`). -/
theorem norm_sum_typeI_hyperbolic_le {D B : ℕ} {y : ℝ} (w : ℕ → ℝ)
    (hD : 1 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hy : (D : ℝ) ^ 2 / 4 ≤ y)
    (hw_nn : ∀ n ∈ Finset.Ico D B, 0 ≤ w n) (hwB : 0 ≤ w B)
    (hw_mono : ∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) :
    ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
      2 * w B * (16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))) := by
  have _ := hDB
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hy_nn : 0 ≤ y := by nlinarith
  have hMu_nn : 0 ≤ 16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ)) := by positivity
  refine norm_sum_mul_mono_le w (fun b ↦ Andrica.Vendor.e (y / (b : ℝ)))
    hw_nn hwB hw_mono hMu_nn ?_
  intro B' hB'
  rw [Finset.mem_Icc] at hB'
  exact norm_sum_e_div_dyadic_le hD hB'.1 (hB'.2.trans hB2) hy

private lemma sum_Ico_partition_blocks {M : Type*} [AddCommMonoid M]
    (R₁ R₂ Q : ℕ) (hR : R₁ ≤ R₂) (g : ℕ → M) :
    ∀ k : ℕ,
      ∑ j ∈ Finset.range k,
        ∑ r ∈ Finset.Ico (min R₂ (R₁ + j * Q)) (min R₂ (R₁ + (j + 1) * Q)), g r =
        ∑ r ∈ Finset.Ico R₁ (min R₂ (R₁ + k * Q)), g r
  | 0 => by simp [min_eq_right hR]
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_Ico_partition_blocks R₁ R₂ Q hR g k]
      have h1 : R₁ ≤ min R₂ (R₁ + k * Q) := le_min hR (by omega)
      have h2 : min R₂ (R₁ + k * Q) ≤ min R₂ (R₁ + (k + 1) * Q) := by
        have hk : k * Q ≤ (k + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ k)
        exact min_le_min_left R₂ (by omega)
      exact Finset.sum_Ico_consecutive g h1 h2

private lemma filter_Ico_mul_bounds {M₁ M₂ K₁ K₂ r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    (Finset.Ico M₁ M₂).filter (fun m ↦ (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂)) =
      Finset.Ico (max M₁ (max (K₁ / r₁ + 1) (K₁ / r₂ + 1)))
        (min M₂ (min (K₂ / r₁ + 1) (K₂ / r₂ + 1))) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico]
  have h1a : K₁ < m * r₁ ↔ K₁ / r₁ + 1 ≤ m := by
    rw [← Nat.div_lt_iff_lt_mul hr₁]
    omega
  have h1b : m * r₁ ≤ K₂ ↔ m < K₂ / r₁ + 1 := by
    rw [← Nat.le_div_iff_mul_le hr₁]
    omega
  have h2a : K₁ < m * r₂ ↔ K₁ / r₂ + 1 ≤ m := by
    rw [← Nat.div_lt_iff_lt_mul hr₂]
    omega
  have h2b : m * r₂ ≤ K₂ ↔ m < K₂ / r₂ + 1 := by
    rw [← Nat.le_div_iff_mul_le hr₂]
    omega
  omega

private lemma norm_sum_typeII_pair_le
    {M₁ M₂ R₁ R₂ K₁ K₂ Q r₁ r₂ : ℕ} {y : ℝ}
    (hM₁ : 1 ≤ M₁) (hM₂ : M₂ ≤ 2 * M₁)
    (hR₁ : 1 ≤ R₁) (hy : ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y)
    (hr₁_bd : R₁ ≤ r₁ ∧ r₁ < R₂) (hr₂_bd : R₁ ≤ r₂ ∧ r₂ < R₂)
    (hq_pos : 1 ≤ if r₁ < r₂ then r₂ - r₁ else r₁ - r₂)
    (hq_lt : (if r₁ < r₂ then r₂ - r₁ else r₁ - r₂) < Q)
    (hne : r₁ ≠ r₂) :
    ‖∑ m ∈ (Finset.Ico M₁ M₂).filter
        (fun m ↦ (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂)),
        Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))‖ ≤
      16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
        400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
  have hy_nn : 0 ≤ y := by
    have : (0 : ℝ) ≤ ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 := by positivity
    linarith
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast (by omega : 0 < R₁)
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hr₁_1 : 1 ≤ r₁ := hR₁.trans hr₁_bd.1
  have hr₂_1 : 1 ≤ r₂ := hR₁.trans hr₂_bd.1
  rw [filter_Ico_mul_bounds hr₁_1 hr₂_1]
  set A' : ℕ := max M₁ (max (K₁ / r₁ + 1) (K₁ / r₂ + 1))
  set B' : ℕ := min M₂ (min (K₂ / r₁ + 1) (K₂ / r₂ + 1))
  by_cases hBA : B' ≤ A'
  · rw [Finset.Ico_eq_empty_of_le hBA, Finset.sum_empty, norm_zero]
    positivity
  · have hAB' : A' < B' := Nat.lt_of_not_ge hBA
    set q : ℕ := if r₁ < r₂ then r₂ - r₁ else r₁ - r₂
    set Y : ℝ := y * (q : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))
    have hr₁_R : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (by omega : 0 < r₁)
    have hr₂_R : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast (by omega : 0 < r₂)
    have hnorm_Y :
        ‖∑ m ∈ Finset.Ico A' B',
          Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))‖ =
          ‖∑ m ∈ Finset.Ico A' B', Andrica.Vendor.e (Y / (m : ℝ))‖ := by
      by_cases hlt : r₁ < r₂
      · have hq_eq : (q : ℝ) = (r₂ : ℝ) - (r₁ : ℝ) := by
          dsimp [q]
          simp only [hlt, ↓reduceIte]
          rw [Nat.cast_sub hlt.le]
        refine congrArg norm (Finset.sum_congr rfl fun m hm ↦ ?_)
        rw [Finset.mem_Ico] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        congr 1
        dsimp [Y]
        simp_rw [Nat.cast_mul]
        rw [hq_eq]
        field_simp
      · have hgt : r₂ < r₁ := lt_of_le_of_ne (Nat.le_of_not_gt hlt) hne.symm
        have hq_eq : (q : ℝ) = (r₁ : ℝ) - (r₂ : ℝ) := by
          dsimp [q]
          simp only [hlt, ↓reduceIte]
          rw [Nat.cast_sub hgt.le]
        have hsum_conj :
            (∑ m ∈ Finset.Ico A' B',
              Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))) =
              starRingEnd ℂ (∑ m ∈ Finset.Ico A' B', Andrica.Vendor.e (Y / (m : ℝ))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          rw [Andrica.Vendor.conj_e]
          congr 1
          dsimp [Y]
          simp_rw [Nat.cast_mul]
          rw [hq_eq]
          field_simp
          ring
        rw [hsum_conj, Complex.norm_conj]
    have hA'_1 : 1 ≤ A' := le_trans hM₁ (le_max_left _ _)
    have hB'_2A' : B' ≤ 2 * A' := by
      have h1 : B' ≤ M₂ := min_le_left _ _
      have h2 : M₁ ≤ A' := le_max_left _ _
      omega
    have hA'_le_M₂ : (A' : ℝ) ≤ (M₂ : ℝ) := by
      have : A' ≤ M₂ := le_trans hAB'.le (min_le_left _ _)
      exact_mod_cast this
    have hr_prod_le : (r₁ : ℝ) * (r₂ : ℝ) ≤ (R₂ : ℝ) ^ 2 := by
      have hr₁_le : (r₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hr₁_bd.2.le
      have hr₂_le : (r₂ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hr₂_bd.2.le
      nlinarith
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
    have hY_lower : (A' : ℝ) ^ 2 / 4 ≤ Y := by
      dsimp [Y]
      rw [le_div_iff₀ (mul_pos hr₁_R hr₂_R)]
      have h1 : (A' : ℝ) ^ 2 / 4 * ((r₁ : ℝ) * (r₂ : ℝ)) ≤ ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 := by
        have hA2 : (A' : ℝ) ^ 2 ≤ (M₂ : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h2 : y ≤ y * (q : ℝ) := le_mul_of_one_le_right hy_nn hq_ge1
      linarith
    have hdy := norm_sum_e_div_dyadic_le hA'_1 hAB'.le hB'_2A' hY_lower
    rw [hnorm_Y]
    have hY_upper : Y ≤ y * (Q : ℝ) / (R₁ : ℝ) ^ 2 := by
      dsimp [Y]
      have hq_le : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq_lt.le
      have hRR : (R₁ : ℝ) ^ 2 ≤ (r₁ : ℝ) * (r₂ : ℝ) := by
        have hr₁_ge : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁_bd.1
        have hr₂_ge : (R₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr₂_bd.1
        nlinarith
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq_le hy_nn) (by positivity) hRR
    have hM₁_le_A' : (M₁ : ℝ) ≤ (A' : ℝ) := by exact_mod_cast (le_max_left M₁ _)
    have hterm1 : Y / (A' : ℝ) ^ 2 ≤ y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) := by
      have hMA2 : (M₁ : ℝ) ^ 2 ≤ (A' : ℝ) ^ 2 := by nlinarith
      calc
        Y / (A' : ℝ) ^ 2 ≤ (y * (Q : ℝ) / (R₁ : ℝ) ^ 2) / (M₁ : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hY_upper (by positivity) hMA2
        _ = y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) := by ring
    have hterm2 : Y / (A' : ℝ) ≤ y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) := by
      calc
        Y / (A' : ℝ) ≤ (y * (Q : ℝ) / (R₁ : ℝ) ^ 2) / (M₁ : ℝ) :=
          div_le_div₀ (by positivity) hY_upper hM₁_pos hM₁_le_A'
        _ = y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) := by ring
    have hterm2_sqrt : Real.sqrt (Y / (A' : ℝ)) ≤ Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) :=
      Real.sqrt_le_sqrt hterm2
    have hE_step :
        16 * (Y / (A' : ℝ) ^ 2) + 400 * Real.sqrt (Y / (A' : ℝ)) ≤
          16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
            400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
      gcongr
    exact hdy.trans hE_step

private lemma norm_sum_typeII_block_le
    {M₁ M₂ R₁ R₂ K₁ K₂ Q : ℕ} {y : ℝ} (β : ℕ → ℝ) (S : Finset ℕ)
    (hM₁ : 1 ≤ M₁) (hM₂ : M₂ ≤ 2 * M₁)
    (hR₁ : 1 ≤ R₁) (hy : ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y)
    (hS_sub : ∀ r ∈ S, R₁ ≤ r ∧ r < R₂)
    (hS_width : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ < r₂ → r₂ - r₁ < Q)
    (hS_card : S.card ≤ Q) :
    ∑ m ∈ Finset.Ico M₁ M₂,
        ‖∑ r ∈ S.filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
          (β r : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
      ((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ S, (β r) ^ 2) +
        (Q : ℝ) * (∑ r ∈ S, (β r) ^ 2) *
          (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
            400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) := by
  set E : ℝ :=
    16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
      400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))
  have hy_nn : 0 ≤ y := by
    have : (0 : ℝ) ≤ ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 := by positivity
    linarith
  have hE_nn : 0 ≤ E := by positivity
  let Z : ℕ → ℂ := fun m ↦
    ∑ r ∈ S.filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
      (β r : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))
  let M_int : ℕ → ℕ → Finset ℕ := fun r₁ r₂ ↦
    (Finset.Ico M₁ M₂).filter (fun m ↦ (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂))
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    intro z
    have hre := congrArg Complex.re (Complex.mul_conj' z)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre.symm
  have hexpand :
      ∑ m ∈ Finset.Ico M₁ M₂, ‖Z m‖ ^ 2 =
        ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          β r₁ * β r₂ *
            (∑ m ∈ M_int r₁ r₂,
              Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re := by
    have hterm : ∀ m ∈ Finset.Ico M₁ M₂,
        ‖Z m‖ ^ 2 =
          ∑ r₁ ∈ S, ∑ r₂ ∈ S,
            if (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂) then
              β r₁ * β r₂ *
                (Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re
            else 0 := by
      intro m _
      rw [hnorm_re]
      dsimp [Z]
      rw [Finset.sum_filter, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
      by_cases h1 : K₁ < m * r₁ ∧ m * r₁ ≤ K₂ <;> by_cases h2 : K₁ < m * r₂ ∧ m * r₂ ≤ K₂
      · simp only [h1, h2, and_self, ↓reduceIte]
        rw [map_mul, Complex.conj_ofReal, Andrica.Vendor.conj_e]
        have hmul :
            ((β r₁ : ℂ) * Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ))) *
                ((β r₂ : ℂ) * Andrica.Vendor.e (-(y / ((m * r₂ : ℕ) : ℝ)))) =
              ((β r₁ * β r₂ : ℝ) : ℂ) *
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ)) := by
          rw [sub_eq_add_neg, Andrica.Vendor.e_add]
          push_cast
          ring
        rw [hmul, Complex.re_ofReal_mul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.Ico M₁ M₂) (t := S)]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    dsimp [M_int]
    rw [Finset.sum_filter, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  change ∑ m ∈ Finset.Ico M₁ M₂, ‖Z m‖ ^ 2 ≤ _
  rw [hexpand]
  have hsplit_sum :
      (∑ r₁ ∈ S, ∑ r₂ ∈ S,
          β r₁ * β r₂ *
            (∑ m ∈ M_int r₁ r₂,
              Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re) =
        (∑ r₁ ∈ S, ∑ r₂ ∈ S,
          if r₁ = r₂ then
            β r₁ * β r₂ *
              (∑ m ∈ M_int r₁ r₂,
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re
          else 0) +
        (∑ r₁ ∈ S, ∑ r₂ ∈ S,
          if r₁ = r₂ then 0 else
            β r₁ * β r₂ *
              (∑ m ∈ M_int r₁ r₂,
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit_sum]
  have hdiag :
      (∑ r₁ ∈ S, ∑ r₂ ∈ S,
          if r₁ = r₂ then
            β r₁ * β r₂ *
              (∑ m ∈ M_int r₁ r₂,
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re
          else 0) ≤
        ((M₂ - M₁ : ℕ) : ℝ) * ∑ r ∈ S, (β r) ^ 2 := by
    have h1 :
        (∑ r₁ ∈ S, ∑ r₂ ∈ S,
            if r₁ = r₂ then
              β r₁ * β r₂ *
                (∑ m ∈ M_int r₁ r₂,
                  Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re
            else 0) =
          ∑ r ∈ S, (β r) ^ 2 * ((M_int r r).card : ℝ) := by
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [Finset.sum_eq_single r₁]
      · simp only [↓reduceIte, sub_self, Andrica.Vendor.e_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one, Complex.natCast_re]
        ring
      · intro r₂ _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd hr₁ hnot
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hcard : (M_int r r).card ≤ M₂ - M₁ := by
      calc
        (M_int r r).card ≤ (Finset.Ico M₁ M₂).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = M₂ - M₁ := Nat.card_Ico M₁ M₂
    have hcard_R : ((M_int r r).card : ℝ) ≤ ((M₂ - M₁ : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [mul_comm (β r ^ 2)]
    exact mul_le_mul_of_nonneg_right hcard_R (sq_nonneg (β r))
  have hoff :
      (∑ r₁ ∈ S, ∑ r₂ ∈ S,
          if r₁ = r₂ then 0 else
            β r₁ * β r₂ *
              (∑ m ∈ M_int r₁ r₂,
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re) ≤
        (Q : ℝ) * (∑ r ∈ S, (β r) ^ 2) * E := by
    have hpt :
        ∀ r₁ ∈ S, ∀ r₂ ∈ S,
          (if r₁ = r₂ then 0 else
            β r₁ * β r₂ *
              (∑ m ∈ M_int r₁ r₂,
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re) ≤
            |β r₁| * |β r₂| * E := by
      intro r₁ hr₁ r₂ hr₂
      by_cases heq : r₁ = r₂
      · simp only [heq, ↓reduceIte]
        positivity
      · simp only [heq, ↓reduceIte]
        have hq_pos : 1 ≤ if r₁ < r₂ then r₂ - r₁ else r₁ - r₂ := by
          split_ifs <;> omega
        have hq_lt : (if r₁ < r₂ then r₂ - r₁ else r₁ - r₂) < Q := by
          split_ifs with hlt
          · exact hS_width r₁ hr₁ r₂ hr₂ hlt
          · have hgt : r₂ < r₁ := lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm heq)
            exact hS_width r₂ hr₂ r₁ hr₁ hgt
        have hnorm :
            ‖∑ m ∈ M_int r₁ r₂,
              Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))‖ ≤ E :=
          norm_sum_typeII_pair_le hM₁ hM₂ hR₁ hy (hS_sub r₁ hr₁) (hS_sub r₂ hr₂) hq_pos hq_lt heq
        have hre_le :
            |(∑ m ∈ M_int r₁ r₂,
              Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re| ≤ E :=
          (Complex.abs_re_le_norm _).trans hnorm
        calc
          β r₁ * β r₂ *
              (∑ m ∈ M_int r₁ r₂,
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re
              ≤ |β r₁ * β r₂ *
                  (∑ m ∈ M_int r₁ r₂,
                    Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re| :=
                le_abs_self _
          _ = |β r₁| * |β r₂| *
                |(∑ m ∈ M_int r₁ r₂,
                  Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re| := by
                simp [abs_mul]
          _ ≤ |β r₁| * |β r₂| * E := mul_le_mul_of_nonneg_left hre_le (by positivity)
    calc
      ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          (if r₁ = r₂ then 0 else
            β r₁ * β r₂ *
              (∑ m ∈ M_int r₁ r₂,
                Andrica.Vendor.e (y / ((m * r₁ : ℕ) : ℝ) - y / ((m * r₂ : ℕ) : ℝ))).re)
          ≤ ∑ r₁ ∈ S, ∑ r₂ ∈ S, |β r₁| * |β r₂| * E :=
            Finset.sum_le_sum fun r₁ hr₁ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦ hpt r₁ hr₁ r₂ hr₂
      _ = (∑ r ∈ S, |β r|) ^ 2 * E := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ ((S.card : ℝ) * ∑ r ∈ S, |β r| ^ 2) * E :=
            mul_le_mul_of_nonneg_right
              (sq_sum_le_card_mul_sum_sq (s := S) (f := fun r ↦ |β r|)) hE_nn
      _ ≤ ((Q : ℝ) * ∑ r ∈ S, (β r) ^ 2) * E := by
            simp_rw [sq_abs]
            have hcard_R : (S.card : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hS_card
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard_R (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hE_nn
      _ = (Q : ℝ) * (∑ r ∈ S, (β r) ^ 2) * E := by ring
  exact add_le_add hdiag hoff

/-- **T98.3 (Type-II Subinterval-Dispersion Bilinear Hyperbolic Exponential-Sum Inequality)**:
Bounds `‖∑_{m ∈ [M₁, M₂)} ∑_{r ∈ [R₁, R₂), K₁ < m*r ≤ K₂} α_m β_r e(y / (m * r))‖^2` using `Q`-block
Cauchy–Schwarz + interval intersection + `norm_sum_e_div_dyadic_le` (`T93.1`), with zero variable-separation loss. -/
theorem norm_sum_typeII_hyperbolic_sq_le
    {M₁ M₂ R₁ R₂ K₁ K₂ Q : ℕ} {y : ℝ} (α β : ℕ → ℝ)
    (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * M₁)
    (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R₂)
    (hQ₁ : 1 ≤ Q) (hQR : Q ≤ R₂ - R₁)
    (hy : ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y) :
    ‖∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
          ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
      (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
        (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
          2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
            (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
              400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) := by
  have _ := hM
  have hy_nn : 0 ≤ y := by
    have : (0 : ℝ) ≤ ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 := by positivity
    linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  set B_cnt : ℕ := (R₂ - R₁ + Q - 1) / Q
  have hR_le_BQ : R₂ - R₁ ≤ B_cnt * Q := by
    have hdiv : Q * B_cnt + (R₂ - R₁ + Q - 1) % Q = R₂ - R₁ + Q - 1 :=
      Nat.div_add_mod (R₂ - R₁ + Q - 1) Q
    have hdiv' : B_cnt * Q + (R₂ - R₁ + Q - 1) % Q = R₂ - R₁ + Q - 1 := by
      simpa [Nat.mul_comm] using hdiv
    have hmod := Nat.mod_lt (R₂ - R₁ + Q - 1) (by omega : 0 < Q)
    omega
  have hB_cnt_R : (B_cnt : ℝ) ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ) := by
    have h1 : B_cnt * Q ≤ R₂ - R₁ + Q - 1 := Nat.div_mul_le_self _ _
    have h2 : B_cnt * Q ≤ 2 * (R₂ - R₁) := by omega
    have h2R : (B_cnt : ℝ) * (Q : ℝ) ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [le_div_iff₀ hQ_pos]
  let I_blk : ℕ → Finset ℕ := fun j ↦
    Finset.Ico (min R₂ (R₁ + j * Q)) (min R₂ (R₁ + (j + 1) * Q))
  have hI_blk_part : ∀ {M : Type} [AddCommMonoid M] (g : ℕ → M),
      ∑ r ∈ Finset.Ico R₁ R₂, g r = ∑ j ∈ Finset.range B_cnt, ∑ r ∈ I_blk j, g r := by
    intro M _ g
    have h := sum_Ico_partition_blocks R₁ R₂ Q hR g B_cnt
    have hmin : min R₂ (R₁ + B_cnt * Q) = R₂ := min_eq_left (by omega)
    rw [hmin] at h
    exact h.symm
  let Z : ℕ → ℕ → ℂ := fun j m ↦
    ∑ r ∈ (I_blk j).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
      (β r : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))
  have hsum_eq :
      (∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
          ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) =
        ∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, (α p.2 : ℂ) * Z p.1 p.2 := by
    have h1 :
        (∑ m ∈ Finset.Ico M₁ M₂,
          ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
            ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Ico M₁ M₂,
            ∑ j ∈ Finset.range B_cnt, (α m : ℂ) * Z j m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter, hI_blk_part (M := ℂ)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [Z]
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hmr
      · push_cast; ring
      · simp
    rw [h1, Finset.sum_comm, Finset.sum_product]
  have hCS :
      ‖∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, (α p.2 : ℂ) * Z p.1 p.2‖ ^ 2 ≤
        ((B_cnt : ℝ) * ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          ∑ j ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z j m‖ ^ 2 := by
    have h1 :
        ‖∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, (α p.2 : ℂ) * Z p.1 p.2‖ ^ 2 ≤
          (∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, |α p.2| * ‖Z p.1 p.2‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂)
      (fun p ↦ |α p.2|) (fun p ↦ ‖Z p.1 p.2‖)
    have hα_sq :
        ∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, |α p.2| ^ 2 =
          (B_cnt : ℝ) * ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [sq_abs]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hZ_sq :
        ∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, ‖Z p.1 p.2‖ ^ 2 =
          ∑ j ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z j m‖ ^ 2 := by
      rw [Finset.sum_product]
    rw [hα_sq, hZ_sq] at h2
    exact h1.trans h2
  set E : ℝ :=
    16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
      400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))
  have hE_nn : 0 ≤ E := by positivity
  have hblock_bound : ∀ j ∈ Finset.range B_cnt,
      ∑ m ∈ Finset.Ico M₁ M₂, ‖Z j m‖ ^ 2 ≤
        ((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ I_blk j, (β r) ^ 2) +
          (Q : ℝ) * (∑ r ∈ I_blk j, (β r) ^ 2) * E := by
    intro j _
    have hI_blk_sub : ∀ r ∈ I_blk j, R₁ ≤ r ∧ r < R₂ := by
      intro r hr
      dsimp [I_blk] at hr
      rw [Finset.mem_Ico] at hr
      have hR₁_le : R₁ ≤ min R₂ (R₁ + j * Q) := le_min hR (by omega)
      have hR₂_ge : min R₂ (R₁ + (j + 1) * Q) ≤ R₂ := min_le_left _ _
      exact ⟨hR₁_le.trans hr.1, hr.2.trans_le hR₂_ge⟩
    have hI_blk_width : ∀ r₁ ∈ I_blk j, ∀ r₂ ∈ I_blk j, r₁ < r₂ → r₂ - r₁ < Q := by
      intro r₁ hr₁ r₂ hr₂ hlt
      dsimp [I_blk] at hr₁ hr₂
      rw [Finset.mem_Ico] at hr₁ hr₂
      have hmin1 : min R₂ (R₁ + j * Q) < min R₂ (R₁ + (j + 1) * Q) := lt_of_le_of_lt hr₁.1 hr₁.2
      have hmin_eq : min R₂ (R₁ + j * Q) = R₁ + j * Q := by
        by_contra hne
        have hlt_R : R₂ < R₁ + j * Q := by omega
        have h1 : min R₂ (R₁ + j * Q) = R₂ := min_eq_left hlt_R.le
        have h2 : min R₂ (R₁ + (j + 1) * Q) = R₂ := by
          apply min_eq_left
          have : j * Q ≤ (j + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ j)
          omega
        omega
      have hR₁_j : R₁ + j * Q ≤ r₁ := hmin_eq ▸ hr₁.1
      have hr₂_lt : r₂ < R₁ + (j + 1) * Q := hr₂.2.trans_le (min_le_right _ _)
      have hmul_eq : (j + 1) * Q = j * Q + Q := by ring
      omega
    have hI_blk_card : (I_blk j).card ≤ Q := by
      dsimp [I_blk]
      rw [Nat.card_Ico]
      have hmul_eq : (j + 1) * Q = j * Q + Q := by ring
      omega
    exact norm_sum_typeII_block_le (K₁ := K₁) (K₂ := K₂) β (I_blk j)
      hM₁ hM₂ hR₁ hy hI_blk_sub hI_blk_width hI_blk_card
  have hsum_blocks :
      ∑ j ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z j m‖ ^ 2 ≤
        ((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
          2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) * E := by
    calc
      ∑ j ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z j m‖ ^ 2
          ≤ ∑ j ∈ Finset.range B_cnt,
              (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ I_blk j, (β r) ^ 2) +
                (Q : ℝ) * (∑ r ∈ I_blk j, (β r) ^ 2) * E) :=
            Finset.sum_le_sum hblock_bound
      _ = ((M₂ - M₁ : ℕ) : ℝ) * (∑ j ∈ Finset.range B_cnt, ∑ r ∈ I_blk j, (β r) ^ 2) +
            (Q : ℝ) * (∑ j ∈ Finset.range B_cnt, ∑ r ∈ I_blk j, (β r) ^ 2) * E := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = ((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
            (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) * E := by
            simp_rw [← hI_blk_part (fun r ↦ (β r) ^ 2)]
      _ ≤ ((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
            2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) * E := by
            have hnn : 0 ≤ (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) * E :=
              mul_nonneg (mul_nonneg hQ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hE_nn
            linarith
  have hB_factor :
      (B_cnt : ℝ) * ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 ≤
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) :=
    mul_le_mul_of_nonneg_right hB_cnt_R (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_rhs_nn :
      0 ≤ (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) :=
    mul_nonneg (div_nonneg (by positivity) hQ_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsum_eq]
  exact hCS.trans (mul_le_mul hB_factor hsum_blocks
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB_rhs_nn) |>.trans_eq (by ring)

end Andrica
