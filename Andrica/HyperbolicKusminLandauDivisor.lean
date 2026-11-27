import Andrica.JacksonFejerSawtoothMajorant
import Andrica.KusminLandauAndWeylDiff
import Andrica.EulerMascheroniDivisorMainTerm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Task `T93` — Two-Term Hyperbolic Kusmin–Landau Bound & `O(p_n^{3/8})` Short-Interval Divisor Reduction

Isolated Neon proof task (`Andrica/Tasks/T93_HyperbolicKusminLandauDivisor.lean`).
Read `Andrica/KusminLandauAndWeylDiff.lean` (`T90.3`: `norm_sum_e_le_kusmin_landau`),
`Andrica/EulerMascheroniDivisorMainTerm.lean` (`T89`: `andricaDivisorFracSum`,
`abs_sum_card_divisors_sub_mainTerm_le_abs_frac`), and `Andrica/Vendor/LargeSieveMV.lean` (`e`, `e_add`,
`norm_e`, `conj_e`, `e_int`) first!

Derives the two-term dyadic hyperbolic exponential-sum bound directly from first-derivative Kusmin–Landau
(`T90.3`, `0` Gate-0 violations in `wave21_gate0_t91_t92_t93.py`) and combines it with the finite sawtooth
discrepancy bound to establish the unconditional **`O(p_n^{3/8})` Short-Interval Dirichlet Divisor Theorem**:
1. `norm_sum_e_div_dyadic_le`: For all `1 ≤ D ≤ B ≤ 2 * D` and `(D : ℝ) ^ 2 / 4 ≤ y`,
   `‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))‖ ≤ 16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))`.
2. `abs_andricaDivisorFracSum_le_of_sawtooth`: Given the finite sawtooth inequality (`proved in parallel T92`),
   there exists an explicit universal constant `C > 0` such that for all `n` with `7 ≤ nthPrime n`,
   `|andricaDivisorFracSum n| ≤ C * (nthPrime n : ℝ) ^ (3 / 8 : ℝ)`!
3. `exists_abs_sum_card_divisors_sub_mainTerm_rpow_three_eighths_of_sawtooth`: Combines `T93.2` with `T89.2`!

Proof Guide for `T93.1` (`norm_sum_e_div_dyadic_le`):
- Handle `B ≤ D` trivially (`Ico D B = ∅`). Now assume `D < B ≤ 2 * D` (`1 ≤ D`).
- **Regime A (`(D : ℝ) ^ 3 / 16 ≤ y`)**:
  `‖∑ d ∈ Ico D B, e (y / d)‖ ≤ (B - D : ℝ) ≤ (D : ℝ) ≤ 16 * (y / (D : ℝ) ^ 2)` — done in 5 lines!
- **Regime B (`(D : ℝ) ^ 2 / 4 ≤ y < (D : ℝ) ^ 3 / 16`)**:
  * Set `δ := Real.sqrt (y / (D : ℝ) ^ 3)`. Since `0 < y < D^3 / 16`, we have `0 < δ < 1 / 4 < 1 / 2`!
  * Reverse/conjugate phase: since `‖∑ d ∈ Ico D B, e (y / d)‖ = ‖star (∑ ...)‖ = ‖∑ d ∈ Ico D B, e (-y / d)‖`?
    Careful: `g(d) := -y / d` has `Δ(d) := g(d + 1) - g(d) = y / (d * (d + 1)) > 0`, which is **DECREASING** in `d`!
    To get **INCREASING** first differences for `T90.3`, reflect `Ico D B` via `d = D + B - 1 - j` (`j ∈ Ico D B` or `j ∈ range (B - D)`):
    let `N := B - D ≥ 1` and `h(j) := y / ((B - 1 - j : ℕ) : ℝ)` for `j ∈ Ico 0 N`!
    Check `h(j + 1) - h(j) = y / ((B - 1 - j) * (B - 2 - j))`? Wait: `h(j)` has POSITIVE and INCREASING differences!
    Let's check signs! Let `m(j) := B - 1 - j` (`m` decreases from `B - 1` down to `D` as `j` increases from `0` to `N - 1`).
    Then `h(j + 1) - h(j) = y / (m(j) - 1) - y / m(j) = y / (m(j) * (m(j) - 1)) > 0`!
    And as `j` increases, `m(j)` DECREASES, so `m(j) * (m(j) - 1)` DECREASES, hence **`Δ(j) := h(j + 1) - h(j)` IS STRICTLY INCREASING** for `j ∈ Ico 0 (N - 1)`!
    Wait: in `T90.3` (`norm_sum_e_le_kusmin_landau A' B' f`), `hmem` asks `∀ j ∈ Ico A' B', δ ≤ f(j+1) - f(j) ≤ 1 - δ` — notice at `j = N - 1`, `m(N - 1) = D`, and if `D = 1`, `m(j) - 1 = 0`!
    EASY FIX: handle `D ≤ 4` trivially first! When `D ≤ 4` and `y ≥ D^2 / 4`, `(B - D : ℝ) ≤ D ≤ 4` while `16 * (y / D^2) ≥ 4`, so **`D ≤ 4` IS CLOSED IN 3 LINES BY TRIANGLE INEQUALITY** (`B - D ≤ D ≤ 4 ≤ 16 * (y / D^2)`)!!
    Then for **`5 ≤ D`**, define `h(j) := y / (max 1 ((B - 1 : ℝ) - (j : ℝ)))`! For ALL `j ∈ Ico 0 N`, `B - 1 - j ≥ D ≥ 5`, so `(B - 1 - (j + 1)) = B - 2 - j ≥ D - 1 ≥ 4 ≥ 1` (`no division by zero even at j = N - 1`!)!
  * Now check the range and step size of `Δ(j) := h(j + 1) - h(j) = y / ((B - 1 - j) * (B - 2 - j))` on `j ∈ Ico 0 N` (`5 ≤ D`, `B ≤ 2 * D`):
    - Upper bound: `0 < Δ(j) ≤ y / ((D : ℝ) * (D - 1 : ℝ)) ≤ 2 * y / (D : ℝ) ^ 2` (since `D - 1 ≥ 4 D / 5`).
      Let `K : ℕ := Nat.floor (2 * y / (D : ℝ) ^ 2)`. Then `0 ≤ Δ(j) < K + 1` for all `j ∈ Ico 0 N`, and `(K + 1 : ℝ) ≤ 2 * y / D^2 + 1 ≤ 6 * y / D^2` (since `y ≥ D^2 / 4 → 1 ≤ 4 * y / D^2`)!
    - Second difference lower bound: for `0 ≤ j₁ < j₂ < N`, `m₁ = B - 1 - j₁ > m₂ = B - 1 - j₂ ≥ D`, and
      `Δ(j₂) - Δ(j₁) ≥ (j₂ - j₁ : ℝ) * (2 * y / (2 * (D : ℝ)) ^ 3) = (j₂ - j₁ : ℝ) * (y / (4 * (D : ℝ) ^ 3))`
      (because each step increases `1 / (m * (m - 1))` by `(2 m - 2) / (m * (m - 1) * (m - 2)) ≥ 2 / m^3 ≥ 2 / (2 D)^3 = 1 / (4 D^3)`!).
  * Partition `Ico 0 N` by `k = Nat.floor (Δ j) ∈ Finset.Icc 0 K`:
    For each `k ∈ Icc 0 K`:
    - Points `j ∈ Ico 0 N` with `⌊Δ j⌋ = k` AND `Δ j < k + δ` (`or Δ j > k + 1 - δ`):
      In each such boundary strip of width `δ`, any two points `j₁ ≤ j₂` satisfy `(j₂ - j₁) * (y / (4 * D^3)) ≤ Δ(j₂) - Δ(j₁) ≤ δ`,
      so `j₂ - j₁ ≤ 4 * δ * D^3 / y = 4 * Real.sqrt ((D : ℝ) ^ 3 / y)`! Thus each of the 2 strips (`[k, k + δ)` and `(k + 1 - δ, k + 1)`)
      has cardinality `≤ 1 + 4 * √(D^3 / y)`, contributing `≤ 2 + 8 * √(D^3 / y)` total norm!
    - Remaining points `S_k := (Ico 0 N).filter (fun j ↦ k + δ ≤ Δ j ∧ Δ j ≤ k + 1 - δ)`:
      Since `Δ` is monotone on `Ico 0 N`, `S_k` is order-convex, hence equals `Finset.Ico a_k b_k` (if nonempty: `a_k = S_k.min'`, `b_k = S_k.max' + 1`!)!
      Apply `T90.3` (`norm_sum_e_le_kusmin_landau a_k b_k f_k hδ0 hδ1`) to `f_k(j) := h(j) - (k : ℝ) * (j : ℝ)`:
      * `e (f_k j) = e (h j) * e (-(k * j : ℤ)) = e (h j)` (`e_int`)!
      * `f_k(j + 1) - f_k(j) = Δ(j) - k ∈ [δ, 1 - δ]`, monotone on `Ico a_k (b_k - 1)`!
      * So `T90.3` bounds `‖∑ j ∈ S_k, e (h j)‖ ≤ 2 / δ = 2 * √(D^3 / y)`!
    - Per `k ∈ Icc 0 K`: total norm `≤ 2 + 10 * √(D^3 / y) ≤ 12 * √(D^3 / y)` (since `y < D^3 / 16 → √(D^3 / y) > 4 → 2 < 2 * √(D^3 / y)`!).
    - Sum over `(K + 1)` values of `k`: `≤ (6 * y / D^2) * (12 * √(D^3 / y)) = 72 * Real.sqrt (y / (D : ℝ)) ≤ 400 * Real.sqrt (y / (D : ℝ))`!!

Proof Guide for `T93.2` (`abs_andricaDivisorFracSum_le_of_sawtooth`):
- Observe `andricaDivisorFracSum n = (∑ d ∈ Icc 2 (s + 1), (Int.fract (U / d) - 1 / 2)) - (∑ d ∈ Icc 2 (s + 1), (Int.fract (p / d) - 1 / 2))`
  via `Int.fract_div_natCast_eq_div_natCast_mod`!
- Prove a helper `abs_sum_sawtooth_div_le` for any `x : ℕ` and `S_max : ℕ` with `7 ≤ x` and `S_max ≤ 2 * Nat.sqrt x`:
  `|∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((x : ℝ) / d) - 1 / 2)| ≤ C₀ * (x : ℝ) ^ (3 / 8 : ℝ)`!
  * Split at `D₀ := max 2 (Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ)) + 1)`:
    - Small `Ico 2 (min (S_max + 1) D₀)`: each term `≤ 1 / 2`, sum `≤ D₀ ≤ 3 * x^{1/3} ≤ 3 * x^{3/8}` (`1 ≤ x`).
    - Dyadic `Ico (2^m * D₀) (min (S_max + 1) (2^(m+1) * D₀))`: on a nonempty block `Ico D B` (`D = 2^m * D₀ ≤ S_max ≤ 2 * √x`, `B ≤ 2 * D`),
      set `J := max 2 (Nat.floor ((D : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (x : ℝ)) + 1)`.
      Since `D ≥ D₀ > x^{1/3}`, `D^{3/2} > x^{1/2}`, so `D^{3/2}/√x < J ≤ 3 * D^{3/2}/√x`.
      Apply `hsaw` on `Ico D B` (`f d = x / d`, note `‖∑ e(h * x / d)‖` satisfies `h * x ≥ x ≥ D^2 / 4` since `D ≤ 2 * √x`!),
      use `T93.1` at `y = h * x` (`∑_{h=1}^{2J} (1/h) * (h * x / D^2) = 2 * J * x / D^2 ≤ 6 * √x / √D` and
      `∑_{h=1}^{2J} (1/h) * √(h * x / D) = √(x / D) * ∑_{h=1}^{2J} 1 / √h ≤ √(x / D) * (2 * √(2 * J)) ≤ 6 * x^{1/4} * D^{1/4}`!).
      Then sum over `m` by induction (`∑_{j=0}^{m-1} 2^{-j/2} ≤ 4` and `∑_{j=0}^{m-1} (2^j * D₀)^{1/4} ≤ 6 * (2^{m-1} * D₀)^{1/4} ≤ 12 * x^{1/8}`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma card_strip_le_of_diff {N : ℕ} {Δ : ℕ → ℝ} {y δ : ℝ} {D : ℕ}
    (hD_pos : 0 < (D : ℝ)) (hy_pos : 0 < y)
    (hδ_mul : δ * (4 * (D : ℝ) ^ 3 / y) = 4 * Real.sqrt ((D : ℝ) ^ 3 / y))
    (hΔ_diff : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N →
      ((j₂ - j₁ : ℕ) : ℝ) * (y / (4 * (D : ℝ) ^ 3)) ≤ Δ j₂ - Δ j₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Ico 0 N)
    (hS_diam : ∀ j₁ ∈ S, ∀ j₂ ∈ S, Δ j₂ - Δ j₁ ≤ δ) :
    (S.card : ℝ) ≤ 1 + 4 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
  by_cases hSne : S.Nonempty
  · set j₁ := S.min' hSne
    set j₂ := S.max' hSne
    have hj₁_mem : j₁ ∈ S := Finset.min'_mem S hSne
    have hj₂_mem : j₂ ∈ S := Finset.max'_mem S hSne
    have hj₁_le : j₁ ≤ j₂ := Finset.min'_le S j₂ hj₂_mem
    have hj₂_N : j₂ < N := (Finset.mem_Ico.mp (hS_sub hj₂_mem)).2
    have hsub_Icc : S ⊆ Finset.Icc j₁ j₂ := by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hcard_le : S.card ≤ j₂ - j₁ + 1 := by
      calc S.card ≤ (Finset.Icc j₁ j₂).card := Finset.card_le_card hsub_Icc
        _ = j₂ + 1 - j₁ := Nat.card_Icc j₁ j₂
        _ = j₂ - j₁ + 1 := by omega
    have hstep_le : ((j₂ - j₁ : ℕ) : ℝ) * (y / (4 * (D : ℝ) ^ 3)) ≤ δ :=
      (hΔ_diff hj₁_le hj₂_N).trans (hS_diam j₁ hj₁_mem j₂ hj₂_mem)
    have hdiff_le : ((j₂ - j₁ : ℕ) : ℝ) ≤ 4 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
      have hpos_step : 0 < y / (4 * (D : ℝ) ^ 3) := by positivity
      have hdiv := (le_div_iff₀ hpos_step).mpr hstep_le
      have hdiv_eq : δ / (y / (4 * (D : ℝ) ^ 3)) = δ * (4 * (D : ℝ) ^ 3 / y) := by
        field_simp [hy_pos.ne', hD_pos.ne']
      rw [hdiv_eq, hδ_mul] at hdiv
      exact hdiv
    have hcard_R : (S.card : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma norm_sum_e_bucket_middle_le {N k : ℕ} {δ : ℝ} (h hΔ_fn : ℕ → ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hΔ_succ : ∀ j, j < N → hΔ_fn j = h (j + 1) - h j)
    (hΔ_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N → hΔ_fn j₁ ≤ hΔ_fn j₂)
    (M : Finset ℕ)
    (hM_iff : ∀ j, j ∈ M ↔ j < N ∧ (k : ℝ) + δ ≤ hΔ_fn j ∧ hΔ_fn j ≤ (k : ℝ) + 1 - δ) :
    ‖∑ j ∈ M, Andrica.Vendor.e (h j)‖ ≤ 2 / δ := by
  by_cases hMne : M.Nonempty
  · set a_k := M.min' hMne
    set b_k := M.max' hMne + 1
    have ha_mem := (hM_iff a_k).mp (Finset.min'_mem M hMne)
    have hb_mem := (hM_iff (M.max' hMne)).mp (Finset.max'_mem M hMne)
    have hM_eq : M = Finset.Ico a_k b_k := by
      ext j
      rw [Finset.mem_Ico]
      constructor
      · intro hj
        exact ⟨Finset.min'_le M j hj, Nat.lt_succ_of_le (Finset.le_max' M j hj)⟩
      · rintro ⟨hja, hjb⟩
        have hj_le_max : j ≤ M.max' hMne := by omega
        have hj_N : j < N := lt_of_le_of_lt hj_le_max hb_mem.1
        have hΔ_lb : (k : ℝ) + δ ≤ hΔ_fn j := ha_mem.2.1.trans (hΔ_mono hja hj_N)
        have hΔ_ub : hΔ_fn j ≤ (k : ℝ) + 1 - δ := (hΔ_mono hj_le_max hb_mem.1).trans hb_mem.2.2
        exact (hM_iff j).mpr ⟨hj_N, hΔ_lb, hΔ_ub⟩
    let f_k : ℕ → ℝ := fun j ↦ h j - (k : ℝ) * (j : ℝ)
    have he_fk : ∀ j : ℕ, Andrica.Vendor.e (h j) = Andrica.Vendor.e (f_k j) := by
      intro j
      have hadd : h j = f_k j + ((k * j : ℤ) : ℝ) := by
        dsimp [f_k]
        push_cast
        ring
      rw [hadd, Andrica.Vendor.e_add, Andrica.Vendor.Prelim.LS.e_int, mul_one]
    rw [hM_eq, Finset.sum_congr rfl (fun j _ ↦ he_fk j)]
    have hmem_fk : ∀ j ∈ Finset.Ico a_k b_k,
        δ ≤ f_k (j + 1) - f_k j ∧ f_k (j + 1) - f_k j ≤ 1 - δ := by
      intro j hj
      rw [← hM_eq] at hj
      have hj_p := (hM_iff j).mp hj
      have hdiff : f_k (j + 1) - f_k j = hΔ_fn j - (k : ℝ) := by
        dsimp [f_k]
        rw [hΔ_succ j hj_p.1]
        push_cast
        ring
      rw [hdiff]
      exact ⟨by linarith [hj_p.2.1], by linarith [hj_p.2.2]⟩
    have hmono_fk : ∀ j ∈ Finset.Ico a_k (b_k - 1),
        f_k (j + 1) - f_k j ≤ f_k (j + 2) - f_k (j + 1) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1_mem : j + 1 ∈ M := by
        rw [hM_eq, Finset.mem_Ico]
        omega
      have hj1_N : j + 1 < N := ((hM_iff (j + 1)).mp hj1_mem).1
      have hj_N : j < N := by omega
      have h1 : f_k (j + 1) - f_k j = hΔ_fn j - (k : ℝ) := by
        dsimp [f_k]; rw [hΔ_succ j hj_N]; push_cast; ring
      have h2 : f_k (j + 2) - f_k (j + 1) = hΔ_fn (j + 1) - (k : ℝ) := by
        dsimp [f_k]; rw [hΔ_succ (j + 1) hj1_N]; push_cast; ring
      rw [h1, h2]
      linarith [hΔ_mono (Nat.le_succ j) hj1_N]
    exact norm_sum_e_le_kusmin_landau a_k b_k f_k hδ0 hδ1 hmem_fk hmono_fk
  · rw [Finset.not_nonempty_iff_eq_empty.mp hMne, Finset.sum_empty, norm_zero]
    positivity

private lemma norm_sum_three_pieces {ι : Type*} (A L M R : Finset ι) (g : ι → ℂ)
    (hsplit : ∑ j ∈ A, g j = (∑ j ∈ L, g j) + ((∑ j ∈ M, g j) + ∑ j ∈ R, g j))
    (bL bM bR : ℝ)
    (hL : ‖∑ j ∈ L, g j‖ ≤ bL)
    (hM : ‖∑ j ∈ M, g j‖ ≤ bM)
    (hR : ‖∑ j ∈ R, g j‖ ≤ bR) :
    ‖∑ j ∈ A, g j‖ ≤ bL + bM + bR := by
  rw [hsplit]
  calc ‖(∑ j ∈ L, g j) + ((∑ j ∈ M, g j) + ∑ j ∈ R, g j)‖
      ≤ ‖∑ j ∈ L, g j‖ + ‖(∑ j ∈ M, g j) + ∑ j ∈ R, g j‖ := norm_add_le _ _
    _ ≤ ‖∑ j ∈ L, g j‖ + (‖∑ j ∈ M, g j‖ + ‖∑ j ∈ R, g j‖) :=
        add_le_add le_rfl (norm_add_le _ _)
    _ ≤ bL + (bM + bR) := add_le_add hL (add_le_add hM hR)
    _ = bL + bM + bR := by ring

private lemma norm_sum_e_dyadic_bucket_le {N D k : ℕ} {y δ : ℝ} (h hΔ_fn : ℕ → ℝ)
    (hD_pos : 0 < (D : ℝ)) (hy_pos : 0 < y)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hinv_δ : 1 / δ = Real.sqrt ((D : ℝ) ^ 3 / y))
    (hgt4 : 4 < Real.sqrt ((D : ℝ) ^ 3 / y))
    (hδ_mul : δ * (4 * (D : ℝ) ^ 3 / y) = 4 * Real.sqrt ((D : ℝ) ^ 3 / y))
    (hΔ_succ : ∀ j, j < N → hΔ_fn j = h (j + 1) - h j)
    (hΔ_pos : ∀ j, j < N → 0 < hΔ_fn j)
    (hΔ_diff : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N →
      ((j₂ - j₁ : ℕ) : ℝ) * (y / (4 * (D : ℝ) ^ 3)) ≤ hΔ_fn j₂ - hΔ_fn j₁)
    (hΔ_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N → hΔ_fn j₁ ≤ hΔ_fn j₂) :
    ‖∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (hΔ_fn j) = k),
        Andrica.Vendor.e (h j)‖ ≤ 12 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
  let A_k := (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (hΔ_fn j) = k)
  let L_k := A_k.filter (fun j ↦ hΔ_fn j < (k : ℝ) + δ)
  let R_k' := A_k.filter (fun j ↦ ¬ hΔ_fn j < (k : ℝ) + δ)
  let M_k := R_k'.filter (fun j ↦ hΔ_fn j ≤ (k : ℝ) + 1 - δ)
  let R_k := R_k'.filter (fun j ↦ ¬ hΔ_fn j ≤ (k : ℝ) + 1 - δ)
  have hA_sub : A_k ⊆ Finset.Ico 0 N := Finset.filter_subset _ _
  have hL_sub : L_k ⊆ Finset.Ico 0 N := (Finset.filter_subset _ _).trans hA_sub
  have hR'_sub : R_k' ⊆ Finset.Ico 0 N := (Finset.filter_subset _ _).trans hA_sub
  have hR_sub : R_k ⊆ Finset.Ico 0 N := (Finset.filter_subset _ _).trans hR'_sub
  have hsplit : ∑ j ∈ A_k, Andrica.Vendor.e (h j) =
      (∑ j ∈ L_k, Andrica.Vendor.e (h j)) +
        ((∑ j ∈ M_k, Andrica.Vendor.e (h j)) + ∑ j ∈ R_k, Andrica.Vendor.e (h j)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not A_k (fun j ↦ hΔ_fn j < (k : ℝ) + δ)
      (fun j ↦ Andrica.Vendor.e (h j))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not R_k' (fun j ↦ hΔ_fn j ≤ (k : ℝ) + 1 - δ)
      (fun j ↦ Andrica.Vendor.e (h j))).symm
    exact h1.trans (congrArg ((∑ j ∈ L_k, Andrica.Vendor.e (h j)) + ·) h2)
  have hL_bd : ‖∑ j ∈ L_k, Andrica.Vendor.e (h j)‖ ≤ 1 + 4 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
    have hnorm : ‖∑ j ∈ L_k, Andrica.Vendor.e (h j)‖ ≤ (L_k.card : ℝ) := by
      calc ‖∑ j ∈ L_k, Andrica.Vendor.e (h j)‖
          ≤ ∑ j ∈ L_k, ‖Andrica.Vendor.e (h j)‖ := norm_sum_le _ _
        _ = (L_k.card : ℝ) := by simp [Andrica.Vendor.norm_e]
    refine hnorm.trans (card_strip_le_of_diff hD_pos hy_pos hδ_mul hΔ_diff L_k hL_sub ?_)
    intro j₁ hj₁ j₂ hj₂
    have hj₁A : j₁ ∈ A_k := (Finset.mem_filter.mp hj₁).1
    have hj₁N : j₁ < N := (Finset.mem_Ico.mp (hA_sub hj₁A)).2
    have hj₁_fl : Nat.floor (hΔ_fn j₁) = k := (Finset.mem_filter.mp hj₁A).2
    have hj₂_lt : hΔ_fn j₂ < (k : ℝ) + δ := (Finset.mem_filter.mp hj₂).2
    have hfl_le : (k : ℝ) ≤ hΔ_fn j₁ := by
      have := Nat.floor_le (hΔ_pos j₁ hj₁N).le
      rw [hj₁_fl] at this
      exact this
    linarith
  have hR_bd : ‖∑ j ∈ R_k, Andrica.Vendor.e (h j)‖ ≤ 1 + 4 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
    have hnorm : ‖∑ j ∈ R_k, Andrica.Vendor.e (h j)‖ ≤ (R_k.card : ℝ) := by
      calc ‖∑ j ∈ R_k, Andrica.Vendor.e (h j)‖
          ≤ ∑ j ∈ R_k, ‖Andrica.Vendor.e (h j)‖ := norm_sum_le _ _
        _ = (R_k.card : ℝ) := by simp [Andrica.Vendor.norm_e]
    refine hnorm.trans (card_strip_le_of_diff hD_pos hy_pos hδ_mul hΔ_diff R_k hR_sub ?_)
    intro j₁ hj₁ j₂ hj₂
    have hj₁_not : ¬ hΔ_fn j₁ ≤ (k : ℝ) + 1 - δ := (Finset.mem_filter.mp hj₁).2
    have hj₂R' : j₂ ∈ R_k' := (Finset.mem_filter.mp hj₂).1
    have hj₂A : j₂ ∈ A_k := (Finset.mem_filter.mp hj₂R').1
    have hj₂_fl : Nat.floor (hΔ_fn j₂) = k := (Finset.mem_filter.mp hj₂A).2
    have hj₂_lt : hΔ_fn j₂ < (k : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (hΔ_fn j₂)
      rw [hj₂_fl] at this
      exact this
    linarith
  have hM_iff : ∀ j, j ∈ M_k ↔ j < N ∧ (k : ℝ) + δ ≤ hΔ_fn j ∧ hΔ_fn j ≤ (k : ℝ) + 1 - δ := by
    intro j
    constructor
    · intro hj
      have hjM := Finset.mem_filter.mp hj
      have hjR' := Finset.mem_filter.mp hjM.1
      have hjA := Finset.mem_filter.mp hjR'.1
      have hjN := (Finset.mem_Ico.mp hjA.1).2
      exact ⟨hjN, by linarith [hjR'.2], hjM.2⟩
    · rintro ⟨hjN, hlb, hub⟩
      have hfl : Nat.floor (hΔ_fn j) = k := by
        rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
        exact ⟨by linarith, by linarith⟩
      have hjA : j ∈ A_k := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le j, hjN⟩, hfl⟩
      have hjR' : j ∈ R_k' := Finset.mem_filter.mpr ⟨hjA, by linarith⟩
      exact Finset.mem_filter.mpr ⟨hjR', hub⟩
  have hM_bd : ‖∑ j ∈ M_k, Andrica.Vendor.e (h j)‖ ≤ 2 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
    calc ‖∑ j ∈ M_k, Andrica.Vendor.e (h j)‖
        ≤ 2 / δ := norm_sum_e_bucket_middle_le h hΔ_fn hδ0 hδ1 hΔ_succ hΔ_mono M_k hM_iff
      _ = 2 * Real.sqrt ((D : ℝ) ^ 3 / y) := by rw [← hinv_δ]; ring
  have htot := norm_sum_three_pieces A_k L_k M_k R_k (fun j ↦ Andrica.Vendor.e (h j))
    hsplit _ _ _ hL_bd hM_bd hR_bd
  refine htot.trans (by linarith)

/-- **T93.1 (Two-Term Hyperbolic Exponential-Sum Bound via Kusmin–Landau)**:
For every dyadic block `1 ≤ D ≤ B ≤ 2 * D` and `y ≥ D ^ 2 / 4`,
`‖∑_{d ∈ Ico D B} e (y / d)‖ ≤ 16 * (y / D ^ 2) + 400 * √(y / D)`. -/
theorem norm_sum_e_div_dyadic_le {D B : ℕ} {y : ℝ}
    (hD : 1 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D) (hy : (D : ℝ) ^ 2 / 4 ≤ y) :
    ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))‖ ≤
      16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hy_pos : 0 < y := by nlinarith
  have hsqrt_nonneg : 0 ≤ 400 * Real.sqrt (y / (D : ℝ)) := by positivity
  by_cases htriv : B ≤ D ∨ D ≤ 4 ∨ (D : ℝ) ^ 3 / 16 ≤ y
  · have hnorm_card : ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))‖ ≤ ((B - D : ℕ) : ℝ) := by
      calc ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))‖
          ≤ ∑ d ∈ Finset.Ico D B, ‖Andrica.Vendor.e (y / (d : ℝ))‖ := norm_sum_le _ _
        _ = ((Finset.Ico D B).card : ℝ) := by simp [Andrica.Vendor.norm_e]
        _ = ((B - D : ℕ) : ℝ) := by rw [Nat.card_Ico]
    have hmain : ((B - D : ℕ) : ℝ) ≤ 16 * (y / (D : ℝ) ^ 2) := by
      rcases htriv with hBD | hD4 | hyA
      · have h0 : B - D = 0 := by omega
        rw [h0, Nat.cast_zero]
        positivity
      · have hBD_le : ((B - D : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : B - D ≤ D)
        have hD4_R : (D : ℝ) ≤ 4 := by exact_mod_cast hD4
        have h16 : (4 : ℝ) ≤ 16 * (y / (D : ℝ) ^ 2) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          nlinarith
        linarith
      · have hBD_le : ((B - D : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : B - D ≤ D)
        have hsq : (D : ℝ) ^ 2 ≠ 0 := by positivity
        have hD_le : (D : ℝ) ≤ 16 * (y / (D : ℝ) ^ 2) := by
          rw [← sub_nonneg]
          have : 16 * (y / (D : ℝ) ^ 2) - (D : ℝ) = (16 * y - (D : ℝ) ^ 3) / (D : ℝ) ^ 2 := by
            field_simp [hsq]
          rw [this]
          exact div_nonneg (by linarith) (by positivity)
        linarith
    linarith
  · push Not at htriv
    rcases htriv with ⟨hDB_lt, hD5', hy_lt⟩
    have hD5 : 5 ≤ D := by omega
    set N : ℕ := B - D
    let m : ℕ → ℝ := fun j ↦ max 1 ((B - 1 : ℝ) - (j : ℝ))
    let h : ℕ → ℝ := fun j ↦ y / m j
    let Δ : ℕ → ℝ := fun j ↦ h (j + 1) - h j
    have hm_eq : ∀ j : ℕ, j ≤ N → m j = (B - 1 : ℝ) - (j : ℝ) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      have hB_eq : (B : ℝ) = (D : ℝ) + (N : ℝ) := by exact_mod_cast (by omega : B = D + N)
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD5
      exact max_eq_right (by linarith)
    have hsum_refl :
        (∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))) =
          ∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h j) := by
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
        dsimp [h]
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
    have hΔ_eq : ∀ j : ℕ, j < N → Δ j = y / (m j * (m j - 1)) := by
      intro j hj
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD5
      have hm5 : 5 ≤ m j := by linarith [hm_ge j hj]
      dsimp [Δ, h]
      rw [hm_succ j hj]
      have hm0 : m j ≠ 0 := by linarith
      have hm_sub0 : m j - 1 ≠ 0 := by linarith
      field_simp [hm0, hm_sub0]
      ring
    have hΔ_pos : ∀ j : ℕ, j < N → 0 < Δ j := by
      intro j hj
      rw [hΔ_eq j hj]
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD5
      have hm5 : 5 ≤ m j := by linarith [hm_ge j hj]
      exact div_pos hy_pos (by nlinarith)
    have hΔ_ub : ∀ j : ℕ, j < N → Δ j ≤ 2 * y / (D : ℝ) ^ 2 := by
      intro j hj
      rw [hΔ_eq j hj]
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD5
      have hmD : (D : ℝ) ≤ m j := hm_ge j hj
      have hm_sub : (D : ℝ) / 2 ≤ m j - 1 := by linarith
      have hprod : (D : ℝ) ^ 2 / 2 ≤ m j * (m j - 1) := by nlinarith
      calc y / (m j * (m j - 1))
          ≤ y / ((D : ℝ) ^ 2 / 2) := div_le_div_of_nonneg_left hy_pos.le (by positivity) hprod
        _ = 2 * y / (D : ℝ) ^ 2 := by ring
    have hΔ_step : ∀ j : ℕ, j + 1 < N → y / (4 * (D : ℝ) ^ 3) ≤ Δ (j + 1) - Δ j := by
      intro j hj
      have hjN : j < N := by omega
      rw [hΔ_eq (j + 1) hj, hΔ_eq j hjN, hm_succ j hjN]
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD5
      have hm_ge_D1 : (D : ℝ) + 1 ≤ m j := by
        have := hm_ge (j + 1) hj
        rw [hm_succ j hjN] at this
        linarith
      have hm_lt_2D : m j < 2 * (D : ℝ) := hm_lt j hjN
      have hm0 : m j ≠ 0 := by linarith
      have hm1 : m j - 1 ≠ 0 := by linarith
      have hm2 : m j - 2 ≠ 0 := by linarith
      have hsub_eq : y / ((m j - 1) * (m j - 1 - 1)) - y / (m j * (m j - 1)) =
          2 * y / (m j * (m j - 1) * (m j - 2)) := by
        rw [show m j - 1 - 1 = m j - 2 by ring]
        field_simp [hm0, hm1, hm2]
        ring
      rw [hsub_eq]
      have hcub : m j * (m j - 1) * (m j - 2) ≤ 8 * (D : ℝ) ^ 3 := by
        have h2 : 0 ≤ m j - 1 := by linarith
        have h3 : 0 ≤ m j - 2 := by linarith
        have ha : m j ≤ 2 * (D : ℝ) := hm_lt_2D.le
        have hb : m j - 1 ≤ 2 * (D : ℝ) := by linarith
        have hc : m j - 2 ≤ 2 * (D : ℝ) := by linarith
        have hmul1 : m j * (m j - 1) ≤ (2 * (D : ℝ)) * (2 * (D : ℝ)) :=
          mul_le_mul ha hb h2 (by positivity)
        have hmul2 : m j * (m j - 1) * (m j - 2) ≤ (2 * (D : ℝ)) * (2 * (D : ℝ)) * (2 * (D : ℝ)) :=
          mul_le_mul hmul1 hc h3 (by positivity)
        linarith
      have h0_pos : 0 < m j := by linarith
      have h1_pos : 0 < m j - 1 := by linarith
      have h2_pos : 0 < m j - 2 := by linarith
      have hprod_pos : 0 < m j * (m j - 1) * (m j - 2) := mul_pos (mul_pos h0_pos h1_pos) h2_pos
      calc y / (4 * (D : ℝ) ^ 3)
          = 2 * y / (8 * (D : ℝ) ^ 3) := by ring
        _ ≤ 2 * y / (m j * (m j - 1) * (m j - 2)) :=
            div_le_div_of_nonneg_left (by positivity) hprod_pos hcub
    have hΔ_diff : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N →
        ((j₂ - j₁ : ℕ) : ℝ) * (y / (4 * (D : ℝ) ^ 3)) ≤ Δ j₂ - Δ j₁ := by
      intro j₁ j₂ hle hj₂
      induction j₂, hle using Nat.le_induction with
      | base => simp
      | succ k hle ih =>
        have hkN : k < N := by omega
        have hk1 : k + 1 - j₁ = (k - j₁) + 1 := by omega
        rw [hk1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [ih hkN, hΔ_step k hj₂]
    have hΔ_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N → Δ j₁ ≤ Δ j₂ := by
      intro j₁ j₂ hle hj₂
      have hnonneg : 0 ≤ ((j₂ - j₁ : ℕ) : ℝ) * (y / (4 * (D : ℝ) ^ 3)) := by positivity
      linarith [hΔ_diff hle hj₂]
    set δ : ℝ := Real.sqrt (y / (D : ℝ) ^ 3)
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr (div_pos hy_pos (by positivity))
    have hδ_lt : δ < 1 / 4 := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hδ1 : δ ≤ 1 / 2 := by linarith
    have hinv_δ : 1 / δ = Real.sqrt ((D : ℝ) ^ 3 / y) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]
    have hδ_mul : δ * (4 * (D : ℝ) ^ 3 / y) = 4 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
      have h1 : δ * ((D : ℝ) ^ 3 / y) = Real.sqrt ((D : ℝ) ^ 3 / y) := by
        dsimp [δ]
        have h2 : (y / (D : ℝ) ^ 3) * ((D : ℝ) ^ 3 / y) ^ 2 = (D : ℝ) ^ 3 / y := by
          field_simp [hy_pos.ne', hD_pos.ne']
        calc Real.sqrt (y / (D : ℝ) ^ 3) * ((D : ℝ) ^ 3 / y)
            = Real.sqrt (y / (D : ℝ) ^ 3) * Real.sqrt (((D : ℝ) ^ 3 / y) ^ 2) := by
                rw [Real.sqrt_sq (by positivity)]
          _ = Real.sqrt ((y / (D : ℝ) ^ 3) * ((D : ℝ) ^ 3 / y) ^ 2) :=
                (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt ((D : ℝ) ^ 3 / y) := by rw [h2]
      calc δ * (4 * (D : ℝ) ^ 3 / y) = 4 * (δ * ((D : ℝ) ^ 3 / y)) := by ring
        _ = 4 * Real.sqrt ((D : ℝ) ^ 3 / y) := by rw [h1]
    have hgt4 : 4 < Real.sqrt ((D : ℝ) ^ 3 / y) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [lt_div_iff₀ hy_pos]
      linarith
    set K : ℕ := Nat.floor (2 * y / (D : ℝ) ^ 2)
    have hmaps : ∀ j ∈ Finset.Ico 0 N, Nat.floor (Δ j) ∈ Finset.Icc 0 K := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_Icc]
      refine ⟨Nat.zero_le _, Nat.floor_mono (hΔ_ub j hj.2)⟩
    have hfib : (∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h j)) =
        ∑ k ∈ Finset.Icc 0 K,
          ∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ j) = k), Andrica.Vendor.e (h j) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    have hΔ_succ : ∀ j, j < N → Δ j = h (j + 1) - h j := fun _ _ ↦ rfl
    have hk_bound : ∀ k ∈ Finset.Icc 0 K,
        ‖∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ j) = k), Andrica.Vendor.e (h j)‖ ≤
          12 * Real.sqrt ((D : ℝ) ^ 3 / y) := by
      intro k _
      exact norm_sum_e_dyadic_bucket_le h Δ hD_pos hy_pos hδ0 hδ1 hinv_δ hgt4 hδ_mul
        hΔ_succ hΔ_pos hΔ_diff hΔ_mono
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 6 * y / (D : ℝ) ^ 2 := by
      have hK_le : (K : ℝ) ≤ 2 * y / (D : ℝ) ^ 2 := Nat.floor_le (by positivity)
      have h1_le : 1 ≤ 4 * y / (D : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsum_eq : 2 * y / (D : ℝ) ^ 2 + 4 * y / (D : ℝ) ^ 2 = 6 * y / (D : ℝ) ^ 2 := by ring
      push_cast
      linarith
    have hprod_sqrt : (y / (D : ℝ) ^ 2) * Real.sqrt ((D : ℝ) ^ 3 / y) = Real.sqrt (y / (D : ℝ)) := by
      have h1 : (y / (D : ℝ) ^ 2) * Real.sqrt ((D : ℝ) ^ 3 / y) =
          Real.sqrt ((y / (D : ℝ) ^ 2) ^ 2 * ((D : ℝ) ^ 3 / y)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [h1]
      congr 1
      field_simp [hy_pos.ne', hD_pos.ne']
    calc ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (y / (d : ℝ))‖
        = ‖∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h j)‖ := by rw [hsum_refl]
      _ = ‖∑ k ∈ Finset.Icc 0 K,
            ∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ j) = k),
              Andrica.Vendor.e (h j)‖ := by rw [hfib]
      _ ≤ ∑ k ∈ Finset.Icc 0 K,
            ‖∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ j) = k),
              Andrica.Vendor.e (h j)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 0 K, (12 * Real.sqrt ((D : ℝ) ^ 3 / y)) :=
            Finset.sum_le_sum hk_bound
      _ = ((K + 1 : ℕ) : ℝ) * (12 * Real.sqrt ((D : ℝ) ^ 3 / y)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            simp
      _ ≤ (6 * y / (D : ℝ) ^ 2) * (12 * Real.sqrt ((D : ℝ) ^ 3 / y)) :=
            mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ = 72 * ((y / (D : ℝ) ^ 2) * Real.sqrt ((D : ℝ) ^ 3 / y)) := by ring
      _ = 72 * Real.sqrt (y / (D : ℝ)) := by rw [hprod_sqrt]
      _ ≤ 400 * Real.sqrt (y / (D : ℝ)) := by
            have := Real.sqrt_nonneg (y / (D : ℝ))
            linarith
      _ ≤ 16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ)) := by
            have : 0 ≤ 16 * (y / (D : ℝ) ^ 2) := by positivity
            linarith

private lemma sqrt_pow_of_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    Real.sqrt (a ^ k) = (Real.sqrt a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih, pow_succ]

private lemma sum_inv_sqrt_le (K : ℕ) :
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

private lemma sum_geom_inv_sqrt_two_le (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / Real.sqrt 2) ^ m ≤ 4 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hr_nonneg : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
    have hsum_eq :
        (∑ x ∈ Finset.range M, (1 / Real.sqrt 2 : ℝ) ^ (x + 1)) =
          (1 / Real.sqrt 2 : ℝ) * ∑ x ∈ Finset.range M, (1 / Real.sqrt 2 : ℝ) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ']
    rw [hsum_eq]
    have h4r : 4 * (1 / Real.sqrt 2 : ℝ) ≤ 3 := by
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [mul_one_div, div_le_iff₀ hsq2_pos]
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hmul : (1 / Real.sqrt 2 : ℝ) * (∑ x ∈ Finset.range M, (1 / Real.sqrt 2 : ℝ) ^ x) ≤
        (1 / Real.sqrt 2 : ℝ) * 4 := mul_le_mul_of_nonneg_left ih hr_nonneg
    linarith

private lemma sum_geom_inv_fourth_root_two_le (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ m ≤ 7 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hr_nonneg : 0 ≤ (1 / Real.sqrt (Real.sqrt 2) : ℝ) := by positivity
    have hsum_eq :
        (∑ x ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ (x + 1)) =
          (1 / Real.sqrt (Real.sqrt 2) : ℝ) *
            ∑ x ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ']
    rw [hsum_eq]
    have h7r : 7 * (1 / Real.sqrt (Real.sqrt 2) : ℝ) ≤ 6 := by
      have hpos1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hpos2 : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hpos1
      rw [mul_one_div, div_le_iff₀ hpos2]
      have hle1 : (49 : ℝ) ≤ 36 * Real.sqrt 2 := by
        have hsq : (49 : ℝ) ^ 2 ≤ (36 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hle2 : (7 : ℝ) ^ 2 ≤ (6 * Real.sqrt (Real.sqrt 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hpos1.le]
        linarith
      nlinarith
    have hmul : (1 / Real.sqrt (Real.sqrt 2) : ℝ) *
          (∑ x ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ x) ≤
        (1 / Real.sqrt (Real.sqrt 2) : ℝ) * 7 := mul_le_mul_of_nonneg_left ih hr_nonneg
    linarith

private lemma sum_Ico_dyadic_prefix (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top) (g : ℕ → ℝ) (k : ℕ) :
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

private lemma abs_sum_sawtooth_dyadic_block_le
    (hsaw : ∀ (S : Finset ℕ) (f : ℕ → ℝ) {J : ℕ}, 2 ≤ J →
      |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
        200 * ((S.card : ℝ) / (J : ℝ)) +
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖)
    {x D B : ℕ} (hx : 7 ≤ x) (hD_pos_nat : 1 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hx_lt_D3 : (x : ℝ) < (D : ℝ) ^ 3)
    (hD_le_2sqrt : (D : ℝ) ≤ 2 * Real.sqrt (x : ℝ)) :
    |∑ d ∈ Finset.Ico D B, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      77000 * Real.sqrt ((x : ℝ) / (D : ℝ)) +
        1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsqrt_x_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hsqrt_D_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  set R : ℝ := (D : ℝ) * Real.sqrt (D : ℝ) / Real.sqrt (x : ℝ)
  have hR_gt_one : 1 < R := by
    dsimp [R]
    rw [one_lt_div hsqrt_x_pos]
    have hsq_eq : Real.sqrt ((D : ℝ) ^ 3) = (D : ℝ) * Real.sqrt (D : ℝ) := by
      rw [show (D : ℝ) ^ 3 = (D : ℝ) ^ 2 * (D : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hD_pos.le]
    rw [← hsq_eq]
    exact Real.sqrt_lt_sqrt hx_pos.le hx_lt_D3
  set J : ℕ := Nat.floor R + 1
  have hJ2 : 2 ≤ J := by
    have h1 : 1 ≤ Nat.floor R := Nat.le_floor hR_gt_one.le
    omega
  have hR_lt_J : R < (J : ℝ) := by
    dsimp [J]
    push_cast
    exact Nat.lt_floor_add_one R
  have hJ_le_2R : (J : ℝ) ≤ 2 * R := by
    dsimp [J]
    have hfl : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by positivity)
    push_cast
    linarith
  have hsaw_bd := hsaw (Finset.Ico D B) (fun d ↦ (x : ℝ) / (d : ℝ)) hJ2
  have hterm1 : 200 * (((Finset.Ico D B).card : ℝ) / (J : ℝ)) ≤
      200 * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
    have hcard_le : ((Finset.Ico D B).card : ℝ) ≤ (D : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : B - D ≤ D)
    have hD_div_J : (D : ℝ) / (J : ℝ) ≤ Real.sqrt ((x : ℝ) / (D : ℝ)) := by
      calc (D : ℝ) / (J : ℝ)
          ≤ (D : ℝ) / R := div_le_div_of_nonneg_left hD_pos.le (by linarith) hR_lt_J.le
        _ = Real.sqrt (x : ℝ) / Real.sqrt (D : ℝ) := by
            dsimp [R]
            field_simp [hD_pos.ne', hsqrt_D_pos.ne', hsqrt_x_pos.ne']
        _ = Real.sqrt ((x : ℝ) / (D : ℝ)) := (Real.sqrt_div hx_pos.le (D : ℝ)).symm
    have hdiv_le : ((Finset.Ico D B).card : ℝ) / (J : ℝ) ≤ (D : ℝ) / (J : ℝ) :=
      div_le_div_of_nonneg_right hcard_le (by positivity)
    linarith
  have hy_base : (D : ℝ) ^ 2 / 4 ≤ (x : ℝ) := by
    have hsq : (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (x : ℝ)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    rw [mul_pow, Real.sq_sqrt hx_pos.le] at hsq
    linarith
  have hsum_h_bd :
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))‖ ≤
          64 * Real.sqrt ((x : ℝ) / (D : ℝ)) +
            1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
    have hterm_h : ∀ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))‖ ≤
          16 * ((x : ℝ) / (D : ℝ) ^ 2) +
            400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hy_h : (D : ℝ) ^ 2 / 4 ≤ (h : ℝ) * (x : ℝ) := by
        calc (D : ℝ) ^ 2 / 4 ≤ (x : ℝ) := hy_base
          _ = 1 * (x : ℝ) := (one_mul _).symm
          _ ≤ (h : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_right h1_le_h hx_pos.le
      have hcongr :
          (∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))) =
            ∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (((h : ℝ) * (x : ℝ)) / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring_nf
      rw [hcongr]
      have hdy := norm_sum_e_div_dyadic_le hD_pos_nat hDB hB2 hy_h
      have hmul := mul_le_mul_of_nonneg_left hdy (by positivity : 0 ≤ 1 / (h : ℝ))
      have hrhs_eq :
          (1 / (h : ℝ)) * (16 * (((h : ℝ) * (x : ℝ)) / (D : ℝ) ^ 2) +
              400 * Real.sqrt (((h : ℝ) * (x : ℝ)) / (D : ℝ))) =
            16 * ((x : ℝ) / (D : ℝ) ^ 2) +
              400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
        have hsqrt_split : Real.sqrt (((h : ℝ) * (x : ℝ)) / (D : ℝ)) =
            Real.sqrt (h : ℝ) * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
          rw [mul_div_assoc, Real.sqrt_mul hh_pos.le]
        rw [hsqrt_split]
        have hsqrt_h_sq : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) :=
          Real.mul_self_sqrt hh_pos.le
        have hsqrt_h_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
        field_simp [hh_pos.ne', hD_pos.ne', hsqrt_h_pos.ne']
        calc Real.sqrt (h : ℝ) * ((h : ℝ) * 16 * (x : ℝ) +
                (D : ℝ) ^ 2 * 400 * Real.sqrt (h : ℝ) * Real.sqrt ((x : ℝ) / (D : ℝ)))
            = (h : ℝ) * (16 * (x : ℝ) * Real.sqrt (h : ℝ)) +
                (D : ℝ) ^ 2 * 400 * (Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ)) *
                  Real.sqrt ((x : ℝ) / (D : ℝ)) := by ring
          _ = (h : ℝ) * (16 * (x : ℝ) * Real.sqrt (h : ℝ) +
                (D : ℝ) ^ 2 * 400 * Real.sqrt ((x : ℝ) / (D : ℝ))) := by
              rw [hsqrt_h_sq]; ring
      linarith [hmul, hrhs_eq]
    have hsum1 :
        ∑ _h ∈ Finset.Icc 1 (2 * J), (16 * ((x : ℝ) / (D : ℝ) ^ 2)) ≤
          64 * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard_eq : 2 * J + 1 - 1 = 2 * J := by omega
      rw [hcard_eq, Nat.cast_mul, Nat.cast_ofNat]
      calc (2 * (J : ℝ)) * (16 * ((x : ℝ) / (D : ℝ) ^ 2))
          ≤ (2 * (2 * R)) * (16 * ((x : ℝ) / (D : ℝ) ^ 2)) := by
            gcongr
        _ = 64 * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
            dsimp [R]
            rw [Real.sqrt_div hx_pos.le (D : ℝ)]
            field_simp [hD_pos.ne', hsqrt_D_pos.ne', hsqrt_x_pos.ne']
            rw [Real.sq_sqrt hD_pos.le, Real.sq_sqrt hx_pos.le]
            ring
    have hsum2 :
        ∑ h ∈ Finset.Icc 1 (2 * J),
            (400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ))) ≤
          1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
      rw [← Finset.mul_sum]
      have hinv_bd : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ)) ≤
          4 * Real.sqrt R := by
        have h1 := sum_inv_sqrt_le (2 * J)
        have h2 : Real.sqrt ((2 * J : ℕ) : ℝ) ≤ Real.sqrt (4 * R) := by
          refine Real.sqrt_le_sqrt ?_
          push_cast
          linarith
        have h4R : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        linarith
      have hmul_bd :
          400 * Real.sqrt ((x : ℝ) / (D : ℝ)) *
              ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ)) ≤
            400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (4 * Real.sqrt R) :=
        mul_le_mul_of_nonneg_left hinv_bd (by positivity)
      have hprod_eq :
          400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (4 * Real.sqrt R) =
            1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
        have hinner : Real.sqrt ((x : ℝ) / (D : ℝ)) * Real.sqrt R =
            Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity : 0 ≤ (x : ℝ) / (D : ℝ))]
          have harg : ((x : ℝ) / (D : ℝ)) * R = Real.sqrt (x : ℝ) * Real.sqrt (D : ℝ) := by
            dsimp [R]
            have hx_sq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
              Real.mul_self_sqrt hx_pos.le
            field_simp [hD_pos.ne', hsqrt_x_pos.ne']
            nlinarith [hx_sq]
          rw [harg, Real.sqrt_mul (Real.sqrt_nonneg _)]
        calc 400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (4 * Real.sqrt R)
            = 1600 * (Real.sqrt ((x : ℝ) / (D : ℝ)) * Real.sqrt R) := by ring
          _ = 1600 * (Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ))) := by
              rw [hinner]
          _ = 1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by ring
      linarith
    calc ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))‖
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
            (16 * ((x : ℝ) / (D : ℝ) ^ 2) +
              400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ))) :=
          Finset.sum_le_sum hterm_h
      _ = (∑ _h ∈ Finset.Icc 1 (2 * J), 16 * ((x : ℝ) / (D : ℝ) ^ 2)) +
            ∑ h ∈ Finset.Icc 1 (2 * J),
              400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ 64 * Real.sqrt ((x : ℝ) / (D : ℝ)) +
            1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) :=
          add_le_add hsum1 hsum2
  linarith

private lemma abs_sum_sawtooth_div_le
    (hsaw : ∀ (S : Finset ℕ) (f : ℕ → ℝ) {J : ℕ}, 2 ≤ J →
      |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
        200 * ((S.card : ℝ) / (J : ℝ)) +
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖)
    {x S_max : ℕ} (hx : 7 ≤ x) (hS : (S_max : ℝ) ≤ 2 * Real.sqrt (x : ℝ)) :
    |∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      27188002 * (x : ℝ) ^ (3 / 8 : ℝ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  set D₀ : ℕ := Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ)) + 1
  have hx13_ge1 : 1 ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
  have hD₀_ge2 : 2 ≤ D₀ := by
    have h1 : 1 ≤ Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ)) := Nat.le_floor hx13_ge1
    omega
  have hx13_lt_D₀ : (x : ℝ) ^ (1 / 3 : ℝ) < (D₀ : ℝ) := by
    dsimp [D₀]
    push_cast
    exact Nat.lt_floor_add_one _
  have hD₀_le_2x13 : (D₀ : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [D₀]
    have hfl : (Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (by positivity)
    push_cast
    linarith
  have hx13_le_x38 : (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
  have hsmall_bd : ∀ B_s : ℕ, B_s ≤ D₀ →
      |∑ d ∈ Finset.Ico 2 B_s, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        2 * (x : ℝ) ^ (3 / 8 : ℝ) := by
    intro B_s hBs
    have hterm_bd : ∀ d ∈ Finset.Ico 2 B_s, |Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2| ≤ 1 / 2 := by
      intro d _
      have h0 : 0 ≤ Int.fract ((x : ℝ) / (d : ℝ)) := Int.fract_nonneg _
      have h1 : Int.fract ((x : ℝ) / (d : ℝ)) < 1 := Int.fract_lt_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |∑ d ∈ Finset.Ico 2 B_s, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)|
        ≤ ∑ d ∈ Finset.Ico 2 B_s, |Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Ico 2 B_s, (1 / 2 : ℝ) := Finset.sum_le_sum hterm_bd
      _ = ((Finset.Ico 2 B_s).card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((B_s - 2 : ℕ) : ℝ) * (1 / 2) := by rw [Nat.card_Ico]
      _ ≤ (D₀ : ℝ) := by
          have h1 : ((B_s - 2 : ℕ) : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (by omega : B_s - 2 ≤ D₀)
          have h2 : 0 ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀
          linarith
      _ ≤ 2 * (x : ℝ) ^ (1 / 3 : ℝ) := hD₀_le_2x13
      _ ≤ 2 * (x : ℝ) ^ (3 / 8 : ℝ) := by linarith
  by_cases hS_lt_D₀ : S_max + 1 ≤ D₀
  · exact (hsmall_bd (S_max + 1) hS_lt_D₀).trans (by
      have : 0 ≤ (x : ℝ) ^ (3 / 8 : ℝ) := by positivity
      linarith)
  · have hD₀_le_S : D₀ ≤ S_max := by omega
    have hsplit :
        ∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2) =
          (∑ d ∈ Finset.Ico 2 D₀, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)) +
            ∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2) :=
      (Finset.sum_Ico_consecutive _ hD₀_ge2 (by omega : D₀ ≤ S_max + 1)).symm
    set q : ℕ := S_max / D₀
    have hq_pos : 1 ≤ q := Nat.div_pos hD₀_le_S (by omega)
    set k : ℕ := Nat.log 2 q
    set M : ℕ := k + 1
    have h2k_le_q : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have hq_lt_2M : q < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) q
    have h2kD₀_le_S : 2 ^ k * D₀ ≤ S_max := by
      calc 2 ^ k * D₀ ≤ q * D₀ := Nat.mul_le_mul_right D₀ h2k_le_q
        _ ≤ S_max := Nat.div_mul_le_self S_max D₀
    have hS1_le_2MD₀ : S_max + 1 ≤ 2 ^ M * D₀ := by
      have h1 : S_max < (q + 1) * D₀ := by
        have hdm := Nat.div_add_mod S_max D₀
        have hmod := Nat.mod_lt S_max (by omega : 0 < D₀)
        rw [show S_max / D₀ = q from rfl] at hdm
        nlinarith
      have h2 : (q + 1) * D₀ ≤ 2 ^ M * D₀ := Nat.mul_le_mul_right D₀ hq_lt_2M
      omega
    have hdyadic := sum_Ico_dyadic_prefix D₀ (S_max + 1) (by omega)
      (fun d ↦ Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2) M
    rw [min_eq_left hS1_le_2MD₀] at hdyadic
    have hblock_bd : ∀ m ∈ Finset.range M,
        |∑ d ∈ Finset.Ico (min (S_max + 1) (2 ^ m * D₀))
              (min (S_max + 1) (2 ^ (m + 1) * D₀)),
            (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
          77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ)) * (1 / Real.sqrt 2) ^ m +
            1920000 * Real.sqrt (Real.sqrt (x : ℝ)) *
              Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hm_le_k : m ≤ k := by omega
      have hDm_le_S : 2 ^ m * D₀ ≤ S_max := by
        calc 2 ^ m * D₀ ≤ 2 ^ k * D₀ :=
              Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) hm_le_k)
          _ ≤ S_max := h2kD₀_le_S
      rw [min_eq_right (by omega : 2 ^ m * D₀ ≤ S_max + 1)]
      set D := 2 ^ m * D₀
      set B := min (S_max + 1) (2 ^ (m + 1) * D₀)
      have hD1 : 1 ≤ D := by
        dsimp [D]
        exact Nat.succ_le_of_lt (mul_pos (pow_pos (by norm_num) m) (by omega))
      have hDB : D ≤ B := by
        refine le_min (by omega) ?_
        exact Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
      have hB2 : B ≤ 2 * D := by
        refine (min_le_right _ _).trans_eq ?_
        dsimp [D]
        ring
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hD₀_le_D : (D₀ : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) m) : D₀ ≤ D)
      have hx_lt_D3 : (x : ℝ) < (D : ℝ) ^ 3 := by
        have h1 : (x : ℝ) = ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          norm_num
        rw [h1]
        have hlt_D : (x : ℝ) ^ (1 / 3 : ℝ) < (D : ℝ) := lt_of_lt_of_le hx13_lt_D₀ hD₀_le_D
        exact pow_lt_pow_left₀ hlt_D (by positivity) (by norm_num)
      have hD_le_2sqrt : (D : ℝ) ≤ 2 * Real.sqrt (x : ℝ) :=
        (Nat.cast_le.mpr hDm_le_S).trans hS
      have hblk := abs_sum_sawtooth_dyadic_block_le hsaw hx hD1 hDB hB2 hx_lt_D3 hD_le_2sqrt
      have hsqrt_xD : Real.sqrt ((x : ℝ) / (D : ℝ)) =
          Real.sqrt ((x : ℝ) / (D₀ : ℝ)) * (1 / Real.sqrt 2) ^ m := by
        have hD_eq : (D : ℝ) = (2 : ℝ) ^ m * (D₀ : ℝ) := by dsimp [D]; push_cast; ring
        rw [hD_eq, mul_comm ((2 : ℝ) ^ m) (D₀ : ℝ), div_mul_eq_div_div,
          Real.sqrt_div (by positivity), sqrt_pow_of_nonneg (by norm_num) m,
          div_eq_mul_inv, one_div, ← inv_pow]
      have hD_rel : (D : ℝ) * (2 : ℝ) ^ (k - m) ≤ (S_max : ℝ) := by
        have hk_eq : k = m + (k - m) := (Nat.add_sub_cancel' hm_le_k).symm
        have hnat : D * 2 ^ (k - m) ≤ S_max := by
          calc D * 2 ^ (k - m) = 2 ^ m * D₀ * 2 ^ (k - m) := rfl
            _ = (2 ^ m * 2 ^ (k - m)) * D₀ := by ring
            _ = 2 ^ k * D₀ := by rw [← pow_add, ← hk_eq]
            _ ≤ S_max := h2kD₀_le_S
        exact_mod_cast hnat
      have hsqrt4_D : Real.sqrt (Real.sqrt (D : ℝ)) ≤
          Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m) := by
        have h1 : Real.sqrt (D : ℝ) * (Real.sqrt 2) ^ (k - m) ≤ Real.sqrt (S_max : ℝ) := by
          rw [← sqrt_pow_of_nonneg (by norm_num) (k - m), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by simpa [Nat.cast_pow] using hD_rel)
        have h2 : Real.sqrt (Real.sqrt (D : ℝ)) * (Real.sqrt (Real.sqrt 2)) ^ (k - m) ≤
            Real.sqrt (Real.sqrt (S_max : ℝ)) := by
          rw [← sqrt_pow_of_nonneg (Real.sqrt_nonneg _) (k - m),
            ← Real.sqrt_mul (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt h1
        have hpow_pos : 0 < (Real.sqrt (Real.sqrt 2)) ^ (k - m) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
        exact h2
      rw [hsqrt_xD] at hblk
      have hmul2 : 1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) ≤
          1920000 * Real.sqrt (Real.sqrt (x : ℝ)) *
            (Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) :=
        mul_le_mul_of_nonneg_left hsqrt4_D (by positivity)
      linarith
    have hsqrt_xD₀_le : Real.sqrt ((x : ℝ) / (D₀ : ℝ)) ≤ (x : ℝ) ^ (3 / 8 : ℝ) := by
      have hdiv_le : (x : ℝ) / (D₀ : ℝ) ≤ (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_left hx_pos.le (by positivity) hx13_lt_D₀.le
      have hpow_eq : (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) = (x : ℝ) ^ (2 / 3 : ℝ) := by
        calc (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ)
            = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (-(1 / 3 : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
          _ = (x : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add hx_pos]
              norm_num
      have hsqrt_le : Real.sqrt ((x : ℝ) / (D₀ : ℝ)) ≤ Real.sqrt ((x : ℝ) ^ (2 / 3 : ℝ)) :=
        Real.sqrt_le_sqrt (hdiv_le.trans_eq hpow_eq)
      have hsqrt_eq : Real.sqrt ((x : ℝ) ^ (2 / 3 : ℝ)) = (x : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
        norm_num
      exact hsqrt_le.trans (hsqrt_eq.le.trans hx13_le_x38)
    have hSmax_root4 : Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ)) ≤
        2 * (x : ℝ) ^ (3 / 8 : ℝ) := by
      have hS_le : Real.sqrt (Real.sqrt (S_max : ℝ)) ≤
          Real.sqrt (Real.sqrt (2 : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ))) := by
        rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hS)
      have hsqrt4_2 : Real.sqrt (Real.sqrt (2 : ℝ)) ≤ 2 := by
        have h1 : Real.sqrt (2 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : Real.sqrt (Real.sqrt (2 : ℝ)) ≤ Real.sqrt (2 : ℝ) :=
          Real.sqrt_le_sqrt h1
        linarith
      have hx_38 : Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ))) =
          (x : ℝ) ^ (3 / 8 : ℝ) := by
        simp_rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
        rw [← Real.rpow_add hx_pos]
        norm_num
      calc Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ))
          ≤ Real.sqrt (Real.sqrt (x : ℝ)) *
              (Real.sqrt (Real.sqrt (2 : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ)))) :=
            mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ ≤ Real.sqrt (Real.sqrt (x : ℝ)) * (2 * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ)))) := by
            gcongr
        _ = 2 * (Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ)))) := by
            ring
        _ = 2 * (x : ℝ) ^ (3 / 8 : ℝ) := by rw [hx_38]
    have hsum_refl :
        (∑ m ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) =
          ∑ j ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ j := by
      refine Finset.sum_nbij' (fun m ↦ k - m) (fun j ↦ k - j) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro m hm; rw [Finset.mem_range] at hm; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro _ _; rfl
    have hdyadic_abs :
        |∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
          27188000 * (x : ℝ) ^ (3 / 8 : ℝ) := by
      calc |∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)|
          = |∑ m ∈ Finset.range M,
              ∑ d ∈ Finset.Ico (min (S_max + 1) (2 ^ m * D₀))
                    (min (S_max + 1) (2 ^ (m + 1) * D₀)),
                  (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| := by rw [hdyadic]
        _ ≤ ∑ m ∈ Finset.range M,
              |∑ d ∈ Finset.Ico (min (S_max + 1) (2 ^ m * D₀))
                    (min (S_max + 1) (2 ^ (m + 1) * D₀)),
                  (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range M,
              (77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ)) * (1 / Real.sqrt 2) ^ m +
                1920000 * Real.sqrt (Real.sqrt (x : ℝ)) *
                  Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) :=
            Finset.sum_le_sum hblock_bd
        _ = (77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ))) *
                (∑ m ∈ Finset.range M, (1 / Real.sqrt 2) ^ m) +
              (1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ))) *
                (∑ m ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (77000 * (x : ℝ) ^ (3 / 8 : ℝ)) * 4 +
              (1920000 * (2 * (x : ℝ) ^ (3 / 8 : ℝ))) * 7 := by
            rw [hsum_refl]
            have hg1 := sum_geom_inv_sqrt_two_le M
            have hg2 := sum_geom_inv_fourth_root_two_le M
            have hA : 77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ)) ≤ 77000 * (x : ℝ) ^ (3 / 8 : ℝ) :=
              by linarith
            have hB : 1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ)) ≤
                1920000 * (2 * (x : ℝ) ^ (3 / 8 : ℝ)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hSmax_root4 (by norm_num)
            have htermA : (77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ))) *
                  (∑ m ∈ Finset.range M, (1 / Real.sqrt 2) ^ m) ≤
                (77000 * (x : ℝ) ^ (3 / 8 : ℝ)) * 4 :=
              mul_le_mul hA hg1 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            have htermB : (1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ))) *
                  (∑ j ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ j) ≤
                (1920000 * (2 * (x : ℝ) ^ (3 / 8 : ℝ))) * 7 :=
              mul_le_mul hB hg2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            linarith
        _ = 27188000 * (x : ℝ) ^ (3 / 8 : ℝ) := by ring
    have hsmall := hsmall_bd D₀ le_rfl
    calc |∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)|
        = |(∑ d ∈ Finset.Ico 2 D₀, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)) +
            ∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| := by
          rw [hsplit]
      _ ≤ |∑ d ∈ Finset.Ico 2 D₀, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| +
            |∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| :=
          abs_add_le _ _
      _ ≤ 2 * (x : ℝ) ^ (3 / 8 : ℝ) + 27188000 * (x : ℝ) ^ (3 / 8 : ℝ) :=
          add_le_add hsmall hdyadic_abs
      _ = 27188002 * (x : ℝ) ^ (3 / 8 : ℝ) := by ring

/-- **T93.2 (Unconditional `O(p_n^{3/8})` Bound on `andricaDivisorFracSum`)**:
Given the finite sawtooth trigonometric bound (`T92`), there exists an explicit constant `C > 0`
such that `|andricaDivisorFracSum n| ≤ C * p_n ^ (3 / 8)` for all `n` with `7 ≤ nthPrime n`. -/
theorem exists_abs_andricaDivisorFracSum_le_rpow_three_eighths_of_sawtooth
    (hsaw : ∀ (S : Finset ℕ) (f : ℕ → ℝ) {J : ℕ}, 2 ≤ J →
      |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
        200 * ((S.card : ℝ) / (J : ℝ)) +
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      |andricaDivisorFracSum n| ≤ C * (nthPrime n : ℝ) ^ (3 / 8 : ℝ) := by
  refine ⟨81564006, by norm_num, fun n hp7 ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set s := Nat.sqrt p
  set S_max := s + 1
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
  have hp_le_U : p ≤ U := by omega
  have hU7 : 7 ≤ U := by omega
  have hS_p : (S_max : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hs_le : (s : ℝ) ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hs_sq)
    have hnat : S_max ≤ 2 * s := by omega
    have hR : (S_max : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hnat
    linarith
  have hS_U : (S_max : ℝ) ≤ 2 * Real.sqrt (U : ℝ) :=
    hS_p.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hp_le_U)) (by norm_num))
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := Nat.floor_le (by positivity)
    have hsqrt_le : 2 * Real.sqrt (p : ℝ) + 1 ≤ (p : ℝ) := by
      have hp7R : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hU_R : (U : ℝ) = (p : ℝ) + 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast hU_eq
    linarith
  have hfrac_eq : andricaDivisorFracSum n =
      (∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((U : ℝ) / (d : ℝ)) - 1 / 2)) -
        ∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((p : ℝ) / (d : ℝ)) - 1 / 2) := by
    unfold andricaDivisorFracSum
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
    ring
  have hbd_U := abs_sum_sawtooth_div_le hsaw hU7 hS_U
  have hbd_p := abs_sum_sawtooth_div_le hsaw hp7 hS_p
  have hU_rpow : (U : ℝ) ^ (3 / 8 : ℝ) ≤ 2 * (p : ℝ) ^ (3 / 8 : ℝ) := by
    calc (U : ℝ) ^ (3 / 8 : ℝ)
        ≤ (2 * (p : ℝ)) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hU_le_2p (by norm_num)
      _ = (2 : ℝ) ^ (3 / 8 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) :=
          Real.mul_rpow (by norm_num) hp_pos.le
      _ ≤ 2 * (p : ℝ) ^ (3 / 8 : ℝ) := by
          have h2_le : (2 : ℝ) ^ (3 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2_le
          exact mul_le_mul_of_nonneg_right h2_le (by positivity)
  rw [hfrac_eq]
  calc |(∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((U : ℝ) / (d : ℝ)) - 1 / 2)) -
          ∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((p : ℝ) / (d : ℝ)) - 1 / 2)|
      ≤ |∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((U : ℝ) / (d : ℝ)) - 1 / 2)| +
          |∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((p : ℝ) / (d : ℝ)) - 1 / 2)| :=
        abs_sub _ _
    _ ≤ 27188002 * (U : ℝ) ^ (3 / 8 : ℝ) + 27188002 * (p : ℝ) ^ (3 / 8 : ℝ) :=
        add_le_add hbd_U hbd_p
    _ ≤ 27188002 * (2 * (p : ℝ) ^ (3 / 8 : ℝ)) + 27188002 * (p : ℝ) ^ (3 / 8 : ℝ) := by
        linarith
    _ = 81564006 * (p : ℝ) ^ (3 / 8 : ℝ) := by ring

/-- **T93.3 (Power-Saving `O(p_n^{3/8})` Short-Interval Dirichlet Divisor Theorem Reduction)**:
Combines `T93.2` with `abs_sum_card_divisors_sub_mainTerm_le_abs_frac` (`T89.2`). -/
theorem exists_abs_sum_card_divisors_sub_mainTerm_rpow_three_eighths_of_sawtooth
    (hsaw : ∀ (S : Finset ℕ) (f : ℕ → ℝ) {J : ℕ}, 2 ≤ J →
      |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
        200 * ((S.card : ℝ) / (J : ℝ)) +
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      |(∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) -
          (andricaSpan n : ℝ) * (Real.log (nthPrime n : ℝ) + 2 * Real.eulerMascheroniConstant)| ≤
        C * (nthPrime n : ℝ) ^ (3 / 8 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_andricaDivisorFracSum_le_rpow_three_eighths_of_sawtooth hsaw
  refine ⟨2 * C₁ + 20, by linarith, fun n hp7 ↦ ?_⟩
  have hT89 := abs_sum_card_divisors_sub_mainTerm_le_abs_frac hp7
  have hfrac := hC₁ n hp7
  have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast (by omega : 1 ≤ nthPrime n)
  have hrpow1 : (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) :=
    Real.one_le_rpow hp1 (by norm_num)
  calc |(∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) -
          (andricaSpan n : ℝ) * (Real.log (nthPrime n : ℝ) + 2 * Real.eulerMascheroniConstant)|
      ≤ 2 * |andricaDivisorFracSum n| + 20 := hT89
    _ ≤ 2 * (C₁ * (nthPrime n : ℝ) ^ (3 / 8 : ℝ)) + 20 * (nthPrime n : ℝ) ^ (3 / 8 : ℝ) := by
        linarith
    _ = (2 * C₁ + 20) * (nthPrime n : ℝ) ^ (3 / 8 : ℝ) := by ring


/-- **T93.4 (Unconditional `O(p_n^{3/8})` Power-Saving Bound on `andricaDivisorFracSum`)**:
Combines `exists_abs_andricaDivisorFracSum_le_rpow_three_eighths_of_sawtooth` with `T92`
(`abs_sum_fract_sub_half_le_trig_sum`), eliminating all unproven hypotheses! -/
theorem exists_abs_andricaDivisorFracSum_le_rpow_three_eighths :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      |andricaDivisorFracSum n| ≤ C * (nthPrime n : ℝ) ^ (3 / 8 : ℝ) :=
  exists_abs_andricaDivisorFracSum_le_rpow_three_eighths_of_sawtooth
    (fun S f {_} hJ ↦ abs_sum_fract_sub_half_le_trig_sum S f hJ)

/-- **T93.5 (Unconditional `O(p_n^{3/8})` Short-Interval Dirichlet Divisor Theorem at the Andrica Scale)**:
For all `n : ℕ` with `7 ≤ nthPrime n`, `∑_{m ∈ I_n} τ(m) = H * (log p_n + 2γ) + O(p_n^{3/8})` unconditionally! -/
theorem exists_abs_sum_card_divisors_sub_mainTerm_rpow_three_eighths :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      |(∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) -
          (andricaSpan n : ℝ) * (Real.log (nthPrime n : ℝ) + 2 * Real.eulerMascheroniConstant)| ≤
        C * (nthPrime n : ℝ) ^ (3 / 8 : ℝ) :=
  exists_abs_sum_card_divisors_sub_mainTerm_rpow_three_eighths_of_sawtooth
    (fun S f {_} hJ ↦ abs_sum_fract_sub_half_le_trig_sum S f hJ)

end Andrica
