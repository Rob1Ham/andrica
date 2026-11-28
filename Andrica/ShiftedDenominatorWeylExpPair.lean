import Andrica.WeylOneSixthExpPair

/-!
# Task `T171` — Shifted-Denominator All-Scale `(1 / 6, 2 / 3)` Weyl–Kusmin–Landau Exponential-Sum Theorem

Isolated Neon proof task (`Andrica/Tasks/T171_ShiftedDenominatorWeylExpPair.lean`).
Read `Andrica/WeylOneSixthExpPair.lean` (`T111` — COMPLETE BLUEPRINT! Read lines `80–1081` carefully!),
`Andrica/SmoothTypeISubThreeQuarters.lean` (`T102.1`: lines `72–175`), and
`Andrica/HyperbolicKusminLandauDivisor.lean` (`T93.1`: lines `85–420`) first!

Gate-0 verified with **`0` algebraic/step/bound violations across all `(D, B, α, y)` (`max empirical ratio = 0.000804`)** in
`research/scratch/wave37_gate0_t171_t174.py`:
Generalizes `T102.1`, `T93.1`, and `T111.1`–`T111.2` from integer denominators `(b : ℝ)` to **arbitrary shifted real
denominators `(b : ℝ) + α` across all `0 ≤ α ≤ 1`** (`in particular α = 1 / 4` and `α = 3 / 4` for `b = 4 * q + 1` and
`b = 4 * q + 3` in the `χ_{-4}`-twisted Type-I Vaughan sums of `T172`!):

Exact Step-by-Step Proof Blueprint (`ZERO Real.log` Needed!):
1. **`T171.1` (`norm_sum_e_shifted_div_dyadic_sub_quarter_sq_le`)**:
   - Follow `Andrica/SmoothTypeISubThreeQuarters.lean` lines `75–175` verbatim, replacing `m j` with
     `m (j : ℕ) : ℝ := max 1 ((B - 1 : ℝ) - (j : ℝ) + α)`.
   - Since `5 ≤ D`, `D < B ≤ 2 * D`, and `0 ≤ α ≤ 1`:
     * For `j ≤ N` (`N := B - D`), `(B - 1 : ℝ) - (j : ℝ) + α ≥ (D - 1 : ℝ) + 0 ≥ 4 ≥ 1`, so `m j = (B - 1 : ℝ) - (j : ℝ) + α`.
     * At `b ∈ Finset.Ico D B`, `m (B - 1 - b) = (b : ℝ) + α`!
     * For `j < N`: `(D : ℝ) ≤ m j` AND `m j ≤ 2 * (D : ℝ)` (`since B - 1 ≤ 2 * D - 1` and `α ≤ 1`, `(2 * D - 1) + 1 = 2 * D`!).
     * Notice `m j * (m j - 1) ≤ (2 * D) * (2 * D) = 4 * D ^ 2` and `m j * (m j - 1) ≥ D * (D - 1) ≥ (4 / 5) * D ^ 2`
       ONLY used `m j ≤ 2 * D` (`never strict <`), so `norm_sum_e_le_kusmin_landau` gives **`≤ 8 * ((D : ℝ) ^ 2 / y)`** identically!
2. **`T171.2` (`norm_sum_e_shifted_div_dyadic_le`)**:
   - Follow `Andrica/HyperbolicKusminLandauDivisor.lean` lines `289–420` verbatim (`note 5 ≤ D` is already assumed in `T171.2`!),
     using `m (j : ℕ) : ℝ := max 1 ((B - 1 : ℝ) - (j : ℝ) + α)`.
   - Again `(D : ℝ) ≤ m j ≤ 2 * (D : ℝ)` for `j < N`, and for `j + 1 < N`, `(D : ℝ) + 1 ≤ m j` (`so m j - 2 ≥ D - 1 ≥ 4 > 0`).
   - Check `(m j + 1?)` no, `1 / ((m j - 1) * (m j - 2)) - 1 / (m j * (m j - 1)) = 2 / (m j * (m j - 1) * (m j - 2)) ≥ 2 / (2 * D) ^ 3 = 1 / (4 * D ^ 3)`
     ONLY used `m j ≤ 2 * D`! Multi-piece Kusmin–Landau gives **`≤ 16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))`** identically!
3. **`T171.3` (`norm_sum_e_shifted_div_dyadic_weyl_one_sixth_all_pos_le`)**:
   - Follow `Andrica/WeylOneSixthExpPair.lean` lines `306–1060` verbatim!
   - Crucial observation verified in Gate-0: in `shifted_prod_pf_bounds` (`line 318`) and `shifted_prod_pf_step` (`line 392`),
     replace `(hx2D : x < 2 * D)` by **`(hx2D : x ≤ 2 * D)`** — every single line of their proofs ONLY used `x ≤ 2 * D`!
   - Prove `private lemma norm_sum_e_shifted_prod_alpha_le` for `e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))`
     by setting `m (j : ℕ) : ℝ := max 2 ((B' - 1 : ℝ) - (j : ℝ) + α)` (`for j < N := B' - D`, `(D : ℝ) ≤ m j ≤ 2 * (D : ℝ)`,
     and for `j + 1 < N`, `(D : ℝ) + 1 ≤ m j`)!
   - Apply `weyl_diff_norm_sq_le D L Q hL1 hQ1 (fun n ↦ y / ((n : ℝ) + α))` (`T96.1`), noticing
     `y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α) = -(((q : ℝ) * y) / (((n : ℝ) + α) * (((n : ℝ) + α) + (q : ℝ))))`,
     conjugate via `Andrica.Vendor.conj_e`, and combine Regimes 1–4 using `T171.1` and `T171.2`!
4. **`T171.4` (`norm_sum_shifted_typeI_weyl_one_sixth_all_pos_le` — 12 lines)**:
   - Identical to `T111.2` (`WeylOneSixthExpPair.lean` lines `1064–1080`), applying `norm_sum_mul_mono_le` with `T171.3`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T171.1 (Shifted-Denominator Sub-Quarter-Square Single-Piece Kusmin–Landau Bound)**:
For `5 ≤ D ≤ B ≤ 2 * D`, `0 < y ≤ D^2 / 4`, and `0 ≤ α ≤ 1`,
`‖∑_{b ∈ Ico D B} e(y / (b + α))‖ ≤ 8 * (D^2 / y)`. -/
theorem norm_sum_e_shifted_div_dyadic_sub_quarter_sq_le {D B : ℕ} {y α : ℝ}
    (hD : 5 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hy0 : 0 < y) (hy : y ≤ (D : ℝ) ^ 2 / 4) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤
      8 * ((D : ℝ) ^ 2 / y) := by
  let _ := hDB
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  by_cases hBD : B ≤ D
  · rw [Finset.Ico_eq_empty_of_le hBD, Finset.sum_empty, norm_zero]
    positivity
  · have hDB_lt : D < B := Nat.lt_of_not_le hBD
    set N : ℕ := B - D
    have hN_pos : 1 ≤ N := by omega
    let m : ℕ → ℝ := fun j ↦ max 1 ((B - 1 : ℝ) - (j : ℝ) + α)
    let h_fn : ℕ → ℝ := fun j ↦ y / m j
    have hm_eq : ∀ j : ℕ, j ≤ N → m j = (B - 1 : ℝ) - (j : ℝ) + α := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      have hB_eq : (B : ℝ) = (D : ℝ) + (N : ℝ) := by exact_mod_cast (by omega : B = D + N)
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      exact max_eq_right (by linarith)
    have hsum_refl :
        (∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))) =
          ∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h_fn j) := by
      refine Finset.sum_nbij' (fun b ↦ B - 1 - b) (fun j ↦ B - 1 - j) ?_ ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Ico] at hb ⊢; omega
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; omega
      · intro b hb
        rw [Finset.mem_Ico] at hb
        have hj_le : B - 1 - b ≤ N := by omega
        have hm_val : m (B - 1 - b) = (b : ℝ) + α := by
          rw [hm_eq (B - 1 - b) hj_le]
          have hcast : ((B - 1 - b : ℕ) : ℝ) = (B : ℝ) - 1 - (b : ℝ) := by
            have hle1 : b ≤ B - 1 := by omega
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
    have hm_le : ∀ j : ℕ, j < N → m j ≤ 2 * (D : ℝ) := by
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
      have hm2D : m j ≤ 2 * (D : ℝ) := hm_le j hjN
      have hm5 : 5 ≤ m j := by linarith
      have hprod_pos : 0 < m j * (m j - 1) := by nlinarith
      have hprod_ub : m j * (m j - 1) ≤ 4 * (D : ℝ) ^ 2 := by
        have h1 : m j ≤ 2 * (D : ℝ) := hm2D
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

private lemma card_strip_le_of_diff_t171 {N : ℕ} {Δ : ℕ → ℝ} {y δ : ℝ} {D : ℕ}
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
    have hsub_Icc : S ⊆ Finset.Icc j₁ j₂ := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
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

private lemma norm_sum_e_bucket_middle_le_t171 {N k : ℕ} {δ : ℝ} (h hΔ_fn : ℕ → ℝ)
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

private lemma norm_sum_three_pieces_t171 {ι : Type*} (A L M R : Finset ι) (g : ι → ℂ)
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

private lemma norm_sum_e_dyadic_bucket_le_t171 {N D k : ℕ} {y δ : ℝ} (h hΔ_fn : ℕ → ℝ)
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
    refine hnorm.trans (card_strip_le_of_diff_t171 hD_pos hy_pos hδ_mul hΔ_diff L_k hL_sub ?_)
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
    refine hnorm.trans (card_strip_le_of_diff_t171 hD_pos hy_pos hδ_mul hΔ_diff R_k hR_sub ?_)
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
        ≤ 2 / δ := norm_sum_e_bucket_middle_le_t171 h hΔ_fn hδ0 hδ1 hΔ_succ hΔ_mono M_k hM_iff
      _ = 2 * Real.sqrt ((D : ℝ) ^ 3 / y) := by rw [← hinv_δ]; ring
  have htot := norm_sum_three_pieces_t171 A_k L_k M_k R_k (fun j ↦ Andrica.Vendor.e (h j))
    hsplit _ _ _ hL_bd hM_bd hR_bd
  refine htot.trans (by linarith)

/-- **T171.2 (Shifted-Denominator Multi-Piece Hyperbolic Kusmin–Landau Bound)**:
For `5 ≤ D ≤ B ≤ 2 * D`, `D^2 / 4 ≤ y`, and `0 ≤ α ≤ 1`,
`‖∑_{b ∈ Ico D B} e(y / (b + α))‖ ≤ 16 * (y / D^2) + 400 * √(y / D)`. -/
theorem norm_sum_e_shifted_div_dyadic_le {D B : ℕ} {y α : ℝ}
    (hD : 5 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hy : (D : ℝ) ^ 2 / 4 ≤ y) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤
      16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ)) := by
  let _ := hDB
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hy_pos : 0 < y := by nlinarith
  have hsqrt_nonneg : 0 ≤ 400 * Real.sqrt (y / (D : ℝ)) := by positivity
  by_cases htriv : B ≤ D ∨ (D : ℝ) ^ 3 / 16 ≤ y
  · have hnorm_card : ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤ ((B - D : ℕ) : ℝ) := by
      calc ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖
          ≤ ∑ b ∈ Finset.Ico D B, ‖Andrica.Vendor.e (y / ((b : ℝ) + α))‖ := norm_sum_le _ _
        _ = ((Finset.Ico D B).card : ℝ) := by simp [Andrica.Vendor.norm_e]
        _ = ((B - D : ℕ) : ℝ) := by rw [Nat.card_Ico]
    have hmain : ((B - D : ℕ) : ℝ) ≤ 16 * (y / (D : ℝ) ^ 2) := by
      rcases htriv with hBD | hyA
      · have h0 : B - D = 0 := by omega
        rw [h0, Nat.cast_zero]
        positivity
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
    rcases htriv with ⟨hDB_lt, hy_lt⟩
    set N : ℕ := B - D
    let m : ℕ → ℝ := fun j ↦ max 1 ((B - 1 : ℝ) - (j : ℝ) + α)
    let h : ℕ → ℝ := fun j ↦ y / m j
    let Δ : ℕ → ℝ := fun j ↦ h (j + 1) - h j
    have hm_eq : ∀ j : ℕ, j ≤ N → m j = (B - 1 : ℝ) - (j : ℝ) + α := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      have hB_eq : (B : ℝ) = (D : ℝ) + (N : ℝ) := by exact_mod_cast (by omega : B = D + N)
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      exact max_eq_right (by linarith)
    have hsum_refl :
        (∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))) =
          ∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h j) := by
      refine Finset.sum_nbij' (fun b ↦ B - 1 - b) (fun j ↦ B - 1 - j) ?_ ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Ico] at hb ⊢; omega
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; omega
      · intro b hb
        rw [Finset.mem_Ico] at hb
        have hj_le : B - 1 - b ≤ N := by omega
        have hm_val : m (B - 1 - b) = (b : ℝ) + α := by
          rw [hm_eq (B - 1 - b) hj_le]
          have hcast : ((B - 1 - b : ℕ) : ℝ) = (B : ℝ) - 1 - (b : ℝ) := by
            have hle1 : b ≤ B - 1 := by omega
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
    have hm_le : ∀ j : ℕ, j < N → m j ≤ 2 * (D : ℝ) := by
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
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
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
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hm5 : 5 ≤ m j := by linarith [hm_ge j hj]
      exact div_pos hy_pos (by nlinarith)
    have hΔ_ub : ∀ j : ℕ, j < N → Δ j ≤ 2 * y / (D : ℝ) ^ 2 := by
      intro j hj
      rw [hΔ_eq j hj]
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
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
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hm_ge_D1 : (D : ℝ) + 1 ≤ m j := by
        have := hm_ge (j + 1) hj
        rw [hm_succ j hjN] at this
        linarith
      have hm_le_2D : m j ≤ 2 * (D : ℝ) := hm_le j hjN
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
        have ha : m j ≤ 2 * (D : ℝ) := hm_le_2D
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
      exact norm_sum_e_dyadic_bucket_le_t171 h Δ hD_pos hy_pos hδ0 hδ1 hinv_δ hgt4 hδ_mul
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
    calc ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖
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

private lemma sum_inv_sqrt_le_t171 (K : ℕ) :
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

private lemma card_strip_le_of_diff_weyl_t171 {N : ℕ} {Δ : ℕ → ℝ} {Y δ : ℝ} {D : ℕ}
    (hD_pos : 0 < (D : ℝ)) (hY_pos : 0 < Y)
    (hδ_mul : δ * (81 * (D : ℝ) ^ 4 / Y) = 9 * ((D : ℝ) ^ 2 / Real.sqrt Y))
    (hΔ_diff : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N →
      ((j₂ - j₁ : ℕ) : ℝ) * (Y / (81 * (D : ℝ) ^ 4)) ≤ Δ j₂ - Δ j₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Ico 0 N)
    (hS_diam : ∀ j₁ ∈ S, ∀ j₂ ∈ S, Δ j₂ - Δ j₁ ≤ δ) :
    (S.card : ℝ) ≤ 1 + 9 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
  by_cases hSne : S.Nonempty
  · set j₁ := S.min' hSne
    set j₂ := S.max' hSne
    have hj₁_mem : j₁ ∈ S := Finset.min'_mem S hSne
    have hj₂_mem : j₂ ∈ S := Finset.max'_mem S hSne
    have hj₁_le : j₁ ≤ j₂ := Finset.min'_le S j₂ hj₂_mem
    have hj₂_N : j₂ < N := (Finset.mem_Ico.mp (hS_sub hj₂_mem)).2
    have hsub_Icc : S ⊆ Finset.Icc j₁ j₂ := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hcard_le : S.card ≤ j₂ - j₁ + 1 := by
      calc S.card ≤ (Finset.Icc j₁ j₂).card := Finset.card_le_card hsub_Icc
        _ = j₂ + 1 - j₁ := Nat.card_Icc j₁ j₂
        _ = j₂ - j₁ + 1 := by omega
    have hstep_le : ((j₂ - j₁ : ℕ) : ℝ) * (Y / (81 * (D : ℝ) ^ 4)) ≤ δ :=
      (hΔ_diff hj₁_le hj₂_N).trans (hS_diam j₁ hj₁_mem j₂ hj₂_mem)
    have hdiff_le : ((j₂ - j₁ : ℕ) : ℝ) ≤ 9 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
      have hpos_step : 0 < Y / (81 * (D : ℝ) ^ 4) := by positivity
      have hdiv := (le_div_iff₀ hpos_step).mpr hstep_le
      have hdiv_eq : δ / (Y / (81 * (D : ℝ) ^ 4)) = δ * (81 * (D : ℝ) ^ 4 / Y) := by
        field_simp [hY_pos.ne', hD_pos.ne']
      rw [hdiv_eq, hδ_mul] at hdiv
      exact hdiv
    have hcard_R : (S.card : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma norm_sum_e_shifted_bucket_le_t171 {N D k : ℕ} {Y δ : ℝ} (h hΔ_fn : ℕ → ℝ)
    (hD_pos : 0 < (D : ℝ)) (hY_pos : 0 < Y)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hinv_δ : 1 / δ = 9 * ((D : ℝ) ^ 2 / Real.sqrt Y))
    (hgt1 : 1 ≤ (D : ℝ) ^ 2 / Real.sqrt Y)
    (hδ_mul : δ * (81 * (D : ℝ) ^ 4 / Y) = 9 * ((D : ℝ) ^ 2 / Real.sqrt Y))
    (hΔ_succ : ∀ j, j < N → hΔ_fn j = h (j + 1) - h j)
    (hΔ_pos : ∀ j, j < N → 0 < hΔ_fn j)
    (hΔ_diff : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N →
      ((j₂ - j₁ : ℕ) : ℝ) * (Y / (81 * (D : ℝ) ^ 4)) ≤ hΔ_fn j₂ - hΔ_fn j₁)
    (hΔ_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N → hΔ_fn j₁ ≤ hΔ_fn j₂) :
    ‖∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (hΔ_fn j) = k),
        Andrica.Vendor.e (h j)‖ ≤ 38 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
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
  have hL_bd : ‖∑ j ∈ L_k, Andrica.Vendor.e (h j)‖ ≤ 1 + 9 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
    have hnorm : ‖∑ j ∈ L_k, Andrica.Vendor.e (h j)‖ ≤ (L_k.card : ℝ) := by
      calc ‖∑ j ∈ L_k, Andrica.Vendor.e (h j)‖
          ≤ ∑ j ∈ L_k, ‖Andrica.Vendor.e (h j)‖ := norm_sum_le _ _
        _ = (L_k.card : ℝ) := by simp [Andrica.Vendor.norm_e]
    refine hnorm.trans (card_strip_le_of_diff_weyl_t171 hD_pos hY_pos hδ_mul hΔ_diff L_k hL_sub ?_)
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
  have hR_bd : ‖∑ j ∈ R_k, Andrica.Vendor.e (h j)‖ ≤ 1 + 9 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
    have hnorm : ‖∑ j ∈ R_k, Andrica.Vendor.e (h j)‖ ≤ (R_k.card : ℝ) := by
      calc ‖∑ j ∈ R_k, Andrica.Vendor.e (h j)‖
          ≤ ∑ j ∈ R_k, ‖Andrica.Vendor.e (h j)‖ := norm_sum_le _ _
        _ = (R_k.card : ℝ) := by simp [Andrica.Vendor.norm_e]
    refine hnorm.trans (card_strip_le_of_diff_weyl_t171 hD_pos hY_pos hδ_mul hΔ_diff R_k hR_sub ?_)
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
  have hM_bd : ‖∑ j ∈ M_k, Andrica.Vendor.e (h j)‖ ≤ 18 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
    calc ‖∑ j ∈ M_k, Andrica.Vendor.e (h j)‖
        ≤ 2 / δ := norm_sum_e_bucket_middle_le_t171 h hΔ_fn hδ0 hδ1 hΔ_succ hΔ_mono M_k hM_iff
      _ = 2 * (1 / δ) := by ring
      _ = 18 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by rw [hinv_δ]; ring
  have htot := norm_sum_three_pieces_t171 A_k L_k M_k R_k (fun j ↦ Andrica.Vendor.e (h j))
    hsplit _ _ _ hL_bd hM_bd hR_bd
  refine htot.trans (by linarith)

private lemma shifted_prod_pf_eq_t171 {Y x r : ℝ} (hx : 2 ≤ x) (hr : 1 ≤ r) :
    Y / ((x - 1) * (x - 1 + r)) - Y / (x * (x + r)) =
      Y * (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r))) := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hxr : x + r ≠ 0 := by linarith
  have hxr1 : x + r - 1 ≠ 0 := by linarith
  rw [show x - 1 + r = x + r - 1 by ring]
  field_simp [hx0, hx1, hxr, hxr1]
  ring

private lemma shifted_prod_pf_bounds_t171 {D Y x r : ℝ} (hD : 5 ≤ D) (hxD : D ≤ x) (hx2D : x ≤ 2 * D)
    (hr1 : 1 ≤ r) (hrD : r < D) (hY : 0 < Y) :
    (2 / 81 : ℝ) * (Y / D ^ 3) ≤
        Y * (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r))) ∧
      Y * (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r))) ≤
        (5 / 2 : ℝ) * (Y / D ^ 3) := by
  have hD_pos : 0 < D := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hxr1_pos : 0 < x + r - 1 := by linarith
  have hxr_pos : 0 < x + r := by linarith
  have hden1_pos : 0 < (x - 1) * (x + r - 1) * (x + r) := by positivity
  have hden2_pos : 0 < (x - 1) * x * (x + r) := by positivity
  have hx1_lt : x - 1 ≤ 2 * D := by linarith
  have hx_lt : x ≤ 2 * D := hx2D
  have hxr1_lt : x + r - 1 ≤ 3 * D := by linarith
  have hxr_lt : x + r ≤ 3 * D := by linarith
  have hden1_ub : (x - 1) * (x + r - 1) * (x + r) ≤ 18 * D ^ 3 := by
    have h1 : (x - 1) * (x + r - 1) ≤ (2 * D) * (3 * D) :=
      mul_le_mul hx1_lt hxr1_lt hxr1_pos.le (by positivity)
    have h2 : (x - 1) * (x + r - 1) * (x + r) ≤ (2 * D) * (3 * D) * (3 * D) :=
      mul_le_mul h1 hxr_lt hxr_pos.le (by positivity)
    linarith
  have hden2_ub : (x - 1) * x * (x + r) ≤ 12 * D ^ 3 := by
    have h1 : (x - 1) * x ≤ (2 * D) * (2 * D) :=
      mul_le_mul hx1_lt hx_lt hx_pos.le (by positivity)
    have h2 : (x - 1) * x * (x + r) ≤ (2 * D) * (2 * D) * (3 * D) :=
      mul_le_mul h1 hxr_lt hxr_pos.le (by positivity)
    linarith
  have hx1_lb : (4 / 5 : ℝ) * D ≤ x - 1 := by linarith
  have hxr1_lb : D ≤ x + r - 1 := by linarith
  have hxr_lb : D ≤ x + r := by linarith
  have hden1_lb : (4 / 5 : ℝ) * D ^ 3 ≤ (x - 1) * (x + r - 1) * (x + r) := by
    have h1 : (4 / 5 : ℝ) * D * D ≤ (x - 1) * (x + r - 1) :=
      mul_le_mul hx1_lb hxr1_lb (by positivity) hx1_pos.le
    have h2 : (4 / 5 : ℝ) * D * D * D ≤ (x - 1) * (x + r - 1) * (x + r) :=
      mul_le_mul h1 hxr_lb (by positivity) (mul_pos hx1_pos hxr1_pos).le
    linarith
  have hden2_lb : (4 / 5 : ℝ) * D ^ 3 ≤ (x - 1) * x * (x + r) := by
    have h1 : (4 / 5 : ℝ) * D * D ≤ (x - 1) * x :=
      mul_le_mul hx1_lb hxD (by positivity) hx1_pos.le
    have h2 : (4 / 5 : ℝ) * D * D * D ≤ (x - 1) * x * (x + r) :=
      mul_le_mul h1 hxr_lb (by positivity) (mul_pos hx1_pos hx_pos).le
    linarith
  have h1_lb : 1 / (18 * D ^ 3) ≤ 1 / ((x - 1) * (x + r - 1) * (x + r)) :=
    one_div_le_one_div_of_le hden1_pos hden1_ub
  have h2_lb : 1 / (12 * D ^ 3) ≤ 1 / ((x - 1) * x * (x + r)) :=
    one_div_le_one_div_of_le hden2_pos hden2_ub
  have h1_ub : 1 / ((x - 1) * (x + r - 1) * (x + r)) ≤ 1 / ((4 / 5 : ℝ) * D ^ 3) :=
    one_div_le_one_div_of_le (by positivity) hden1_lb
  have h2_ub : 1 / ((x - 1) * x * (x + r)) ≤ 1 / ((4 / 5 : ℝ) * D ^ 3) :=
    one_div_le_one_div_of_le (by positivity) hden2_lb
  refine ⟨?_, ?_⟩
  · have hsum_lb : (2 / 81 : ℝ) / D ^ 3 ≤
        1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r)) := by
      have hnum : (2 / 81 : ℝ) / D ^ 3 ≤ 1 / (18 * D ^ 3) + 1 / (12 * D ^ 3) := by
        have hEq : 1 / (18 * D ^ 3) + 1 / (12 * D ^ 3) - (2 / 81 : ℝ) / D ^ 3 =
            (1 / 18 + 1 / 12 - 2 / 81 : ℝ) / D ^ 3 := by ring
        rw [← sub_nonneg, hEq]
        exact div_nonneg (by norm_num) (by positivity)
      linarith
    calc (2 / 81 : ℝ) * (Y / D ^ 3) = Y * ((2 / 81 : ℝ) / D ^ 3) := by ring
      _ ≤ Y * (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r))) :=
          mul_le_mul_of_nonneg_left hsum_lb hY.le
  · have hsum_ub :
        1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r)) ≤
          (5 / 2 : ℝ) / D ^ 3 := by
      have hEq : (5 / 2 : ℝ) / D ^ 3 = 1 / ((4 / 5 : ℝ) * D ^ 3) + 1 / ((4 / 5 : ℝ) * D ^ 3) := by
        ring
      linarith
    calc Y * (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r)))
        ≤ Y * ((5 / 2 : ℝ) / D ^ 3) := mul_le_mul_of_nonneg_left hsum_ub hY.le
      _ = (5 / 2 : ℝ) * (Y / D ^ 3) := by ring

private lemma shifted_prod_pf_step_t171 {D Y x r : ℝ} (hD : 5 ≤ D) (hxD1 : D + 1 ≤ x) (hx2D : x ≤ 2 * D)
    (hr1 : 1 ≤ r) (hrD : r < D) (hY : 0 < Y) :
    Y / (81 * D ^ 4) ≤
      Y * (1 / ((x - 2) * (x + r - 2) * (x + r - 1)) + 1 / ((x - 2) * (x - 1) * (x + r - 1))) -
        Y * (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r))) := by
  have hD_pos : 0 < D := by linarith
  have hx2_pos : 0 < x - 2 := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hxr2_pos : 0 < x + r - 2 := by linarith
  have hxr1_pos : 0 < x + r - 1 := by linarith
  have hxr_pos : 0 < x + r := by linarith
  have ht1 : 1 / ((x - 1) * (x + r - 1) * (x + r)) ≤
      1 / ((x - 2) * (x + r - 2) * (x + r - 1)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (x - 2) * (x + r - 2) ≤ (x - 1) * (x + r - 1) :=
      mul_le_mul (by linarith) (by linarith) hxr2_pos.le hx1_pos.le
    exact mul_le_mul h1 (by linarith) hxr1_pos.le (mul_pos hx1_pos hxr1_pos).le
  have ht2_eq : 1 / ((x - 2) * (x - 1) * (x + r - 1)) - 1 / ((x - 1) * x * (x + r)) =
      (3 * x + 2 * r - 2) / ((x - 2) * (x - 1) * x * (x + r - 1) * (x + r)) := by
    field_simp [hx2_pos.ne', hx1_pos.ne', hx_pos.ne', hxr1_pos.ne', hxr_pos.ne']
    ring
  have hden_pos : 0 < (x - 2) * (x - 1) * x * (x + r - 1) * (x + r) := by positivity
  have hden_ub : (x - 2) * (x - 1) * x * (x + r - 1) * (x + r) ≤ 72 * D ^ 5 := by
    have ha : x - 2 ≤ 2 * D := by linarith
    have hb : x - 1 ≤ 2 * D := by linarith
    have hc : x ≤ 2 * D := hx2D
    have hd : x + r - 1 ≤ 3 * D := by linarith
    have he : x + r ≤ 3 * D := by linarith
    have h1 : (x - 2) * (x - 1) ≤ (2 * D) * (2 * D) := mul_le_mul ha hb hx1_pos.le (by positivity)
    have h2 : (x - 2) * (x - 1) * x ≤ (2 * D) * (2 * D) * (2 * D) :=
      mul_le_mul h1 hc hx_pos.le (by positivity)
    have h3 : (x - 2) * (x - 1) * x * (x + r - 1) ≤ (2 * D) * (2 * D) * (2 * D) * (3 * D) :=
      mul_le_mul h2 hd hxr1_pos.le (by positivity)
    have h4 : (x - 2) * (x - 1) * x * (x + r - 1) * (x + r) ≤
        (2 * D) * (2 * D) * (2 * D) * (3 * D) * (3 * D) :=
      mul_le_mul h3 he hxr_pos.le (by positivity)
    linarith
  have hnum_lb : 2 * D ≤ 3 * x + 2 * r - 2 := by linarith
  have ht2_lb : 1 / (81 * D ^ 4) ≤
      1 / ((x - 2) * (x - 1) * (x + r - 1)) - 1 / ((x - 1) * x * (x + r)) := by
    rw [ht2_eq]
    calc 1 / (81 * D ^ 4)
        ≤ (2 * D) / (72 * D ^ 5) := by
          have hEq : (2 * D) / (72 * D ^ 5) - 1 / (81 * D ^ 4) =
              (2 / 72 - 1 / 81 : ℝ) / D ^ 4 := by
            field_simp [hD_pos.ne']
          rw [← sub_nonneg, hEq]
          exact div_nonneg (by norm_num) (by positivity)
      _ ≤ (3 * x + 2 * r - 2) / (72 * D ^ 5) :=
          div_le_div_of_nonneg_right hnum_lb (by positivity)
      _ ≤ (3 * x + 2 * r - 2) / ((x - 2) * (x - 1) * x * (x + r - 1) * (x + r)) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_ub
  have hdiff_lb : 1 / (81 * D ^ 4) ≤
      (1 / ((x - 2) * (x + r - 2) * (x + r - 1)) + 1 / ((x - 2) * (x - 1) * (x + r - 1))) -
        (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r))) := by
    linarith
  calc Y / (81 * D ^ 4) = Y * (1 / (81 * D ^ 4)) := by ring
    _ ≤ Y * ((1 / ((x - 2) * (x + r - 2) * (x + r - 1)) + 1 / ((x - 2) * (x - 1) * (x + r - 1))) -
          (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r)))) :=
        mul_le_mul_of_nonneg_left hdiff_lb hY.le
    _ = Y * (1 / ((x - 2) * (x + r - 2) * (x + r - 1)) + 1 / ((x - 2) * (x - 1) * (x + r - 1))) -
          Y * (1 / ((x - 1) * (x + r - 1) * (x + r)) + 1 / ((x - 1) * x * (x + r))) := by ring

private lemma norm_sum_e_shifted_prod_alpha_le {D B' q : ℕ} {Y α : ℝ}
    (hD : 5 ≤ D) (hB' : B' ≤ 2 * D) (hq1 : 1 ≤ q) (hqD : q < D)
    (hY0 : 0 < Y) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖∑ b ∈ Finset.Ico D B',
        Andrica.Vendor.e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))‖ ≤
      81 * ((D : ℝ) ^ 3 / Y) + 1200 * (Real.sqrt Y / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqDR : (q : ℝ) < (D : ℝ) := by exact_mod_cast hqD
  by_cases hBD : B' ≤ D
  · rw [Finset.Ico_eq_empty_of_le hBD, Finset.sum_empty, norm_zero]
    positivity
  · have hDB_lt : D < B' := Nat.lt_of_not_le hBD
    set N : ℕ := B' - D
    have hN_pos : 1 ≤ N := by omega
    have hN_le : N ≤ D := by omega
    by_cases hY_hi : (D : ℝ) ^ 4 / 64 ≤ Y
    · have hnorm_card :
          ‖∑ b ∈ Finset.Ico D B',
              Andrica.Vendor.e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))‖ ≤
            ((B' - D : ℕ) : ℝ) := by
        calc ‖∑ b ∈ Finset.Ico D B',
                Andrica.Vendor.e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))‖
            ≤ ∑ b ∈ Finset.Ico D B',
                ‖Andrica.Vendor.e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))‖ :=
              norm_sum_le _ _
          _ = ((Finset.Ico D B').card : ℝ) := by simp [Andrica.Vendor.norm_e]
          _ = ((B' - D : ℕ) : ℝ) := by rw [Nat.card_Ico]
      have hN_le_D : ((B' - D : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hN_le
      have hD_sq_le : (D : ℝ) ^ 2 / 8 ≤ Real.sqrt Y := by
        calc (D : ℝ) ^ 2 / 8 = Real.sqrt (((D : ℝ) ^ 2 / 8) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt ((D : ℝ) ^ 4 / 64) := by congr 1; ring
          _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY_hi
      have hD_le_sqrt : (D : ℝ) ≤ 8 * (Real.sqrt Y / (D : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hD_pos]
        linarith
      have hterm1 : 0 ≤ 81 * ((D : ℝ) ^ 3 / Y) := by positivity
      have hterm2 : 0 ≤ Real.sqrt Y / (D : ℝ) := by positivity
      linarith
    · push Not at hY_hi
      let m : ℕ → ℝ := fun j ↦ max 2 ((B' - 1 : ℝ) - (j : ℝ) + α)
      let h_fn : ℕ → ℝ := fun j ↦ Y / (m j * (m j + (q : ℝ)))
      let Δ_fn : ℕ → ℝ := fun j ↦ h_fn (j + 1) - h_fn j
      have hm_eq : ∀ j : ℕ, j ≤ N → m j = (B' - 1 : ℝ) - (j : ℝ) + α := by
        intro j hj
        have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
        have hB_eq : (B' : ℝ) = (D : ℝ) + (N : ℝ) := by exact_mod_cast (by omega : B' = D + N)
        exact max_eq_right (by linarith)
      have hsum_refl :
          (∑ b ∈ Finset.Ico D B',
              Andrica.Vendor.e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))) =
            ∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h_fn j) := by
        refine Finset.sum_nbij' (fun b ↦ B' - 1 - b) (fun j ↦ B' - 1 - j) ?_ ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_Ico] at hb ⊢; omega
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro b hb; rw [Finset.mem_Ico] at hb; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; omega
        · intro b hb
          rw [Finset.mem_Ico] at hb
          have hj_le : B' - 1 - b ≤ N := by omega
          have hm_val : m (B' - 1 - b) = (b : ℝ) + α := by
            rw [hm_eq (B' - 1 - b) hj_le]
            have hcast : ((B' - 1 - b : ℕ) : ℝ) = (B' : ℝ) - 1 - (b : ℝ) := by
              have hle1 : b ≤ B' - 1 := by omega
              have hle2 : 1 ≤ B' := by omega
              rw [Nat.cast_sub hle1, Nat.cast_sub hle2, Nat.cast_one]
            linarith
          dsimp [h_fn]
          rw [hm_val]
      have hm_ge : ∀ j : ℕ, j < N → (D : ℝ) ≤ m j := by
        intro j hj
        rw [hm_eq j hj.le]
        have hB_eq : (B' : ℝ) = (D : ℝ) + (N : ℝ) := by exact_mod_cast (by omega : B' = D + N)
        have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
        linarith
      have hm_le : ∀ j : ℕ, j < N → m j ≤ 2 * (D : ℝ) := by
        intro j hj
        rw [hm_eq j hj.le]
        have hB2R : (B' : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hB'
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hm_succ : ∀ j : ℕ, j < N → m (j + 1) = m j - 1 := by
        intro j hj
        rw [hm_eq (j + 1) hj, hm_eq j hj.le]
        push_cast
        ring
      have hΔ_pf : ∀ j : ℕ, j < N →
          Δ_fn j = Y * (1 / ((m j - 1) * (m j + (q : ℝ) - 1) * (m j + (q : ℝ))) +
            1 / ((m j - 1) * m j * (m j + (q : ℝ)))) := by
        intro j hj
        have hmD := hm_ge j hj
        dsimp [Δ_fn, h_fn]
        rw [hm_succ j hj]
        exact shifted_prod_pf_eq_t171 (by linarith) hq1R
      have hΔ_lb : ∀ j : ℕ, j < N → (2 / 81 : ℝ) * (Y / (D : ℝ) ^ 3) ≤ Δ_fn j := by
        intro j hj
        rw [hΔ_pf j hj]
        exact (shifted_prod_pf_bounds_t171 hD5R (hm_ge j hj) (hm_le j hj) hq1R hqDR hY0).1
      have hΔ_ub : ∀ j : ℕ, j < N → Δ_fn j ≤ (5 / 2 : ℝ) * (Y / (D : ℝ) ^ 3) := by
        intro j hj
        rw [hΔ_pf j hj]
        exact (shifted_prod_pf_bounds_t171 hD5R (hm_ge j hj) (hm_le j hj) hq1R hqDR hY0).2
      have hΔ_pos : ∀ j : ℕ, j < N → 0 < Δ_fn j := by
        intro j hj
        have h1 : 0 < (2 / 81 : ℝ) * (Y / (D : ℝ) ^ 3) := by positivity
        linarith [hΔ_lb j hj]
      have hΔ_step : ∀ j : ℕ, j + 1 < N → Y / (81 * (D : ℝ) ^ 4) ≤ Δ_fn (j + 1) - Δ_fn j := by
        intro j hj
        have hjN : j < N := by omega
        rw [hΔ_pf (j + 1) hj, hΔ_pf j hjN, hm_succ j hjN]
        have hm_ge_D1 : (D : ℝ) + 1 ≤ m j := by
          have := hm_ge (j + 1) hj
          rw [hm_succ j hjN] at this
          linarith
        have hEq1 : (m j - 1 - 1) = m j - 2 := by ring
        have hEq2 : m j - 1 + (q : ℝ) - 1 = m j + (q : ℝ) - 2 := by ring
        have hEq3 : m j - 1 + (q : ℝ) = m j + (q : ℝ) - 1 := by ring
        rw [hEq1, hEq2, hEq3]
        exact shifted_prod_pf_step_t171 hD5R hm_ge_D1 (hm_le j hjN) hq1R hqDR hY0
      have hΔ_diff : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N →
          ((j₂ - j₁ : ℕ) : ℝ) * (Y / (81 * (D : ℝ) ^ 4)) ≤ Δ_fn j₂ - Δ_fn j₁ := by
        intro j₁ j₂ hle hj₂
        induction j₂, hle using Nat.le_induction with
        | base => simp
        | succ k hle ih =>
          have hkN : k < N := by omega
          have hk1 : k + 1 - j₁ = (k - j₁) + 1 := by omega
          rw [hk1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith [ih hkN, hΔ_step k hj₂]
      have hΔ_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ < N → Δ_fn j₁ ≤ Δ_fn j₂ := by
        intro j₁ j₂ hle hj₂
        have hnonneg : 0 ≤ ((j₂ - j₁ : ℕ) : ℝ) * (Y / (81 * (D : ℝ) ^ 4)) := by positivity
        linarith [hΔ_diff hle hj₂]
      by_cases hY_lo : Y ≤ (D : ℝ) ^ 3 / 8
      · set δ : ℝ := (2 / 81 : ℝ) * (Y / (D : ℝ) ^ 3)
        have hδ0 : 0 < δ := by positivity
        have hδ_small : δ ≤ 1 / 324 := by
          dsimp [δ]
          have hdiv : Y / (D : ℝ) ^ 3 ≤ 1 / 8 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        have hδ1 : δ ≤ 1 / 2 := by linarith
        have hinv_δ : 2 / δ = 81 * ((D : ℝ) ^ 3 / Y) := by
          dsimp [δ]
          field_simp [hY0.ne', hD_pos.ne']
        have hmem : ∀ j ∈ Finset.Ico 0 N,
            δ ≤ h_fn (j + 1) - h_fn j ∧ h_fn (j + 1) - h_fn j ≤ 1 - δ := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hΔ_eq' : h_fn (j + 1) - h_fn j = Δ_fn j := rfl
          rw [hΔ_eq']
          have h1 : δ ≤ Δ_fn j := hΔ_lb j hj.2
          have h2 : Δ_fn j ≤ 5 / 16 := by
            have hub := hΔ_ub j hj.2
            have hdiv : Y / (D : ℝ) ^ 3 ≤ 1 / 8 := by
              rw [div_le_iff₀ (by positivity)]
              linarith
            linarith
          exact ⟨h1, by linarith⟩
        have hmono : ∀ j ∈ Finset.Ico 0 (N - 1),
            h_fn (j + 1) - h_fn j ≤ h_fn (j + 2) - h_fn (j + 1) := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          exact hΔ_mono (Nat.le_succ j) (by omega)
        have hKL := norm_sum_e_le_kusmin_landau 0 N h_fn hδ0 hδ1 hmem hmono
        rw [hsum_refl]
        have hsqrt_nn : 0 ≤ 1200 * (Real.sqrt Y / (D : ℝ)) := by positivity
        linarith [hKL, hinv_δ]
      · push Not at hY_lo
        set δ : ℝ := Real.sqrt Y / (9 * (D : ℝ) ^ 2)
        have hδ0 : 0 < δ := by positivity
        have hsqrtY_lt : Real.sqrt Y < (D : ℝ) ^ 2 / 8 := by
          refine (Real.sqrt_lt' (by positivity)).mpr ?_
          linarith [show ((D : ℝ) ^ 2 / 8) ^ 2 = (D : ℝ) ^ 4 / 64 by ring]
        have hδ_lt : δ < 1 / 72 := by
          dsimp [δ]
          rw [div_lt_iff₀ (by positivity)]
          linarith
        have hδ1 : δ ≤ 1 / 2 := by linarith
        have hinv_δ : 1 / δ = 9 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
          dsimp [δ]
          have hsqY : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.mpr hY0).ne'
          field_simp [hsqY, hD_pos.ne']
        have hgt1 : 1 ≤ (D : ℝ) ^ 2 / Real.sqrt Y := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hY0)]
          have hDsq_nn : 0 ≤ (D : ℝ) ^ 2 := by positivity
          linarith [hsqrtY_lt]
        have hδ_mul : δ * (81 * (D : ℝ) ^ 4 / Y) = 9 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
          dsimp [δ]
          have hsqY : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.mpr hY0).ne'
          have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
          field_simp [hsqY, hD_pos.ne', hY0.ne']
          rw [hsq]
          ring
        set K : ℕ := Nat.floor ((5 / 2 : ℝ) * (Y / (D : ℝ) ^ 3))
        have hmaps : ∀ j ∈ Finset.Ico 0 N, Nat.floor (Δ_fn j) ∈ Finset.Icc 0 K := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_Icc]
          exact ⟨Nat.zero_le _, Nat.floor_mono (hΔ_ub j hj.2)⟩
        have hfib : (∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h_fn j)) =
            ∑ k ∈ Finset.Icc 0 K,
              ∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ_fn j) = k),
                Andrica.Vendor.e (h_fn j) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        have hΔ_succ : ∀ j, j < N → Δ_fn j = h_fn (j + 1) - h_fn j := fun _ _ ↦ rfl
        have hk_bound : ∀ k ∈ Finset.Icc 0 K,
            ‖∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ_fn j) = k),
                Andrica.Vendor.e (h_fn j)‖ ≤ 38 * ((D : ℝ) ^ 2 / Real.sqrt Y) := by
          intro k _
          exact norm_sum_e_shifted_bucket_le_t171 h_fn Δ_fn hD_pos hY0 hδ0 hδ1 hinv_δ hgt1 hδ_mul
            hΔ_succ hΔ_pos hΔ_diff hΔ_mono
        have hK1 : ((K + 1 : ℕ) : ℝ) ≤ (21 / 2 : ℝ) * (Y / (D : ℝ) ^ 3) := by
          have hK_le : (K : ℝ) ≤ (5 / 2 : ℝ) * (Y / (D : ℝ) ^ 3) := Nat.floor_le (by positivity)
          have h1_le : 1 ≤ 8 * (Y / (D : ℝ) ^ 3) := by
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            linarith
          push_cast
          linarith
        have hprod_sqrt :
            (Y / (D : ℝ) ^ 3) * ((D : ℝ) ^ 2 / Real.sqrt Y) = Real.sqrt Y / (D : ℝ) := by
          have hsqY : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.mpr hY0).ne'
          have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
          field_simp [hsqY, hD_pos.ne']
          rw [hsq]
        have htot :
            ‖∑ b ∈ Finset.Ico D B',
                Andrica.Vendor.e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))‖ ≤
              399 * (Real.sqrt Y / (D : ℝ)) := by
          calc ‖∑ b ∈ Finset.Ico D B',
                  Andrica.Vendor.e (Y / (((b : ℝ) + α) * ((b : ℝ) + α + (q : ℝ))))‖
              = ‖∑ j ∈ Finset.Ico 0 N, Andrica.Vendor.e (h_fn j)‖ := by rw [hsum_refl]
            _ = ‖∑ k ∈ Finset.Icc 0 K,
                  ∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ_fn j) = k),
                    Andrica.Vendor.e (h_fn j)‖ := by rw [hfib]
            _ ≤ ∑ k ∈ Finset.Icc 0 K,
                  ‖∑ j ∈ (Finset.Ico 0 N).filter (fun j ↦ Nat.floor (Δ_fn j) = k),
                    Andrica.Vendor.e (h_fn j)‖ := norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.Icc 0 K, (38 * ((D : ℝ) ^ 2 / Real.sqrt Y)) :=
                  Finset.sum_le_sum hk_bound
            _ = ((K + 1 : ℕ) : ℝ) * (38 * ((D : ℝ) ^ 2 / Real.sqrt Y)) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  push_cast
                  ring
            _ ≤ ((21 / 2 : ℝ) * (Y / (D : ℝ) ^ 3)) * (38 * ((D : ℝ) ^ 2 / Real.sqrt Y)) :=
                  mul_le_mul_of_nonneg_right hK1 (by positivity)
            _ = 399 * ((Y / (D : ℝ) ^ 3) * ((D : ℝ) ^ 2 / Real.sqrt Y)) := by ring
            _ = 399 * (Real.sqrt Y / (D : ℝ)) := by rw [hprod_sqrt]
        have hterm1 : 0 ≤ 81 * ((D : ℝ) ^ 3 / Y) := by positivity
        have hterm2 : 0 ≤ Real.sqrt Y / (D : ℝ) := by positivity
        linarith

private lemma norm_sum_e_shifted_div_dyadic_weyl_of_Q {D B L Q : ℕ} {y α r_Q : ℝ}
    (hD : 5 ≤ D) (hL1 : 1 ≤ L) (hL_le_D : L ≤ D) (hB_eq : B = D + L)
    (hQ1 : 1 ≤ Q) (hQ_lt_D : Q < D)
    (hy_lo : (D : ℝ) ^ (5 / 2 : ℝ) < y) (hy0 : 0 < y)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hrQ_eq : r_Q = (D : ℝ) ^ (4 / 3 : ℝ) / y ^ (1 / 3 : ℝ))
    (hrQ_pos : 0 < r_Q) (hQ_le : (Q : ℝ) ≤ r_Q) (hrQ_le_2Q : r_Q ≤ 2 * (Q : ℝ)) :
    ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤
      4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hy13_pos : 0 < y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hy0 _
  have hWeyl := weyl_diff_norm_sq_le D L Q hL1 hQ1 (fun n ↦ y / ((n : ℝ) + α))
  rw [← hB_eq] at hWeyl
  have hpref_le : (((L + Q - 1 : ℕ) : ℝ) / (Q : ℝ)) ≤ 2 * (D : ℝ) / (Q : ℝ) := by
    have hLQ : ((L + Q - 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (by omega : L + Q - 1 ≤ 2 * D)
    exact div_le_div_of_nonneg_right hLQ hQ_pos.le
  have hL_R : (L : ℝ) ≤ (D : ℝ) := by exact_mod_cast hL_le_D
  have hinner_bd : ∀ q ∈ Finset.Ico 1 Q,
      ‖∑ n ∈ Finset.Ico D (B - q),
          Andrica.Vendor.e (y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α))‖ ≤
        81 * ((D : ℝ) ^ 3 / ((q : ℝ) * y)) + 1200 * (Real.sqrt ((q : ℝ) * y) / (D : ℝ)) := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq1 : 1 ≤ q := hq.1
    have hqD : q < D := hq.2.trans hQ_lt_D
    have hBq2 : B - q ≤ 2 * D := by omega
    have hYq : 0 < (q : ℝ) * y := mul_pos (by exact_mod_cast (by omega : 0 < q)) hy0
    have hsum_conj :
        ‖∑ n ∈ Finset.Ico D (B - q),
            Andrica.Vendor.e (y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α))‖ =
          ‖∑ n ∈ Finset.Ico D (B - q),
              Andrica.Vendor.e (((q : ℝ) * y) / (((n : ℝ) + α) * ((n : ℝ) + α + (q : ℝ))))‖ := by
      have hcongr :
          ∑ n ∈ Finset.Ico D (B - q),
              Andrica.Vendor.e (y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α)) =
            starRingEnd ℂ (∑ n ∈ Finset.Ico D (B - q),
              Andrica.Vendor.e (((q : ℝ) * y) / (((n : ℝ) + α) * ((n : ℝ) + α + (q : ℝ))))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Ico] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) + α := by
          have hnD : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          linarith
        have hnq_pos : (0 : ℝ) < (n : ℝ) + α + (q : ℝ) := by positivity
        rw [Andrica.Vendor.conj_e]
        congr 1
        push_cast
        field_simp [hn_pos.ne', hnq_pos.ne']
        ring
      rw [hcongr, Complex.norm_conj]
    rw [hsum_conj]
    exact norm_sum_e_shifted_prod_alpha_le hD hBq2 hq1 hqD hYq hα0 hα1
  have hsum_q_inv : ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (q : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
    calc ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Finset.Ico 1 Q, 1 / Real.sqrt (q : ℝ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.mem_Ico] at hq
          have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
          have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
          have hsq_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
            calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ = (q : ℝ) := Real.sqrt_sq (by linarith)
          exact one_div_le_one_div_of_le hsq_pos hsq_le
      _ ≤ ∑ q ∈ Finset.Icc 1 D, 1 / Real.sqrt (q : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro q hq
          rw [Finset.mem_Ico] at hq
          rw [Finset.mem_Icc]
          omega
      _ ≤ 2 * Real.sqrt (D : ℝ) := sum_inv_sqrt_le_t171 D
  have hsum_q_sqrt : ∑ q ∈ Finset.Ico 1 Q, Real.sqrt (q : ℝ) ≤ (Q : ℝ) * Real.sqrt (Q : ℝ) := by
    calc ∑ q ∈ Finset.Ico 1 Q, Real.sqrt (q : ℝ)
        ≤ ∑ _q ∈ Finset.Ico 1 Q, Real.sqrt (Q : ℝ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.mem_Ico] at hq
          exact Real.sqrt_le_sqrt (by exact_mod_cast hq.2.le)
      _ = ((Q - 1 : ℕ) : ℝ) * Real.sqrt (Q : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * Real.sqrt (Q : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact_mod_cast (by omega : Q - 1 ≤ Q)
  have hsum_inner :
      ∑ q ∈ Finset.Ico 1 Q,
          ‖∑ n ∈ Finset.Ico D (B - q),
              Andrica.Vendor.e (y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α))‖ ≤
        (81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)) +
          (1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)) := by
    calc ∑ q ∈ Finset.Ico 1 Q,
            ‖∑ n ∈ Finset.Ico D (B - q),
                Andrica.Vendor.e (y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α))‖
        ≤ ∑ q ∈ Finset.Ico 1 Q,
            (81 * ((D : ℝ) ^ 3 / ((q : ℝ) * y)) + 1200 * (Real.sqrt ((q : ℝ) * y) / (D : ℝ))) :=
          Finset.sum_le_sum hinner_bd
      _ = (81 * (D : ℝ) ^ 3 / y) * (∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (q : ℝ)) +
            (1200 * Real.sqrt y / (D : ℝ)) * (∑ q ∈ Finset.Ico 1 Q, Real.sqrt (q : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Real.sqrt_mul (Nat.cast_nonneg q)]
            ring
      _ ≤ (81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)) +
            (1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hsum_q_inv (by positivity)
          · exact mul_le_mul_of_nonneg_left hsum_q_sqrt (by positivity)
  have hsum_nn :
      0 ≤ (L : ℝ) + 2 * ∑ q ∈ Finset.Ico 1 Q,
        ‖∑ n ∈ Finset.Ico D (B - q),
            Andrica.Vendor.e (y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α))‖ := by
    refine add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) ?_)
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsq_le :
      ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ^ 2 ≤
        (2 * (D : ℝ) / (Q : ℝ)) * ((D : ℝ) +
          2 * ((81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)) +
            (1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)))) := by
    calc ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ^ 2
        ≤ (((L + Q - 1 : ℕ) : ℝ) / (Q : ℝ)) * ((L : ℝ) +
            2 * ∑ q ∈ Finset.Ico 1 Q,
              ‖∑ n ∈ Finset.Ico D (B - q),
                Andrica.Vendor.e (y / (((n + q : ℕ) : ℝ) + α) - y / ((n : ℝ) + α))‖) := hWeyl
      _ ≤ (2 * (D : ℝ) / (Q : ℝ)) * ((D : ℝ) +
            2 * ((81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)) +
              (1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)))) := by
          refine mul_le_mul hpref_le ?_ hsum_nn (by positivity)
          exact add_le_add hL_R (mul_le_mul_of_nonneg_left hsum_inner (by norm_num))
  have hQ_inv_le : 1 / (Q : ℝ) ≤ 2 * y ^ (1 / 3 : ℝ) / (D : ℝ) ^ (4 / 3 : ℝ) := by
    calc 1 / (Q : ℝ) ≤ 2 / r_Q := by
          rw [div_le_div_iff₀ hQ_pos hrQ_pos]
          linarith
      _ = 2 * y ^ (1 / 3 : ℝ) / (D : ℝ) ^ (4 / 3 : ℝ) := by
          rw [hrQ_eq]
          field_simp [(Real.rpow_pos_of_pos hD_pos _).ne', hy13_pos.ne']
  have ht1_le : 2 * (D : ℝ) ^ 2 / (Q : ℝ) ≤ 4 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by
    calc 2 * (D : ℝ) ^ 2 / (Q : ℝ)
        = (2 * (D : ℝ) ^ 2) * (1 / (Q : ℝ)) := by ring
      _ ≤ (2 * (D : ℝ) ^ 2) * (2 * y ^ (1 / 3 : ℝ) / (D : ℝ) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ_inv_le (by positivity)
      _ = 4 * y ^ (1 / 3 : ℝ) * ((D : ℝ) ^ (2 : ℝ) / (D : ℝ) ^ (4 / 3 : ℝ)) := by
          rw [Real.rpow_two]; ring
      _ = 4 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_sub hD_pos]; norm_num
  have ht2_le :
      (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)))) ≤
        1296 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by
    have hEq : (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)))) =
        648 * ((D : ℝ) ^ 4 * Real.sqrt (D : ℝ) / y) * (1 / (Q : ℝ)) := by ring
    have hD_pow : (D : ℝ) ^ 4 * Real.sqrt (D : ℝ) / (D : ℝ) ^ (4 / 3 : ℝ) = (D : ℝ) ^ (19 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (D : ℝ) ^ 4 = (D : ℝ) ^ (4 : ℝ) by norm_cast,
        ← Real.rpow_add hD_pos, ← Real.rpow_sub hD_pos]
      norm_num
    have hDy : (D : ℝ) ^ (19 / 6 : ℝ) * y ^ (1 / 3 : ℝ) / y =
        (D : ℝ) ^ (2 / 3 : ℝ) * ((D : ℝ) ^ (5 / 2 : ℝ) / y) * y ^ (1 / 3 : ℝ) := by
      have hsplitD : (D : ℝ) ^ (19 / 6 : ℝ) = (D : ℝ) ^ (2 / 3 : ℝ) * (D : ℝ) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add hD_pos]; norm_num
      rw [hsplitD]
      ring
    calc (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ))))
        = 648 * ((D : ℝ) ^ 4 * Real.sqrt (D : ℝ) / y) * (1 / (Q : ℝ)) := hEq
      _ ≤ 648 * ((D : ℝ) ^ 4 * Real.sqrt (D : ℝ) / y) * (2 * y ^ (1 / 3 : ℝ) / (D : ℝ) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ_inv_le (by positivity)
      _ = 1296 * (((D : ℝ) ^ 4 * Real.sqrt (D : ℝ) / (D : ℝ) ^ (4 / 3 : ℝ)) * y ^ (1 / 3 : ℝ) / y) := by
          ring
      _ = 1296 * ((D : ℝ) ^ (2 / 3 : ℝ) * ((D : ℝ) ^ (5 / 2 : ℝ) / y) * y ^ (1 / 3 : ℝ)) := by
          rw [hD_pow, hDy]
      _ ≤ 1296 * ((D : ℝ) ^ (2 / 3 : ℝ) * 1 * y ^ (1 / 3 : ℝ)) := by
          have hrat : (D : ℝ) ^ (5 / 2 : ℝ) / y ≤ 1 := (div_le_one hy0).mpr hy_lo.le
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrat (Real.rpow_pos_of_pos hD_pos _).le) hy13_pos.le
      _ = 1296 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by ring
  have ht3_le :
      (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)))) ≤
        4800 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by
    have hEq :
        (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)))) =
          4800 * (Real.sqrt y * Real.sqrt (Q : ℝ)) := by
      field_simp [hQ_pos.ne', hD_pos.ne']
      ring
    have hsqrtQ_le : Real.sqrt (Q : ℝ) ≤ (D : ℝ) ^ (2 / 3 : ℝ) / y ^ (1 / 6 : ℝ) := by
      calc Real.sqrt (Q : ℝ) ≤ Real.sqrt r_Q := Real.sqrt_le_sqrt hQ_le
        _ = (D : ℝ) ^ (2 / 3 : ℝ) / y ^ (1 / 6 : ℝ) := by
            rw [hrQ_eq, Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_pos_of_pos hD_pos _).le hy13_pos.le,
              ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hy0.le]
            norm_num
    have hy_split : Real.sqrt y / y ^ (1 / 6 : ℝ) = y ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hy0]
      norm_num
    calc (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ))))
        = 4800 * (Real.sqrt y * Real.sqrt (Q : ℝ)) := hEq
      _ ≤ 4800 * (Real.sqrt y * ((D : ℝ) ^ (2 / 3 : ℝ) / y ^ (1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtQ_le (Real.sqrt_nonneg y)) (by norm_num)
      _ = 4800 * ((Real.sqrt y / y ^ (1 / 6 : ℝ)) * (D : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ = 4800 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by rw [hy_split]; ring
  have hRHS_expand :
      (2 * (D : ℝ) / (Q : ℝ)) * ((D : ℝ) +
        2 * ((81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)) +
          (1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)))) =
        2 * (D : ℝ) ^ 2 / (Q : ℝ) +
          (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((81 * (D : ℝ) ^ 3 / y) * (2 * Real.sqrt (D : ℝ)))) +
          (2 * (D : ℝ) / (Q : ℝ)) * (2 * ((1200 * Real.sqrt y / (D : ℝ)) * ((Q : ℝ) * Real.sqrt (Q : ℝ)))) := by
    ring
  have hmain_sq :
      ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ^ 2 ≤
        (4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    have h6100 : ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ^ 2 ≤
        6100 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by
      linarith [hsq_le, hRHS_expand, ht1_le, ht2_le, ht3_le]
    have hsq_eq : (4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
        16000000 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (y ^ (1 / 6 : ℝ)) 2,
        ← Real.rpow_natCast ((D : ℝ) ^ (1 / 3 : ℝ)) 2,
        ← Real.rpow_mul hy0.le, ← Real.rpow_mul hD_pos.le]
      norm_num
    have hprod_nn : 0 ≤ y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hprod_assoc : 16000000 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) =
        16000000 * (y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ)) := by ring
    have h6100_assoc : 6100 * y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ) =
        6100 * (y ^ (1 / 3 : ℝ) * (D : ℝ) ^ (2 / 3 : ℝ)) := by ring
    rw [hsq_eq]
    linarith [h6100, hprod_nn, hprod_assoc, h6100_assoc]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hmain_sq

private lemma norm_sum_e_shifted_div_dyadic_weyl_regime4 {D B : ℕ} {y α : ℝ}
    (hD : 5 ≤ D) (hDB : D < B) (hB2 : B ≤ 2 * D)
    (hy_lo : (D : ℝ) ^ (5 / 2 : ℝ) < y) (hy_hi : y < (D : ℝ) ^ 4)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤
      4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hy0 : 0 < y := lt_trans (Real.rpow_pos_of_pos hD_pos _) hy_lo
  set L : ℕ := B - D
  have hL1 : 1 ≤ L := by omega
  have hL_le_D : L ≤ D := by omega
  have hB_eq : B = D + L := by omega
  set r_Q : ℝ := (D : ℝ) ^ (4 / 3 : ℝ) / y ^ (1 / 3 : ℝ)
  have hy13_pos : 0 < y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hy0 _
  have hrQ_pos : 0 < r_Q := div_pos (Real.rpow_pos_of_pos hD_pos _) hy13_pos
  have hrQ_gt1 : 1 < r_Q := by
    dsimp [r_Q]
    rw [one_lt_div hy13_pos]
    calc y ^ (1 / 3 : ℝ)
        < ((D : ℝ) ^ 4) ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow hy0.le hy_hi (by norm_num)
      _ = (D : ℝ) ^ (4 / 3 : ℝ) := by
          rw [show (D : ℝ) ^ 4 = (D : ℝ) ^ (4 : ℝ) by norm_cast,
            ← Real.rpow_mul hD_pos.le]
          norm_num
  have hrQ_lt_D : r_Q < (D : ℝ) := by
    dsimp [r_Q]
    have hy13_gt : (D : ℝ) ^ (5 / 6 : ℝ) < y ^ (1 / 3 : ℝ) := by
      calc (D : ℝ) ^ (5 / 6 : ℝ)
          = ((D : ℝ) ^ (5 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul hD_pos.le]; norm_num
        _ < y ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hD_pos _).le hy_lo (by norm_num)
    have hrQ_lt_sqrt : r_Q < (D : ℝ) ^ (1 / 2 : ℝ) := by
      calc (D : ℝ) ^ (4 / 3 : ℝ) / y ^ (1 / 3 : ℝ)
          < (D : ℝ) ^ (4 / 3 : ℝ) / (D : ℝ) ^ (5 / 6 : ℝ) :=
            div_lt_div_of_pos_left (Real.rpow_pos_of_pos hD_pos _) (Real.rpow_pos_of_pos hD_pos _) hy13_gt
        _ = (D : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_sub hD_pos]; norm_num
    have hsqrt_le_D : (D : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) := by
      calc (D : ℝ) ^ (1 / 2 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
        _ = (D : ℝ) := Real.rpow_one _
    exact hrQ_lt_sqrt.trans_le hsqrt_le_D
  set Q : ℕ := Nat.floor r_Q
  have hQ1 : 1 ≤ Q := Nat.floor_pos.mpr hrQ_gt1.le
  have hQ_le : (Q : ℝ) ≤ r_Q := Nat.floor_le hrQ_pos.le
  have hQ_lt_D_R : (Q : ℝ) < (D : ℝ) := hQ_le.trans_lt hrQ_lt_D
  have hQ_lt_D : Q < D := by exact_mod_cast hQ_lt_D_R
  have hrQ_le_2Q : r_Q ≤ 2 * (Q : ℝ) := by
    have hlt : r_Q < (Q : ℝ) + 1 := Nat.lt_floor_add_one r_Q
    have h1Q : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    linarith
  exact norm_sum_e_shifted_div_dyadic_weyl_of_Q hD hL1 hL_le_D hB_eq hQ1 hQ_lt_D
    hy_lo hy0 hα0 hα1 rfl hrQ_pos hQ_le hrQ_le_2Q

/-- **T171.3 (Shifted-Denominator All-Scale `(1 / 6, 2 / 3)` Weyl Exponential-Sum Bound)**:
Holds unconditionally across all `y > 0`, `0 ≤ α ≤ 1`, and `5 ≤ D ≤ B ≤ 2 * D`. -/
theorem norm_sum_e_shifted_div_dyadic_weyl_one_sixth_all_pos_le {D B : ℕ} {y α : ℝ}
    (hD : 5 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hy0 : 0 < y) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤
      8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  by_cases hBD : B ≤ D
  · rw [Finset.Ico_eq_empty_of_le hBD, Finset.sum_empty, norm_zero]
    positivity
  · have hDB_lt : D < B := Nat.lt_of_not_le hBD
    rcases le_or_gt y ((D : ℝ) ^ 2 / 4) with hle1 | hgt1
    · have h1 := norm_sum_e_shifted_div_dyadic_sub_quarter_sq_le hD hDB hB2 hy0 hle1 hα0 hα1
      have h2 : 0 ≤ 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
      linarith
    · rcases le_or_gt y ((D : ℝ) ^ (5 / 2 : ℝ)) with hle2 | hgt2
      · have h1 := norm_sum_e_shifted_div_dyadic_le hD hDB hB2 hgt1.le hα0 hα1
        have hterm1 : y / (D : ℝ) ^ 2 ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
          have hy_split : y = y ^ (1 / 6 : ℝ) * y ^ (5 / 6 : ℝ) := by
            conv_lhs => rw [← Real.rpow_one y]
            rw [← Real.rpow_add hy0]
            norm_num
          have hy56_le : y ^ (5 / 6 : ℝ) ≤ (D : ℝ) ^ (25 / 12 : ℝ) := by
            calc y ^ (5 / 6 : ℝ) ≤ ((D : ℝ) ^ (5 / 2 : ℝ)) ^ (5 / 6 : ℝ) :=
                  Real.rpow_le_rpow hy0.le hle2 (by norm_num)
              _ = (D : ℝ) ^ (25 / 12 : ℝ) := by
                  rw [← Real.rpow_mul hD_pos.le]; norm_num
          have hD_pow : (D : ℝ) ^ (25 / 12 : ℝ) / (D : ℝ) ^ 2 ≤ (D : ℝ) ^ (1 / 3 : ℝ) := by
            rw [show (D : ℝ) ^ 2 = (D : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hD_pos]
            exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
          calc y / (D : ℝ) ^ 2
              = y ^ (1 / 6 : ℝ) * (y ^ (5 / 6 : ℝ) / (D : ℝ) ^ 2) := by
                conv_lhs => rw [hy_split]
                ring
            _ ≤ y ^ (1 / 6 : ℝ) * ((D : ℝ) ^ (25 / 12 : ℝ) / (D : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy56_le (by positivity))
                  (Real.rpow_pos_of_pos hy0 _).le
            _ ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_left hD_pow (Real.rpow_pos_of_pos hy0 _).le
        have hterm2 : Real.sqrt (y / (D : ℝ)) ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
          have hy_split : y ^ (1 / 2 : ℝ) = y ^ (1 / 6 : ℝ) * y ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hy0]; norm_num
          have hy13_le : y ^ (1 / 3 : ℝ) ≤ (D : ℝ) ^ (5 / 6 : ℝ) := by
            calc y ^ (1 / 3 : ℝ) ≤ ((D : ℝ) ^ (5 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow hy0.le hle2 (by norm_num)
              _ = (D : ℝ) ^ (5 / 6 : ℝ) := by
                  rw [← Real.rpow_mul hD_pos.le]; norm_num
          have hD_pow : (D : ℝ) ^ (5 / 6 : ℝ) / (D : ℝ) ^ (1 / 2 : ℝ) = (D : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_sub hD_pos]; norm_num
          calc Real.sqrt (y / (D : ℝ))
              = y ^ (1 / 2 : ℝ) / (D : ℝ) ^ (1 / 2 : ℝ) := by
                rw [Real.sqrt_eq_rpow, Real.div_rpow hy0.le hD_pos.le]
            _ = y ^ (1 / 6 : ℝ) * (y ^ (1 / 3 : ℝ) / (D : ℝ) ^ (1 / 2 : ℝ)) := by
                rw [hy_split]; ring
            _ ≤ y ^ (1 / 6 : ℝ) * ((D : ℝ) ^ (5 / 6 : ℝ) / (D : ℝ) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy13_le (by positivity))
                  (Real.rpow_pos_of_pos hy0 _).le
            _ = y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by rw [hD_pow]
        have hterm0 : 0 ≤ 8 * ((D : ℝ) ^ 2 / y) := by positivity
        have hterm12_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
        have hmul_assoc : 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) =
            4000 * (y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by ring
        linarith
      · rcases le_or_gt ((D : ℝ) ^ 4) y with hle3 | hgt3
        · have hnorm_card : ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤
              ((B - D : ℕ) : ℝ) := by
            calc ‖∑ b ∈ Finset.Ico D B, Andrica.Vendor.e (y / ((b : ℝ) + α))‖
                ≤ ∑ b ∈ Finset.Ico D B, ‖Andrica.Vendor.e (y / ((b : ℝ) + α))‖ := norm_sum_le _ _
              _ = ((Finset.Ico D B).card : ℝ) := by simp [Andrica.Vendor.norm_e]
              _ = ((B - D : ℕ) : ℝ) := by rw [Nat.card_Ico]
          have hBD_le : ((B - D : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : B - D ≤ D)
          have hD_eq : (D : ℝ) = ((D : ℝ) ^ 4) ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
            rw [show (D : ℝ) ^ 4 = (D : ℝ) ^ (4 : ℝ) by norm_cast,
              ← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos]
            norm_num
          have hD_le : (D : ℝ) ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
            calc (D : ℝ) = ((D : ℝ) ^ 4) ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := hD_eq
              _ ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle3 (by norm_num))
                    (by positivity)
          have hterm0 : 0 ≤ 8 * ((D : ℝ) ^ 2 / y) := by positivity
          have hterm1 : 0 ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
          linarith
        · have hreg4 := norm_sum_e_shifted_div_dyadic_weyl_regime4 hD hDB_lt hB2 hgt2 hgt3 hα0 hα1
          have hterm0 : 0 ≤ 8 * ((D : ℝ) ^ 2 / y) := by positivity
          linarith

/-- **T171.4 (Shifted-Denominator Monotone-Weight `(1 / 6, 2 / 3)` Weyl Type-I Bound)**:
Summation-by-parts lift of `T171.3` to arbitrary nonnegative nondecreasing weights `w` for all `0 ≤ α ≤ 1`. -/
theorem norm_sum_shifted_typeI_weyl_one_sixth_all_pos_le {D B : ℕ} {y α : ℝ} (w : ℕ → ℝ)
    (hD : 5 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hy0 : 0 < y) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw_nn : ∀ n ∈ Finset.Ico D B, 0 ≤ w n) (hwB : 0 ≤ w B)
    (hw_mono : ∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) :
    ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / ((b : ℝ) + α))‖ ≤
      2 * w B *
        (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
  have _ := hDB
  have hMu_nn :
      0 ≤ 8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by
    positivity
  refine norm_sum_mul_mono_le w (fun b ↦ Andrica.Vendor.e (y / ((b : ℝ) + α)))
    hw_nn hwB hw_mono hMu_nn ?_
  intro B' hB'
  rw [Finset.mem_Icc] at hB'
  exact norm_sum_e_shifted_div_dyadic_weyl_one_sixth_all_pos_le hD hB'.1 (hB'.2.trans hB2) hy0 hα0 hα1

end Andrica
