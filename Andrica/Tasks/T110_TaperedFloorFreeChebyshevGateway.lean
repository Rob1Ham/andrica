import Andrica.FloorFreeChebyshevRemainderGateway

/-!
# Task `T110` — Exact Zero-Floor-Error Smooth-Tapered Chebyshev Remainder Inequality & `(3 / 4) * H` Gateway (`3P'''`)

Isolated Neon proof task (`Andrica/Tasks/T110_TaperedFloorFreeChebyshevGateway.lean`).
Read `Andrica/FloorFreeChebyshevRemainderGateway.lean` (`T107`: `chebyshevPsiRemainder`,
`psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff`, `exists_unconditional_floorFree_chebyshevRemainder_gateway`) and
`research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0 / 148,908` prime violations** in `research/scratch/wave24_floorfree_dpsi_and_kloosterman.py`
and **`0 / 4,999` `D₁` violations** (`exact max = 0.115618 < 1 / 8 = 0.125`) in `research/scratch/wave24_gate0_t110_t113.py`:
1. `sum_chebyshevPsiRemainder_diff_le_weighted_add_harmonic`:
   Because `Chebyshev.psi` is monotone on `ℝ` (`L ≤ U ⟹ ψ(U / d) - ψ(L / d) ≥ 0` identically with **zero** integer
   floor error!), for ANY `D₁ ≤ D₂` and ANY weight `w : ℕ → ℝ` with `w d = 1` on `Finset.Icc 2 D₁` and `0 ≤ w d` on
   `Finset.Ioc D₁ D₂`:
   `∑_{d ∈ Icc 2 D₁} (Δψ(U/d) - Δψ(L/d)) ≤ ∑_{d ∈ Icc 2 D₂} w d * (Δψ(U/d) - Δψ(L/d)) + (U - L) * ∑_{d ∈ Ioc D₁ D₂} w d / d`.
2. `sum_linearTaper_div_Ioc_le_one_eighth`:
   Purely algebraic (`zero` `Real.log` or integrals!) harmonic penalty bound for the `c = 5 / 4` linear taper
   `w(d) = (5 * D₁ - 4 * d : ℝ) / D₁` on `Finset.Ioc D₁ (5 * D₁ / 4)`:
   for **every `D₁ ≥ 1`**, `∑_{d ∈ Ioc D₁ (5 * D₁ / 4)} (((5 * D₁ - 4 * d : ℝ) / D₁) / d) ≤ 1 / 8`!
3. `andricaLinearTaperWeight` & `exists_unconditional_tapered_floorFree_chebyshevRemainder_gateway` (**Endgame Gateway `3P'''`**):
   Combines `T107.3` (`(9 / 10) * H`) with `T110.1` + `T110.2` (`9 / 10 - 1 / 8 = 31 / 40 ≥ 3 / 4`) to establish the
   **100%-GRH-Free, 100%-Floor-Free Smooth-Tapered Real Chebyshev Remainder Gateway (`(3 / 4) * H = 0.75 H`)**!

Complete Proof Guide:
1. **`sum_chebyshevPsiRemainder_diff_le_weighted_add_harmonic` (~35 lines!)**:
   - Split `Finset.Icc 2 D₂`?! Wait: what if `D₁ < 2` (e.g. `D₁ = 0` or `D₁ = 1`)?
     Handle `D₁ < 2` cleanly! Better yet, assume `hD₁ : 1 ≤ D₁` (`then Finset.Icc 2 D₂ = Finset.Icc 2 D₁ ∪ Finset.Ioc D₁ D₂`,
     `Disjoint`, since `2 ≤ d ≤ D₂ ↔ (2 ≤ d ∧ d ≤ D₁) ∨ (D₁ < d ∧ d ≤ D₂)` when `1 ≤ D₁`!).
   - On `Finset.Icc 2 D₁`: `w d = 1`, so `w d * (...) = (...)` (`Finset.sum_congr rfl`).
   - Suffices to show `0 ≤ (∑ d ∈ Finset.Ioc D₁ D₂, w d * (Δψ(U/d) - Δψ(L/d))) + ((U - L : ℕ) : ℝ) * ∑ d ∈ Finset.Ioc D₁ D₂, w d / d`.
   - Rewrite `((U - L : ℕ) : ℝ) * ∑ ...` via `Finset.mul_sum` and combine `← Finset.sum_add_distrib`!
   - For each `d ∈ Finset.Ioc D₁ D₂`: `d ≥ 2 > 0`, `0 ≤ w d` (`hw_nn d hd`), and
     `w d * (chebyshevPsiRemainder (U / d) - chebyshevPsiRemainder (L / d)) + ((U - L : ℕ) : ℝ) * (w d / d)
      = w d * (Chebyshev.psi ((U : ℝ) / d) - Chebyshev.psi ((L : ℝ) / d))` (`unfold chebyshevPsiRemainder`, `rw [Nat.cast_sub hLU]`, `ring`!)!
   - Since `(L : ℝ) / (d : ℝ) ≤ (U : ℝ) / (d : ℝ)` (`div_le_div_of_nonneg_right`), `Chebyshev.psi_mono` (`check exact name via kb_search.py "psi_mono"`: `Chebyshev.psi_mono`!) gives `0 ≤ Chebyshev.psi (U / d) - Chebyshev.psi (L / d)`, so `mul_nonneg` + `Finset.sum_nonneg` closes it!
2. **`sum_linearTaper_div_Ioc_le_one_eighth` (~45 lines, ZERO logs!)**:
   - Set `m : ℕ := D₁ / 4`, `r : ℕ := D₁ % 4`. Note `D₁ = 4 * m + r` (`Nat.div_add_mod` + `omega`), `r < 4`, and
     `5 * D₁ / 4 = D₁ + m` (`by omega`!)!
   - Reindex `d ∈ Finset.Ioc D₁ (5 * D₁ / 4) = Finset.Ioc D₁ (D₁ + m)` via `j ∈ Finset.Icc 1 m ↦ D₁ + j` (`Finset.sum_nbij'`).
   - For each `j ∈ Finset.Icc 1 m`:
     * `5 * (D₁ : ℝ) - 4 * ((D₁ + j : ℕ) : ℝ) = (D₁ : ℝ) - 4 * (j : ℝ) ≥ 0` (`since 4 * j ≤ 4 * m ≤ D₁`!),
     * `(D₁ : ℝ) ≤ ((D₁ + j : ℕ) : ℝ)` (`and 0 < D₁`), so
       `(((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ)) / ((D₁ + j : ℕ) : ℝ) ≤ ((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ) ^ 2`!
   - Now sum `((D₁ : ℝ) - 4 * (j : ℝ))` over `j ∈ Finset.Icc 1 m` by simple induction on `m` (prove a 6-line helper
     `∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2` by `induction m` + `Finset.sum_Icc_succ_top`!):
     `∑ j ∈ Finset.Icc 1 m, ((D₁ : ℝ) - 4 * (j : ℝ)) = (m : ℝ) * (D₁ : ℝ) - 2 * (m : ℝ) * ((m : ℝ) + 1)`!
   - Substitute `(D₁ : ℝ) = 4 * (m : ℝ) + (r : ℝ)` (`0 ≤ m`, `0 ≤ r`):
     `8 * ((m : ℝ) * (4 * m + r) - 2 * m * (m + 1)) = 16 * m^2 + 8 * m * r - 16 * m ≤ 16 * m^2 + 8 * m * r + r^2 = (4 * m + r)^2 = (D₁ : ℝ)^2` (`by nlinarith`!),
     so dividing by `8 * (D₁ : ℝ)^2 > 0` gives `≤ 1 / 8`!
3. **`exists_unconditional_tapered_floorFree_chebyshevRemainder_gateway` (~35 lines!)**:
   - Obtain `⟨N₁, hN₁⟩ := exists_unconditional_floorFree_chebyshevRemainder_gateway` (`T107.3`).
   - Find `N₂` (`via hp_atTop` + `tendsto_rpow_atTop`, just like `T107` lines `366–378`) so for all `n ≥ N₂`, `(16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ)`, which implies `1 ≤ nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))` (`in fact ≥ 2`, see `T107` lines `185–207`!).
   - Set `D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))`, `D₂ := 5 * D₁ / 4` (`D₁ ≤ D₂` since `1 ≤ D₁`? Wait: for `D₁ = 1, 2, 3`, `5 * 1 / 4 = 1 ≥ 1`, `5 * 2 / 4 = 2 ≥ 2`, `5 * 3 / 4 = 3 ≥ 3` — **`D₁ ≤ 5 * D₁ / 4` HOLDS FOR *ALL* `D₁ : ℕ` BY `omega`**!!).
   - Apply `T110.1` + `T110.2` (`with w := andricaLinearTaperWeight D₁`):
     `S_dpsi ≤ (3 / 4) * H + (1 / 8) * H = (7 / 8) * H ≤ (9 / 10) * H` (`since 0 ≤ H`), then apply `hN₁`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Piecewise-linear `c = 5 / 4` cutoff taper equal to `1` on `[0, D₁]` and `(5 D₁ - 4 d) / D₁` on `(D₁, 5 D₁ / 4]`. -/
noncomputable def andricaLinearTaperWeight (D₁ d : ℕ) : ℝ :=
  if d ≤ D₁ then 1
  else if d ≤ 5 * D₁ / 4 then (5 * (D₁ : ℝ) - 4 * (d : ℝ)) / (D₁ : ℝ)
  else 0

/-- **T110.1 (Exact Zero-Floor-Error Weighted Chebyshev Remainder Upper-Bound Inequality)**:
For any `1 ≤ D₁ ≤ D₂`, `L ≤ U`, and weight `w : ℕ → ℝ` equal to `1` on `Icc 2 D₁` and nonnegative on `Ioc D₁ D₂`,
monotonicity of `Chebyshev.psi` gives a zero-rounding upper bound with pure harmonic penalty `(U - L) * ∑ w(d)/d`. -/
theorem sum_chebyshevPsiRemainder_diff_le_weighted_add_harmonic
    {L U D₁ D₂ : ℕ} (hLU : L ≤ U) (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) (w : ℕ → ℝ)
    (hw_one : ∀ d ∈ Finset.Icc 2 D₁, w d = 1)
    (hw_nn : ∀ d ∈ Finset.Ioc D₁ D₂, 0 ≤ w d) :
    (∑ d ∈ Finset.Icc 2 D₁,
      (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
        chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) ≤
    (∑ d ∈ Finset.Icc 2 D₂,
      w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
        chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) +
    ((U - L : ℕ) : ℝ) * ∑ d ∈ Finset.Ioc D₁ D₂, w d / (d : ℝ) := by
  have hsplit : Finset.Icc 2 D₂ = Finset.Icc 2 D₁ ∪ Finset.Ioc D₁ D₂ := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 2 D₁) (Finset.Ioc D₁ D₂) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_Icc] at hd1
    simp only [Finset.mem_Ioc] at hd2
    omega
  have h1 :
      (∑ d ∈ Finset.Icc 2 D₁,
        w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) =
      ∑ d ∈ Finset.Icc 2 D₁,
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hw_one d hd, one_mul]
  have h2 :
      0 ≤ (∑ d ∈ Finset.Ioc D₁ D₂,
          w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) +
        ((U - L : ℕ) : ℝ) * ∑ d ∈ Finset.Ioc D₁ D₂, w d / (d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun d hd ↦ ?_
    have hd_mem := hd
    rw [Finset.mem_Ioc] at hd_mem
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hid :
        w d * (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))) +
          ((U - L : ℕ) : ℝ) * (w d / (d : ℝ)) =
        w d * (Chebyshev.psi ((U : ℝ) / (d : ℝ)) - Chebyshev.psi ((L : ℝ) / (d : ℝ))) := by
      unfold chebyshevPsiRemainder
      rw [Nat.cast_sub hLU]
      ring
    rw [hid]
    refine mul_nonneg (hw_nn d hd) ?_
    have hle : (L : ℝ) / (d : ℝ) ≤ (U : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hLU) hd_pos.le
    exact sub_nonneg.mpr (Chebyshev.psi_mono hle)
  rw [hsplit, Finset.sum_union hdisj, h1]
  linarith

private lemma sum_Icc_one_cast_eq (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast
    ring

/-- **T110.2 (Log-Free Polynomial Harmonic Penalty Bound for Linear Taper `c = 5 / 4`)**:
For every `D₁ ≥ 1`, the harmonic tail penalty of `(5 D₁ - 4 d) / D₁` over `Ioc D₁ (5 D₁ / 4)` is at most `1 / 8`. -/
theorem sum_linearTaper_div_Ioc_le_one_eighth {D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    (∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4),
      ((5 * (D₁ : ℝ) - 4 * (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ)) ≤ 1 / 8 := by
  set m : ℕ := D₁ / 4
  set r : ℕ := D₁ % 4
  have hdiv_mod : 4 * m + r = D₁ := Nat.div_add_mod D₁ 4
  have hr_lt : r < 4 := Nat.mod_lt D₁ (by omega)
  have h5_eq : 5 * D₁ / 4 = D₁ + m := by omega
  have hImg : Finset.Ioc D₁ (D₁ + m) = (Finset.Icc 1 m).image (D₁ + ·) := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨d - D₁, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      omega
  rw [h5_eq, hImg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hle_sum :
      (∑ j ∈ Finset.Icc 1 m,
        ((5 * (D₁ : ℝ) - 4 * ((D₁ + j : ℕ) : ℝ)) / (D₁ : ℝ)) / ((D₁ + j : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.Icc 1 m, ((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hDj_ge : (D₁ : ℝ) ≤ ((D₁ + j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : D₁ ≤ D₁ + j)
    have hnum_eq : 5 * (D₁ : ℝ) - 4 * ((D₁ + j : ℕ) : ℝ) = (D₁ : ℝ) - 4 * (j : ℝ) := by
      push_cast
      ring
    have h4j_le : (4 : ℝ) * (j : ℝ) ≤ (D₁ : ℝ) := by
      exact_mod_cast (by omega : 4 * j ≤ D₁)
    have hnum_nn : 0 ≤ (D₁ : ℝ) - 4 * (j : ℝ) := by linarith
    rw [hnum_eq]
    have hterm_nn : 0 ≤ ((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ) := div_nonneg hnum_nn hD₁_pos.le
    calc
      (((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ)) / ((D₁ + j : ℕ) : ℝ)
        ≤ (((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ)) / (D₁ : ℝ) :=
          div_le_div_of_nonneg_left hterm_nn hD₁_pos hDj_ge
      _ = ((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ) ^ 2 := by rw [div_div, sq]
  have hsum_eq :
      (∑ j ∈ Finset.Icc 1 m, ((D₁ : ℝ) - 4 * (j : ℝ)) / (D₁ : ℝ) ^ 2) =
        ((m : ℝ) * (D₁ : ℝ) - 2 * (m : ℝ) * ((m : ℝ) + 1)) / (D₁ : ℝ) ^ 2 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, ← Finset.mul_sum, sum_Icc_one_cast_eq]
    have hm_sub : m + 1 - 1 = m := by omega
    rw [hm_sub]
    ring
  have hD₁_R : (D₁ : ℝ) = 4 * (m : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_mod.symm
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hpoly : 8 * ((m : ℝ) * (D₁ : ℝ) - 2 * (m : ℝ) * ((m : ℝ) + 1)) ≤ (D₁ : ℝ) ^ 2 := by
    rw [hD₁_R]
    nlinarith
  have hD₁_sq_pos : (0 : ℝ) < (D₁ : ℝ) ^ 2 := by positivity
  have hle_eighth :
      ((m : ℝ) * (D₁ : ℝ) - 2 * (m : ℝ) * ((m : ℝ) + 1)) / (D₁ : ℝ) ^ 2 ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hD₁_sq_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  linarith

/-- **T110.3 (Endgame Gateway `3P'''` — 100%-GRH-Free, 100%-Floor-Free Smooth-Tapered Chebyshev Remainder Gateway)**:
Unconditionally reduces `AndricaAt n` to a `(3 / 4) * H` bound on the smooth-tapered real Chebyshev remainder sum
`∑_{d=2}^{5 D₁ / 4} w(d) (Δψ(U_n / d) - Δψ(p_n / d))` (`where D₁ = p_n / ⌊p_n^{51/100}⌋`). -/
theorem exists_unconditional_tapered_floorFree_chebyshevRemainder_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))
      (∑ d ∈ Finset.Icc 2 (5 * D₁ / 4),
        andricaLinearTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (3 / 4 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_floorFree_chebyshevRemainder_gateway
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hev : ∀ᶠ n in Filter.atTop, (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) :=
    hp_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max N₁ N₂, fun n hn htap ↦ ?_⟩
  set K : ℕ := Nat.floor ((nthPrime n : ℝ) ^ (51 / 100 : ℝ))
  set D₁ : ℕ := nthPrime n / K
  have hp16 : (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) :=
    hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := lt_of_lt_of_le (by positivity) hp16
  have hp1_le : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hK_pos : 0 < K := by
    have hrpow_ge1 : (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (51 / 100 : ℝ) :=
      Real.one_le_rpow hp1_le (by norm_num)
    exact Nat.floor_pos.mpr hrpow_ge1
  have hK_le_p : K ≤ nthPrime n := by
    have h1 : (K : ℝ) ≤ (nthPrime n : ℝ) ^ (51 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
    have h2 : (nthPrime n : ℝ) ^ (51 / 100 : ℝ) ≤ (nthPrime n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num : (51 / 100 : ℝ) ≤ 1)
    exact_mod_cast le_trans h1 h2
  have hD₁_pos : 1 ≤ D₁ := Nat.div_pos hK_le_p hK_pos
  have hD₁_le : D₁ ≤ 5 * D₁ / 4 := by omega
  have hU_eq : counterexampleUpper n = nthPrime n + andricaSpan n := by
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hLU : nthPrime n ≤ counterexampleUpper n := by omega
  have hU_sub : counterexampleUpper n - nthPrime n = andricaSpan n := by omega
  have hw_one : ∀ d ∈ Finset.Icc 2 D₁, andricaLinearTaperWeight D₁ d = 1 := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    unfold andricaLinearTaperWeight
    split_ifs <;> first | rfl | omega
  have hw_Ioc : ∀ d ∈ Finset.Ioc D₁ (5 * D₁ / 4),
      andricaLinearTaperWeight D₁ d = (5 * (D₁ : ℝ) - 4 * (d : ℝ)) / (D₁ : ℝ) := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    unfold andricaLinearTaperWeight
    split_ifs <;> first | omega | rfl
  have hw_nn : ∀ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), 0 ≤ andricaLinearTaperWeight D₁ d := by
    intro d hd
    rw [hw_Ioc d hd]
    rw [Finset.mem_Ioc] at hd
    have hD₁_R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
    have h4d_le : (4 : ℝ) * (d : ℝ) ≤ 5 * (D₁ : ℝ) := by
      exact_mod_cast (by omega : 4 * d ≤ 5 * D₁)
    exact div_nonneg (by linarith) hD₁_R.le
  have hmain := sum_chebyshevPsiRemainder_diff_le_weighted_add_harmonic
    hLU hD₁_pos hD₁_le (andricaLinearTaperWeight D₁) hw_one hw_nn
  have hharm_eq :
      (∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), andricaLinearTaperWeight D₁ d / (d : ℝ)) =
        ∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4),
          ((5 * (D₁ : ℝ) - 4 * (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hw_Ioc d hd]
  have hharm_le :
      (∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), andricaLinearTaperWeight D₁ d / (d : ℝ)) ≤ 1 / 8 := by
    rw [hharm_eq]
    exact sum_linearTaper_div_Ioc_le_one_eighth hD₁_pos
  have hH_nn : (0 : ℝ) ≤ (andricaSpan n : ℝ) := Nat.cast_nonneg _
  have hrem :
      (∑ d ∈ Finset.Icc 2 D₁,
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) := by
    rw [hU_sub] at hmain
    have hmul :
        (andricaSpan n : ℝ) *
          (∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), andricaLinearTaperWeight D₁ d / (d : ℝ)) ≤
          (andricaSpan n : ℝ) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hharm_le hH_nn
    linarith
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hrem

end Andrica
