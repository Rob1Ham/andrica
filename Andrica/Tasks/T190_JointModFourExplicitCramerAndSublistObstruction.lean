import Andrica.JointModFourFactorizedResonantGateway
import Andrica.ModularBridgeDischarge
import Andrica.ModularCubicSparsity

/-!
# Task `T190` — Prong `1E / 2` Spectral Boundary Certificates (`2×` Joint Projection Law & Positive-Sublist Obstruction) & `1 (mod 4)` Solved-GRH Progression Theorems

Isolated Neon proof task (`Andrica/Tasks/T190_JointModFourExplicitCramerAndSublistObstruction.lean`).
Read `Andrica/JointModFourFactorizedResonantGateway.lean` (`T174a`),
`Andrica/GuinandWeil.lean` (`fejerTentKernel`),
`Andrica/ModularBridgeDischarge.lean` (`T48`: `exists_all_n_andricaDiffModEq_le_log_of_solvedGRH`), and
`Andrica/ModularCubicSparsity.lean` (`T54`: `exists_card_not_andricaModEqAt_range_le_log_cube_of_solvedGRH`) first!

Formalizes inside Lean's kernel the exact spectral boundary laws of **Prong `1E / 2`** (`Pruned #21` & `Pruned #32`)
together with clean specialized `1 (mod 4)` (`q = 4, a = 1`) Solved-GRH progression theorems:
1. **`T190.1` (`one_mod_four_projection_idempotent_and_variance_le`)**:
   For every odd `m : ℕ`, `((1 + chiFourReal m) / 2) ^ 2 = (1 + chiFourReal m) / 2 = if m % 4 = 1 then 1 else 0`,
   and for all `a b : ℝ`, `((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 = (a ^ 2 + b ^ 2) / 2` and `((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2`
   (certifying why `(1 + χ_{-4}) / 2` halves `L^2` error variance while quartering `(1, 1 mod 4)` product signal!).
2. **`T190.2` (`fejerTentKernel_conj_symm`)**:
   Conjugate symmetry `fejerTentKernel a h (starRingEnd ℂ s) = starRingEnd ℂ (fejerTentKernel a h s)` for all `0 < a`, `0 ≤ h`, `s : ℂ`!
   (*12-Line Proof*: For `x > 0`, `((x : ℝ) : ℂ).arg = 0 ≠ Real.pi` via `Complex.arg_ofReal_of_nonneg hx.le` + `Real.pi_ne_zero.symm`,
   so `Complex.cpow_conj` gives `(x : ℂ) ^ (starRingEnd ℂ s + 1) = starRingEnd ℂ ((x : ℂ) ^ (s + 1))` since `starRingEnd ℂ (x : ℂ) = (x : ℂ)`!
   Apply at `a + 2 * h`, `a + h`, `a` and `map_div₀` / `map_mul` / `map_sub` / `map_add`!)
3. **`T190.3` (`positive_re_sublist_sum_ge_half_l1` — Kernel-Verified `Pruned #21` Positive-Real-Part Zero-Sublist Certificate)**:
   For ANY list `L : List ℂ` and `K : ℂ → ℂ`, let `L_pos := L.filter (fun ρ ↦ 0 < (K ρ).re)`:
   `2 * ((L_pos.map K).sum).re = ((L.map K).sum).re + (L.map (fun ρ ↦ |(K ρ).re|)).sum`!
   Consequently, whenever `0 ≤ ((L.map K).sum).re` (`or ≥ -E`), `((L_pos.map K).sum).re ≥ (1 / 2) * (L.map (fun ρ ↦ |(K ρ).re|)).sum` —
   proving inside Lean's kernel why omitting the Weierstrass product `entireL χ w = G w * ∏ (w - ρ)` allows the true-zero sublist `L_pos`
   to recover `≥ 1 / 2` of the full triangle-inequality `L^1` zero sum!
   (*15-Line Proof*: Induct on `L : List ℂ`! At `ρ :: L`, check `2 * (if 0 < r then r else 0) = r + |r|` for `r := (K ρ).re` via
   `by_cases hr : 0 < r` + `abs_of_pos` / `abs_of_nonpos`!)
4. **`T190.4` (`exists_one_mod_four_rootGap_and_cubic_sparsity_of_solvedGRH`)**:
   Instantiates `T48` (`exists_all_n_andricaDiffModEq_le_log_of_solvedGRH`) and `T54`
   (`exists_card_not_andricaModEqAt_range_le_log_cube_of_solvedGRH`) directly onto the Gaussian-prime progression `p ≡ 1 [MOD 4]`
   (`q = 4, a = 1`, `Nat.Coprime 1 4`), giving zero-bridge all-`n` `O(log p_n(4, 1))` root gaps and global `O((log 2 p_N(4, 1))^3)`
   exception sparsity under `[Fact DirichletLNonvanishingRightOfHalf]`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T190.1 (Idempotence & `1 / 2` Parseval Variance Identity of the `(1 + χ_{-4}) / 2` Projection)**:
Exact algebraic certificate for the `(1 ± χ_{-4}) / 2` mod-`4` split (`Pruned #32`). -/
theorem one_mod_four_projection_idempotent_and_variance_le :
    (∀ m : ℕ, Odd m →
      ((1 + chiFourReal m) / 2) ^ 2 = (1 + chiFourReal m) / 2 ∧
      (1 + chiFourReal m) / 2 = if m % 4 = 1 then 1 else 0) ∧
    (∀ a b : ℝ,
      ((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 = (a ^ 2 + b ^ 2) / 2 ∧
      ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2) := by
  refine ⟨fun m hm ↦ ?_, fun a b ↦ ?_⟩
  · have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
    have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases hm4 with h | h <;> simp [chiFourReal, hm2, h]
  · refine ⟨by ring, ?_⟩
    linarith [sq_nonneg ((a - b) / 2)]

/-- **T190.2 (Exact Schwarz Reflection / Conjugate Symmetry of `fejerTentKernel`)**:
For all `0 < a`, `0 ≤ h`, and `s : ℂ`, `fejerTentKernel a h (conj s) = conj (fejerTentKernel a h s)`. -/
theorem fejerTentKernel_conj_symm {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (s : ℂ) :
    fejerTentKernel a h (starRingEnd ℂ s) = starRingEnd ℂ (fejerTentKernel a h s) := by
  have cpow_conj_pos : ∀ {x : ℝ}, 0 ≤ x → ∀ w : ℂ,
      ((x : ℂ) ^ (starRingEnd ℂ w)) = starRingEnd ℂ ((x : ℂ) ^ w) := by
    intro x hx w
    have harg : (x : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hx]
      exact Real.pi_ne_zero.symm
    simpa [Complex.conj_ofReal] using Complex.cpow_conj (x : ℂ) w harg
  unfold fejerTentKernel
  have ha2h : 0 ≤ a + 2 * h := by linarith
  have hah : 0 ≤ a + h := by linarith
  have hs1 : starRingEnd ℂ s + 1 = starRingEnd ℂ (s + 1) := by
    simp [map_add, map_one]
  rw [hs1]
  rw [cpow_conj_pos ha2h (s + 1), cpow_conj_pos hah (s + 1), cpow_conj_pos ha.le (s + 1)]
  simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat, map_one]

/-- **T190.3 (Kernel-Verified Positive-Real-Part Sublist `L^1` Lower Bound Certificate — `Pruned #21`)**:
For any zero list `L` and kernel `K`, `2 * Re(∑_{ρ ∈ L_pos} K(ρ)) = Re(∑_{ρ ∈ L} K(ρ)) + ∑_{ρ ∈ L} |Re K(ρ)|`,
certifying why Weierstrass product completeness (`entireL χ w = G w * ∏ (w - ρ)`) is indispensable in `Gateways 1E / 1G / 1G'`. -/
theorem positive_re_sublist_sum_eq_and_ge_half_l1 (L : List ℂ) (K : ℂ → ℂ) :
    2 * (((L.filter (fun ρ ↦ 0 < (K ρ).re)).map K).sum).re =
      ((L.map K).sum).re + (L.map (fun ρ ↦ |(K ρ).re|)).sum ∧
    (0 ≤ ((L.map K).sum).re →
      (1 / 2 : ℝ) * (L.map (fun ρ ↦ |(K ρ).re|)).sum ≤
        (((L.filter (fun ρ ↦ 0 < (K ρ).re)).map K).sum).re) := by
  have h_eq :
      2 * (((L.filter (fun ρ ↦ 0 < (K ρ).re)).map K).sum).re =
        ((L.map K).sum).re + (L.map (fun ρ ↦ |(K ρ).re|)).sum := by
    induction L with
    | nil => simp
    | cons ρ L ih =>
      by_cases hpos : 0 < (K ρ).re
      · have hfilt :
            (ρ :: L).filter (fun ρ ↦ 0 < (K ρ).re) =
              ρ :: L.filter (fun ρ ↦ 0 < (K ρ).re) := by
          simp [hpos]
        rw [hfilt, List.map_cons, List.sum_cons, Complex.add_re]
        rw [List.map_cons, List.sum_cons, Complex.add_re]
        rw [List.map_cons, List.sum_cons, abs_of_pos hpos]
        linarith
      · have hfilt :
            (ρ :: L).filter (fun ρ ↦ 0 < (K ρ).re) =
              L.filter (fun ρ ↦ 0 < (K ρ).re) := by
          simp [hpos]
        rw [hfilt, List.map_cons, List.sum_cons, Complex.add_re]
        rw [List.map_cons, List.sum_cons, abs_of_nonpos (not_lt.mp hpos)]
        linarith
  exact ⟨h_eq, fun hsum_nn ↦ by linarith⟩

open Classical in
/-- **T190.4 (Solved-GRH Zero-Bridge All-`n` `O(log p_n(4, 1))` Root-Gap & `O(log^3)` Sparsity for `1 (mod 4)` Primes)**:
Direct zero-bridge specialization of `T48` and `T54` to the `p ≡ 1 (mod 4)` Gaussian-norm prime progression. -/
theorem exists_one_mod_four_rootGap_and_cubic_sparsity_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      andricaDiffModEq 4 1 n ≤ C * Real.log (4 * (nthPrimeModEq 4 1 n : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (((Finset.range N).filter (fun k ↦ ¬ AndricaModEqAt 4 1 k)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrimeModEq 4 1 N : ℝ))) ^ 3) := by
  have ha : Nat.Coprime 1 4 := Nat.coprime_one_left 4
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC_pos, hC⟩ :=
      exists_all_n_andricaDiffModEq_le_log_of_solvedGRH (q := 4) (a := 1) ha
    refine ⟨C, hC_pos, fun n ↦ ?_⟩
    simpa using hC n
  · obtain ⟨C, hC_nn, hC⟩ :=
      exists_card_not_andricaModEqAt_range_le_log_cube_of_solvedGRH (q := 4) (a := 1) ha
    refine ⟨C + 1, by linarith, fun N ↦ ?_⟩
    have hp2 : (2 : ℝ) ≤ (nthPrimeModEq 4 1 N : ℝ) := by
      exact_mod_cast two_le_nthPrimeModEq ha N
    have hlog_nn : 0 ≤ Real.log (2 * (nthPrimeModEq 4 1 N : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hpow_nn : 0 ≤ (Real.log (2 * (nthPrimeModEq 4 1 N : ℝ))) ^ 3 :=
      pow_nonneg hlog_nn 3
    exact (hC N).trans (mul_le_mul_of_nonneg_right (by linarith) hpow_nn)

end Andrica
