import Andrica.SharpSecondDiffL2
import Andrica.SelbergBridgeDischarge

/-!
# Task `T53` — Single-Scale Fixed-`η` `O((log 2X)²)` Shell & Global `O((log 2p_N)³)` Sparsity

Isolated Neon proof task (`Andrica/Tasks/T53_CubicLogSparsity.lean`).
Read `research/mathlib_kb/17_wave14_cubic_sparsity_maxsmoothdiv_2m.md` and
`Andrica/SelbergBridgeDischarge.lean` first!

Shaves a **full `log p_N` power** off Selberg's classical `O(log⁴ p_N)` counterexample bound (`T16`/`T44g`):
instead of summing `g_k^2` over `O(log X)` dyadic gap shells before applying Markov's inequality, we apply
`exists_sharp_symSecondDiff_L2_of_rh` (`SharpSecondDiffL2.lean`) +
`half_eta_sq_mul_sq_le_abs_symSecondDiff_of_primeFree_general` (`SelbergBridgeDischarge.lean`) at the
**single fixed scale `η = 1 / (4 * Real.sqrt X)`** (`X ≥ 2 ^ 56`) on pairwise disjoint subintervals
`I_k = [p_k + 1, p_k + (1 / 2) * Real.sqrt X] ⊆ [X, 3 * X]`, proving:
1. `card_not_andricaAt_shell_le_of_sharp_L2`: `O((log (2 * X))^2)` counterexample count per dyadic shell
   `X ≤ p_k < 2 * X` (`X ≥ 2`),
2. `exists_card_not_andricaAt_shell_le_log_sq_of_rh`: direct `RiemannHypothesis` specialization,
3. `exists_card_not_andricaAt_range_le_log_cube_of_rh`: **zero-bridge global all-`N` `O((log (2 * p_N))^3)`
   counterexample sparsity** under `RiemannHypothesis`, and
4. `exists_card_not_andricaAt_range_le_log_cube_of_solvedGRH`: direct `[Fact DirichletLNonvanishingRightOfHalf]`
   specialization!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

private lemma psiOne_eq_sum_max {x B : ℝ} (hxB : x ≤ B) :
    psiOne x = ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 := by
  unfold psiOne
  by_cases hx : x < 0
  · rw [Nat.floor_of_nonpos hx.le, Finset.Ioc_eq_empty_of_le (Nat.zero_le 0), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hn).1
    have hmax : max (x - (n : ℝ)) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero]
  · push Not at hx
    have hfl : ⌊x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hxB
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊B⌋₊ := Finset.Ioc_subset_Ioc_right hfl
    have hsum1 :
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) =
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hn).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
    rw [hsum1]
    refine Finset.sum_subset hsub fun n hn hn_not ↦ ?_
    have hn_pos : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hn_gt : ⌊x⌋₊ < n := by
      by_contra hle
      exact hn_not (Finset.mem_Ioc.mpr ⟨hn_pos, Nat.le_of_not_lt hle⟩)
    have hlt : x < (n : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]

private lemma integrableOn_symSecondDiffPsiOneErr_sq {X η : ℝ} (hX : 0 ≤ X) (hη : 0 ≤ η) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2)
      (Set.Icc X (3 * X)) := by
  set B : ℝ := 3 * X * (1 + η) ^ 2
  let g : ℝ → ℝ := fun y ↦
    ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
  have hg_cont : Continuous g := by
    refine continuous_finsetSum _ fun n _ ↦ ?_
    exact continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  let F : ℝ → ℝ := fun u ↦
    ((g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) -
      (2 + η) * (g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) +
      (1 + η) * (g u - (u - 1) ^ 2 / 2)) ^ 2
  have hF_cont : Continuous F := by
    have hc0 : Continuous (fun u : ℝ ↦ g u - (u - 1) ^ 2 / 2) :=
      hg_cont.sub (((continuous_id.sub continuous_const).pow 2).div_const 2)
    have hc1 : Continuous (fun u : ℝ ↦ g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) :=
      (hg_cont.comp (continuous_id.mul continuous_const)).sub
        ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
    have hc2 : Continuous (fun u : ℝ ↦ g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) :=
      (hg_cont.comp (continuous_id.mul continuous_const)).sub
        ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
    exact ((hc2.sub (continuous_const.mul hc1)).add (continuous_const.mul hc0)).pow 2
  have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2) F (Set.Icc X (3 * X)) := by
    intro u hu
    have hu0 : 0 ≤ u := hX.trans hu.1
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith
    have h2 : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    have hu_le1 : u ≤ B := by
      dsimp [B]
      calc u ≤ 3 * X := hu.2
        _ ≤ 3 * X * (1 + η) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    have hu_le2 : u * (1 + η) ≤ B := by
      dsimp [B]
      calc u * (1 + η) ≤ (3 * X) * (1 + η) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
        _ ≤ (3 * X) * (1 + η) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hu_le3 : u * (1 + η) ^ 2 ≤ B := by
      dsimp [B]
      exact mul_le_mul_of_nonneg_right hu.2 (by positivity)
    dsimp [F]
    unfold symSecondDiffPsiOneErr psiOneCentered
    rw [psiOne_eq_sum_max hu_le3, psiOne_eq_sum_max hu_le2, psiOne_eq_sum_max hu_le1]
  exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc

open Classical in
/-- **T53.1 (Single-Scale Fixed-`η` `O((log 2X)²)` Dyadic-Shell Counterexample Sparsity)**:
Given the sharp second-difference $L^2$ bound `K * X^4 * η^3 * (log X)^2`, evaluating at the single fixed
scale `η = 1 / (4 * Real.sqrt X)` (`X ≥ 2^56`, with finite prefix `2 ≤ X < 2^56` absorbed into `C`) bounds
the number of Andrica counterexamples in any dyadic shell `[X, 2 * X)` by `C * (log (2 * X))^2`! -/
theorem card_not_andricaAt_shell_le_of_sharp_L2 {K : ℝ} (hK : 0 < K)
    (hL2 : ∀ X' η : ℝ, (2 : ℝ) ^ (48 : ℕ) ≤ X' → 1 / X' ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (X : ℝ), 2 ≤ X →
      ((Finset.filter
          (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧ ¬ AndricaAt k)
          (Finset.range N)).card : ℝ) ≤ C * (Real.log (2 * X)) ^ 2 := by
  refine ⟨(2 : ℝ) ^ (57 : ℕ) + 64 * K, by positivity, ?_⟩
  intro N X hX2
  set sh : Finset ℕ :=
    Finset.filter
      (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧ ¬ AndricaAt k)
      (Finset.range N)
  have hX_pos : 0 < X := by linarith
  have h2X_ge4 : (4 : ℝ) ≤ 2 * X := by linarith
  have hlog2X_gt_one : 1 < Real.log (2 * X) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h1 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h2X_ge4
    linarith
  have hlog2X_ge1 : 1 ≤ Real.log (2 * X) := hlog2X_gt_one.le
  have hlog2X_sq_ge1 : 1 ≤ (Real.log (2 * X)) ^ 2 := one_le_pow₀ hlog2X_ge1
  by_cases hX56 : X < (2 : ℝ) ^ (56 : ℕ)
  · have hsh_sub : sh ⊆ Finset.range (2 ^ 57) := by
      intro k hk
      have hk_lt : (nthPrime k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2.1
      have hk_lt_real : (nthPrime k : ℝ) < ((2 ^ 57 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hk_lt_nat : nthPrime k < 2 ^ 57 := by exact_mod_cast hk_lt_real
      have hk_le : k + 2 ≤ nthPrime k := Nat.add_two_le_nth_prime k
      exact Finset.mem_range.mpr (by omega)
    have hcard_le : (sh.card : ℝ) ≤ (2 : ℝ) ^ (57 : ℕ) := by
      have hnat : sh.card ≤ 2 ^ 57 :=
        (Finset.card_le_card hsh_sub).trans (by rw [Finset.card_range])
      exact_mod_cast hnat
    calc (sh.card : ℝ)
        ≤ (2 : ℝ) ^ (57 : ℕ) := hcard_le
      _ = (2 : ℝ) ^ (57 : ℕ) * 1 := by ring
      _ ≤ (2 : ℝ) ^ (57 : ℕ) * (Real.log (2 * X)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog2X_sq_ge1 (by positivity)
      _ ≤ ((2 : ℝ) ^ (57 : ℕ) + 64 * K) * (Real.log (2 * X)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [hK]
  · push Not at hX56
    have hX48 : (2 : ℝ) ^ (48 : ℕ) ≤ X := by
      have : (2 : ℝ) ^ (48 : ℕ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
      exact this.trans hX56
    have hsqrtX_ge_2_28 : (2 : ℝ) ^ (28 : ℕ) ≤ Real.sqrt X := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : ((2 : ℝ) ^ (28 : ℕ)) ^ 2 = (2 : ℝ) ^ (56 : ℕ) := by norm_num
      linarith
    have hsqrtX_pos : 0 < Real.sqrt X := by
      have : (0 : ℝ) < (2 : ℝ) ^ (28 : ℕ) := by positivity
      linarith
    have hsqrtX_ge4 : 4 ≤ Real.sqrt X := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) := by norm_num
      linarith
    have h4sqrtX_le_X : 4 * Real.sqrt X ≤ X := by
      calc 4 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_right hsqrtX_ge4 hsqrtX_pos.le
        _ = X := Real.mul_self_sqrt hX_pos.le
    set η : ℝ := 1 / (4 * Real.sqrt X)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_lo1 : 1 / X ≤ η := by
      dsimp [η]
      exact one_div_le_one_div_of_le (by positivity) h4sqrtX_le_X
    have hη_hi8 : η ≤ 1 / 8 := by
      dsimp [η]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hη_hi2 : η ≤ 1 / 2 := by linarith
    have hη_lo32 : 32 * (Real.log (8 * X)) ^ 2 / X ≤ η := by
      set q8 : ℝ := (8 * X) ^ (1 / 8 : ℝ)
      have hq8_pos : 0 < q8 := by dsimp [q8]; positivity
      have hq8_pow : q8 ^ (8 : ℕ) = 8 * X := by
        dsimp [q8]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have h8X_gt1 : 1 < 8 * X := by linarith
      have hlog8X_pos : 0 < Real.log (8 * X) := Real.log_pos h8X_gt1
      have hlog8X_le_8q8 : Real.log (8 * X) ≤ 8 * q8 := by
        calc Real.log (8 * X) = Real.log (q8 ^ (8 : ℕ)) := by rw [hq8_pow]
          _ = 8 * Real.log q8 := by rw [Real.log_pow]; norm_num
          _ ≤ 8 * (q8 - 1) := by linarith [Real.log_le_sub_one_of_pos hq8_pos]
          _ ≤ 8 * q8 := by linarith
      have hlog8X_sq_le : (Real.log (8 * X)) ^ 2 ≤ 64 * q8 ^ 2 := by
        calc (Real.log (8 * X)) ^ 2 ≤ (8 * q8) ^ 2 := sq_le_sq' (by linarith) hlog8X_le_8q8
          _ = 64 * q8 ^ 2 := by ring
      have hq8_sq : q8 ^ 2 = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
        dsimp [q8]
        calc ((8 * X) ^ (1 / 8 : ℝ)) ^ 2
          = ((8 * X) ^ (1 / 8 : ℝ)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        _ = (8 * X) ^ ((1 / 8 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_mul (by positivity)]
        _ = (8 * X) ^ (1 / 4 : ℝ) := by norm_num
        _ = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hX_pos.le
      have h8_rpow : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (8 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
      have hX_quarter_ge : (16384 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
        calc (16384 : ℝ) = ((16384 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ X ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num at hX56 ⊢; linarith) (by norm_num)
      have hsqrtX_eq : Real.sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]
        norm_num
      have hX4_nonneg : 0 ≤ X ^ (1 / 4 : ℝ) := by positivity
      have h128_log_le : 128 * (Real.log (8 * X)) ^ 2 ≤ Real.sqrt X := by
        calc 128 * (Real.log (8 * X)) ^ 2
            ≤ 128 * (64 * q8 ^ 2) := mul_le_mul_of_nonneg_left hlog8X_sq_le (by norm_num)
          _ = 8192 * ((8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by rw [hq8_sq]; ring
          _ ≤ 8192 * (2 * X ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8_rpow hX4_nonneg) (by norm_num)
          _ = 16384 * X ^ (1 / 4 : ℝ) := by ring
          _ ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hX_quarter_ge hX4_nonneg
          _ = Real.sqrt X := hsqrtX_eq.symm
      have h32_log_le : 32 * (Real.log (8 * X)) ^ 2 ≤ (1 / 4) * Real.sqrt X := by linarith
      have hdiv_eq : ((1 / 4) * Real.sqrt X) / X = η := by
        dsimp [η]
        rw [div_eq_div_iff hX_pos.ne' (by positivity)]
        nlinarith [Real.mul_self_sqrt hX_pos.le]
      calc 32 * (Real.log (8 * X)) ^ 2 / X
          ≤ ((1 / 4) * Real.sqrt X) / X := div_le_div_of_nonneg_right h32_log_le hX_pos.le
        _ = η := hdiv_eq
    have hL2_X := hL2 X η hX48 hη_lo1 hη_hi2
    have hgap_ge : ∀ k ∈ sh, (nthPrime k : ℝ) + 2 * Real.sqrt X < (nthPrime (k + 1) : ℝ) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_X : X ≤ (nthPrime k : ℝ) := hk_mem.2.1
      have hk_not : ¬ AndricaAt k := hk_mem.2.2.2
      have hk_diff_ge1 : 1 ≤ andricaDiff k := not_lt.mp hk_not
      have hk_diff_lt := andricaDiff_lt_primeGap_div_two_sqrt k
      have hk_lt_div : 1 < (primeGap k : ℝ) / (2 * Real.sqrt (nthPrime k : ℝ)) :=
        hk_diff_ge1.trans_lt hk_diff_lt
      have hden_pos : 0 < 2 * Real.sqrt (nthPrime k : ℝ) := by
        have hp : (0 : ℝ) < (nthPrime k : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime k)
        positivity
      have h2sqrt_lt_gap : 2 * Real.sqrt (nthPrime k : ℝ) < (primeGap k : ℝ) :=
        (one_lt_div hden_pos).mp hk_lt_div
      have hsqrt_mono : Real.sqrt X ≤ Real.sqrt (nthPrime k : ℝ) := Real.sqrt_le_sqrt hk_X
      have hgap_eq : (primeGap k : ℝ) = (nthPrime (k + 1) : ℝ) - (nthPrime k : ℝ) := by
        unfold primeGap
        rw [Nat.cast_sub (nthPrime_lt_succ k).le]
      linarith
    let I : ℕ → Set ℝ := fun k ↦
      Set.Icc ((nthPrime k : ℝ) + 1) ((nthPrime k : ℝ) + (1 / 2) * Real.sqrt X)
    have hI_sub : ∀ k ∈ sh, I k ⊆ Set.Icc X (3 * X) := by
      intro k hk u hu
      have hk_mem := Finset.mem_filter.mp hk
      have hk_lo : X ≤ (nthPrime k : ℝ) := hk_mem.2.1
      have hk_hi : (nthPrime k : ℝ) < 2 * X := hk_mem.2.2.1
      exact ⟨by linarith [hu.1, hk_lo], by linarith [hu.2, hk_hi, h4sqrtX_le_X]⟩
    have hI_disj : Set.Pairwise (↑sh : Set ℕ) (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hsucc : k₁ + 1 ≤ k₂ := hlt
        have hp_le : (nthPrime (k₁ + 1) : ℝ) ≤ (nthPrime k₂ : ℝ) := by
          exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hsucc
        have hgap1 := hgap_ge k₁ hk₁
        have h1 : u ≤ (nthPrime k₁ : ℝ) + (1 / 2) * Real.sqrt X := hu₁.2
        have h2 : (nthPrime k₂ : ℝ) + 1 ≤ u := hu₂.1
        linarith
      · have hsucc : k₂ + 1 ≤ k₁ := hlt
        have hp_le : (nthPrime (k₂ + 1) : ℝ) ≤ (nthPrime k₁ : ℝ) := by
          exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hsucc
        have hgap2 := hgap_ge k₂ hk₂
        have h1 : u ≤ (nthPrime k₂ : ℝ) + (1 / 2) * Real.sqrt X := hu₂.2
        have h2 : (nthPrime k₁ : ℝ) + 1 ≤ u := hu₁.1
        linarith
    have hI_lower :
        ∀ k ∈ sh, ∀ u ∈ I k, (1 / 4) * η ^ 4 * X ^ 4 ≤ (symSecondDiffPsiOneErr u η) ^ 2 := by
      intro k hk u hu
      have hu_sub := hI_sub k hk hu
      have hu1 : X ≤ u := hu_sub.1
      have hu2 : u ≤ 3 * X := hu_sub.2
      have hk_hi : (nthPrime k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2.1
      have hu_le_9_4_X : u ≤ (9 / 4) * X := by linarith [hu.2, hk_hi, h4sqrtX_le_X]
      have hu_lt_next : u * (1 + η) ^ 2 < (nthPrime (k + 1) : ℝ) := by
        have hquad : 2 * η + η ^ 2 ≤ (9 / 4) * η := by nlinarith
        have hmul_bound : u * (2 * η + η ^ 2) ≤ (81 / 64) * Real.sqrt X := by
          calc u * (2 * η + η ^ 2)
              ≤ ((9 / 4) * X) * ((9 / 4) * η) :=
                mul_le_mul hu_le_9_4_X hquad (by positivity) (by positivity)
            _ = (81 / 64) * (X / Real.sqrt X) := by dsimp [η]; ring
            _ = (81 / 64) * Real.sqrt X := by
                congr 1
                rw [div_eq_iff hsqrtX_pos.ne']
                exact (Real.mul_self_sqrt hX_pos.le).symm
        have hgapk := hgap_ge k hk
        calc u * (1 + η) ^ 2 = u + u * (2 * η + η ^ 2) := by ring
          _ ≤ ((nthPrime k : ℝ) + (1 / 2) * Real.sqrt X) + (81 / 64) * Real.sqrt X :=
              add_le_add hu.2 hmul_bound
          _ = (nthPrime k : ℝ) + (113 / 64) * Real.sqrt X := by ring
          _ < (nthPrime k : ℝ) + 2 * Real.sqrt X := by linarith
          _ < (nthPrime (k + 1) : ℝ) := hgapk
      have hno_primes : ∀ p : ℕ, p.Prime → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2) := by
        intro p hp ⟨_, hpb⟩
        have hp_gt : nthPrime k < p := by
          have : (nthPrime k : ℝ) < (p : ℝ) := by linarith [hu.1]
          exact_mod_cast this
        have hp_lt : p < nthPrime (k + 1) := by
          exact_mod_cast hpb.trans_lt hu_lt_next
        have hle_next : nthPrime (k + 1) ≤ p :=
          (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hp_gt
        omega
      have habs :=
        half_eta_sq_mul_sq_le_abs_symSecondDiff_of_primeFree_general
          hX48 hu1 hu2 hη_lo32 hη_hi8 hno_primes
      have hlow : (1 / 2) * η ^ 2 * X ^ 2 ≤ |symSecondDiffPsiOneErr u η| := by
        have hX_sq_le : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX_pos.le hu1 2
        calc (1 / 2) * η ^ 2 * X ^ 2 ≤ (1 / 2) * η ^ 2 * u ^ 2 := by nlinarith
          _ ≤ |symSecondDiffPsiOneErr u η| := habs
      calc (1 / 4) * η ^ 4 * X ^ 4 = ((1 / 2) * η ^ 2 * X ^ 2) ^ 2 := by ring
        _ ≤ |symSecondDiffPsiOneErr u η| ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
        _ = (symSecondDiffPsiOneErr u η) ^ 2 := sq_abs _
    have hf_int :
        MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2)
          (Set.Icc X (3 * X)) :=
      integrableOn_symSecondDiffPsiOneErr_sq hX_pos.le hη_pos.le
    have hI_int_lb :
        ∀ k ∈ sh, ((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4) ≤
          ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 := by
      intro k hk
      have hle_ab : (nthPrime k : ℝ) + 1 ≤ (nthPrime k : ℝ) + (1 / 2) * Real.sqrt X := by linarith
      have hvol_ne_top : MeasureTheory.volume (I k) ≠ ⊤ := by
        dsimp [I]
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      have hvol_real : (1 / 4) * Real.sqrt X ≤ MeasureTheory.volume.real (I k) := by
        dsimp [I]
        rw [Real.volume_real_Icc_of_le hle_ab]
        linarith
      have hset := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Icc hvol_ne_top
        (hI_lower k hk) (hf_int.mono_set (hI_sub k hk))
      calc ((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)
        = ((1 / 4) * η ^ 4 * X ^ 4) * ((1 / 4) * Real.sqrt X) := by ring
      _ ≤ ((1 / 4) * η ^ 4 * X ^ 4) * MeasureTheory.volume.real (I k) :=
          mul_le_mul_of_nonneg_left hvol_real (by positivity)
      _ ≤ ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 := hset
    have hsum_int :
        (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
          ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2 := by
      have h1 :
          (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
            ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 := by
        calc (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4))
          = ∑ _k ∈ sh, (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 :=
              Finset.sum_le_sum hI_int_lb
      have h2 :
          ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 =
            ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneErr u η) ^ 2 := by
        symm
        exact MeasureTheory.integral_biUnion_finset sh (fun _ _ ↦ measurableSet_Icc)
          hI_disj (fun k hk ↦ hf_int.mono_set (hI_sub k hk))
      have h3 :
          ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneErr u η) ^ 2 ≤
            ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2 := by
        refine MeasureTheory.setIntegral_mono_set hf_int
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall ?_)
        intro u hu
        simp only [Set.mem_iUnion, exists_prop] at hu
        rcases hu with ⟨k, hk, huk⟩
        exact hI_sub k hk huk
      exact h1.trans (h2.le.trans h3)
    have hLHS_eq :
        (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4)) =
          ((sh.card : ℝ) / 64) * (X ^ 4 * η ^ 3) := by
      have hη_eq : η = 1 / (4 * Real.sqrt X) := rfl
      calc (sh.card : ℝ) * (((1 / 4) * Real.sqrt X) * ((1 / 4) * η ^ 4 * X ^ 4))
        = (sh.card : ℝ) * ((1 / 16) * Real.sqrt X * η) * (X ^ 4 * η ^ 3) := by ring
      _ = (sh.card : ℝ) * ((1 / 16) * Real.sqrt X * (1 / (4 * Real.sqrt X))) * (X ^ 4 * η ^ 3) := by
            conv_lhs => rw [hη_eq]
      _ = ((sh.card : ℝ) / 64) * (X ^ 4 * η ^ 3) := by
            field_simp [hsqrtX_pos.ne']
            ring
    have hcomb :
        ((sh.card : ℝ) / 64) * (X ^ 4 * η ^ 3) ≤ (K * (Real.log X) ^ 2) * (X ^ 4 * η ^ 3) := by
      linarith [hsum_int, hL2_X]
    have hfac_pos : 0 < X ^ 4 * η ^ 3 := by positivity
    have hdiv_le : (sh.card : ℝ) / 64 ≤ K * (Real.log X) ^ 2 :=
      le_of_mul_le_mul_right hcomb hfac_pos
    have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hlogX_le : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX_pos (by linarith)
    have hlog_sq_le : (Real.log X) ^ 2 ≤ (Real.log (2 * X)) ^ 2 :=
      sq_le_sq' (by linarith) hlogX_le
    calc (sh.card : ℝ)
        ≤ 64 * K * (Real.log X) ^ 2 := by linarith
      _ ≤ 64 * K * (Real.log (2 * X)) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
      _ ≤ ((2 : ℝ) ^ (57 : ℕ) + 64 * K) * (Real.log (2 * X)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (57 : ℕ) := by positivity
          linarith

open Classical in
/-- **T53.2 (Zero-Bridge `O((log 2X)²)` Dyadic-Shell Counterexample Sparsity Under `RiemannHypothesis`)**:
Wires `exists_sharp_symSecondDiff_L2_of_rh` (`SharpSecondDiffL2.lean`) directly into
`card_not_andricaAt_shell_le_of_sharp_L2`. -/
theorem exists_card_not_andricaAt_shell_le_log_sq_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (X : ℝ), 2 ≤ X →
      ((Finset.filter
          (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧ ¬ AndricaAt k)
          (Finset.range N)).card : ℝ) ≤ C * (Real.log (2 * X)) ^ 2 := by
  obtain ⟨K, hK, hL2⟩ := exists_sharp_symSecondDiff_L2_of_rh hRH
  exact card_not_andricaAt_shell_le_of_sharp_L2 hK hL2

open Classical in
/-- **T53.3 (Zero-Bridge Global All-`N` `O((log 2p_N)³)` Counterexample Sparsity Under `RiemannHypothesis`)**:
Sums `exists_card_not_andricaAt_shell_le_log_sq_of_rh` over `O(log (2 * p_N))` dyadic shells `X_j = 2 * 2^j`,
improving global counterexample sparsity across `Finset.range N` from `O(log⁴ p_N)` (`T44f`) to
**`O((log (2 * p_N))^3)`** for every `N : ℕ`! -/
theorem exists_card_not_andricaAt_range_le_log_cube_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by
  obtain ⟨C₀, hC₀, hshell⟩ := exists_card_not_andricaAt_shell_le_log_sq_of_rh hRH
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / Real.log 2, div_nonneg hC₀ hlog2_pos.le, fun N ↦ ?_⟩
  set L : ℕ := Nat.log 2 (nthPrime N / 2)
  let shell : ℕ → Finset ℕ := fun j ↦
    Finset.filter
      (fun k ↦
        ((2 * 2 ^ j : ℕ) : ℝ) ≤ (nthPrime k : ℝ) ∧
          (nthPrime k : ℝ) < 2 * ((2 * 2 ^ j : ℕ) : ℝ) ∧ ¬ AndricaAt k)
      (Finset.range N)
  have hqN_ne : nthPrime N / 2 ≠ 0 :=
    (Nat.div_pos (two_le_nthPrime N) (by norm_num)).ne'
  have hsub :
      Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N) ⊆
        (Finset.range (L + 1)).biUnion shell := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkN, hnot⟩
    have hk_ge : 2 ≤ nthPrime k := two_le_nthPrime k
    have hk_lt_N : nthPrime k < nthPrime N :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hkN
    set qk : ℕ := nthPrime k / 2
    have hqk_ne : qk ≠ 0 := (Nat.div_pos hk_ge (by norm_num)).ne'
    set j : ℕ := Nat.log 2 qk
    have hj_le_L : j ≤ L :=
      Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_log_le_self 2 hqk_ne).trans (Nat.div_le_div_right hk_lt_N.le))
    have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
    have hqk_lt_pow : qk < 2 ^ (j + 1) :=
      (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
    have hlow_nat : 2 * 2 ^ j ≤ nthPrime k :=
      (Nat.mul_le_mul_left 2 hpow_le_qk).trans (Nat.mul_div_le (nthPrime k) 2)
    have hhigh_nat : nthPrime k < 2 * (2 * 2 ^ j) := by
      have hrem : nthPrime k < 2 * (qk + 1) := by
        have hdiv := Nat.div_add_mod (nthPrime k) 2
        have hmod := Nat.mod_lt (nthPrime k) (by norm_num : 0 < 2)
        change 2 * qk + nthPrime k % 2 = nthPrime k at hdiv
        linarith
      have hmul : 2 * (qk + 1) ≤ 2 * (2 ^ (j + 1)) :=
        Nat.mul_le_mul_left 2 hqk_lt_pow
      have hpow : 2 * (2 ^ (j + 1)) = 2 * (2 * 2 ^ j) := by
        rw [pow_succ']
      linarith
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hkN, by exact_mod_cast hlow_nat, by exact_mod_cast hhigh_nat, hnot⟩
  have hcard_le :
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        ∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hshell_bound :
      ∀ j ∈ Finset.range (L + 1),
        ((shell j).card : ℝ) ≤ C₀ * (Real.log (2 * (nthPrime N : ℝ))) ^ 2 := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set X : ℝ := ((2 * 2 ^ j : ℕ) : ℝ)
    have hX_ge_2 : (2 : ℝ) ≤ X := by
      have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hnat : 2 ≤ 2 * 2 ^ j := Nat.le_mul_of_pos_right 2 hpow_ge
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hX_le_N : X ≤ (nthPrime N : ℝ) := by
      have hpow_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hjL
      have hL_le : 2 ^ L ≤ nthPrime N / 2 := Nat.pow_log_le_self 2 hqN_ne
      have hnat : 2 * 2 ^ j ≤ nthPrime N :=
        (Nat.mul_le_mul_left 2 (hpow_le.trans hL_le)).trans (Nat.mul_div_le (nthPrime N) 2)
      simpa [X] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hsh := hshell N X hX_ge_2
    have hlog_nonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * X) ≤ Real.log (2 * (nthPrime N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hpow_le : (Real.log (2 * X)) ^ 2 ≤ (Real.log (2 * (nthPrime N : ℝ))) ^ 2 :=
      sq_le_sq' (by linarith) hlog_le
    exact hsh.trans (mul_le_mul_of_nonneg_left hpow_le hC₀)
  have hsum_le :
      (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ)) ≤
        ((L + 1 : ℕ) : ℝ) * (C₀ * (Real.log (2 * (nthPrime N : ℝ))) ^ 2) := by
    calc (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ))
        ≤ ∑ _j ∈ Finset.range (L + 1), C₀ * (Real.log (2 * (nthPrime N : ℝ))) ^ 2 :=
          Finset.sum_le_sum hshell_bound
      _ = ((L + 1 : ℕ) : ℝ) * (C₀ * (Real.log (2 * (nthPrime N : ℝ))) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL_bound :
      ((L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (nthPrime N : ℝ)) / Real.log 2 := by
    have h2L : 2 ^ L ≤ nthPrime N :=
      (Nat.pow_log_le_self 2 hqN_ne).trans (Nat.div_le_self (nthPrime N) 2)
    have h2L1_nat : 2 ^ (L + 1) ≤ 2 * nthPrime N := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 h2L
    have h2L1_real : (2 : ℝ) ^ (L + 1) ≤ 2 * (nthPrime N : ℝ) := by exact_mod_cast h2L1_nat
    have hlog_mul : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrime N : ℝ)) :=
      Real.le_log_of_pow_le (by norm_num) h2L1_real
    exact (le_div_iff₀ hlog2_pos).mpr hlog_mul
  have hcoef_nonneg : 0 ≤ C₀ * (Real.log (2 * (nthPrime N : ℝ))) ^ 2 := by positivity
  calc ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ)
      ≤ ((L + 1 : ℕ) : ℝ) * (C₀ * (Real.log (2 * (nthPrime N : ℝ))) ^ 2) :=
        hcard_le.trans hsum_le
    _ ≤ (Real.log (2 * (nthPrime N : ℝ)) / Real.log 2) *
          (C₀ * (Real.log (2 * (nthPrime N : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_right hL_bound hcoef_nonneg
    _ = (C₀ / Real.log 2) * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 := by ring

open Classical in
/-- **T53.4 (Zero-Bridge Global All-`N` `O((log 2p_N)³)` Counterexample Sparsity Under Solved GRH)**:
Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem exists_card_not_andricaAt_range_le_log_cube_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrime N : ℝ))) ^ 3 :=
  exists_card_not_andricaAt_range_le_log_cube_of_rh riemannHypothesis

end Andrica
