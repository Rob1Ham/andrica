import Andrica.HybridSelbergDyadicBilinearL2
import Andrica.ModularBridgeDischarge

/-!
# Task `T166` — Solved-GRH Character & Joint `(ζ, L(·, χ))` Hybrid Dyadic Bilinear `O_q(√X (log X)^{3/2})` Theorem

Isolated Neon proof task (`Andrica/Tasks/T166_CharHybridDyadicBilinearL2.lean`).
Read `Andrica/HybridSelbergDyadicBilinearL2.lean` (`T146`, whole file — `523` lines, especially
`psiOne_eq_sum_max_T146`, `sq_setIntegral_le_mul_setIntegral_sq`, `hybrid_dyadic_windows_pairwise_disjoint`,
and `exists_hybrid_dyadic_bilinear_symSecondDiff_bound_of_rh`) and `Andrica/ModularBridgeDischarge.lean`
(lines `215–250` and `2598–2612`) first!

Formalizes the Prong 1E / 2 joint `(ζ, L(·, χ))` hybrid Selberg dyadic bilinear $L^2$ theorem under
`[Fact DirichletLNonvanishingRightOfHalf]` (`ready for zero-assumption pairing in unconditional/AndricaUnconditional.lean`):
1. `exists_char_symSecondDiff_sharp_L2_of_solvedGRH`:
   Direct zero-bridge `O_q(X^4 η^3 (log X)^2)` dyadic $L^2$ bound for `symSecondDiffPsiOneChar χ` (`χ ≠ 1`)
   under `[Fact DirichletLNonvanishingRightOfHalf]`, wiring `T47A`, `T47B`, and `T47C`.
2. `exists_char_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH`:
   Uniform `M`-independent `O_q(√X √((log X)^3))` hybrid dyadic bilinear bound for `‖symSecondDiffPsiOneChar χ y (1/√X)‖`
   across all `1 ≤ M` with `2 * M + 1 ≤ √X / 2`, using `hybrid_dyadic_windows_pairwise_disjoint` (`T146.1`),
   continuity of `y ↦ ‖symSecondDiffPsiOneChar χ y η‖` on `Set.Icc X' (3 * X')` (rewrite each sum on `[1, ⌊y⌋₊]` as a
   fixed sum on `Finset.Icc 1 ⌊3 * X' * (1 + η)^2⌋₊` using `((max (y - n) 0 : ℝ) : ℂ)`, identical to
   `psiOneCharSum_eq_sum_max` in `ModularBridgeDischarge.lean`!), per-window Cauchy–Schwarz, disjoint union additivity,
   and `T166.1` at `X' = X / (2 * M) ≥ 2^48 ≥ 100000`!
3. `exists_joint_modEq_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH`:
   Joint `(ζ, {L(·, χ)}_{χ ≠ 1})` progression-projected hybrid dyadic bilinear `O_q(√X √((log X)^3))` bound for any
   `[NeZero q]` (in particular `q = 4, a = 1`, i.e., `1 (mod 4)` Gaussian annulus coupling `(ζ, L(·, χ_{-4}))`!),
   combining `T146.3` (`symSecondDiffPsiOneErr`) with `T166.2` summed over `χ ∈ Finset.univ.erase 1`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

open Classical in
/-- Joint `(ζ, {L(·, χ)}_{χ ≠ 1})` character-orthogonality symmetric second-difference error for `(q, a)`
(at `q = 4, a = 1`, this is `symSecondDiffPsiOneErr u η + Re(symSecondDiffPsiOneChar χ_{-4} u η)`). -/
noncomputable def symSecondDiffPsiOneJointModEq (q a : ℕ) (u η : ℝ) : ℝ :=
  symSecondDiffPsiOneErr u η +
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      (χ (a : ZMod q)⁻¹ * symSecondDiffPsiOneChar χ u η).re

private lemma psiOne_eq_sum_max_T166 {x B : ℝ} (hxB : x ≤ B) :
    psiOne x = ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 := by
  unfold psiOne
  by_cases hx : x < 0
  · rw [Nat.floor_of_nonpos hx.le, Finset.Ioc_eq_empty_of_le (Nat.zero_le 0), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    rw [max_eq_right (by linarith), mul_zero]
  · push Not at hx
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊B⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxB)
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

private lemma continuousOn_symSecondDiffPsiOneErr_Icc_T166 {X η : ℝ} (hX : 0 ≤ X) (hη : 0 ≤ η) :
    ContinuousOn (fun u : ℝ ↦ symSecondDiffPsiOneErr u η) (Set.Icc X (3 * X)) := by
  set B : ℝ := 3 * X * (1 + η) ^ 2
  let g : ℝ → ℝ := fun y ↦
    ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
  have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  let F : ℝ → ℝ := fun u ↦
    (g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) -
      (2 + η) * (g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) +
      (1 + η) * (g u - (u - 1) ^ 2 / 2)
  have hF_cont : Continuous F := by
    have hc0 : Continuous (fun u : ℝ ↦ g u - (u - 1) ^ 2 / 2) :=
      hg_cont.sub (((continuous_id.sub continuous_const).pow 2).div_const 2)
    have hc1 : Continuous (fun u : ℝ ↦ g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) :=
      (hg_cont.comp (continuous_id.mul continuous_const)).sub
        ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
    have hc2 : Continuous (fun u : ℝ ↦ g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) :=
      (hg_cont.comp (continuous_id.mul continuous_const)).sub
        ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
    exact (hc2.sub (continuous_const.mul hc1)).add (continuous_const.mul hc0)
  have hcongr : Set.EqOn (fun u : ℝ ↦ symSecondDiffPsiOneErr u η) F (Set.Icc X (3 * X)) := by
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
    rw [psiOne_eq_sum_max_T166 hu_le3, psiOne_eq_sum_max_T166 hu_le2,
      psiOne_eq_sum_max_T166 hu_le1]
  exact hF_cont.continuousOn.congr hcongr

private lemma sum_Icc_char_eq_sum_max_T166 {q : ℕ} (χ : DirichletCharacter ℂ q)
    {y B : ℝ} (hyB : y ≤ B) :
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) =
      ∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ) := by
  by_cases hy : y < 0
  · rw [Nat.floor_of_nonpos hy.le, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [max_eq_right (by linarith), Complex.ofReal_zero, mul_zero]
  · push Not at hy
    have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊B⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hyB)
    have hsum1 :
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) =
          ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
            χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
      push_cast
      rfl
    rw [hsum1]
    refine Finset.sum_subset hsub fun n hn hn_not ↦ ?_
    have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_gt : ⌊y⌋₊ < n := by
      by_contra hle
      exact hn_not (Finset.mem_Icc.mpr ⟨hn_pos, Nat.le_of_not_lt hle⟩)
    have hlt : y < (n : ℝ) := by
      have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    rw [max_eq_right (sub_nonpos.mpr hlt.le), Complex.ofReal_zero, mul_zero]

private lemma continuousOn_symSecondDiffPsiOneChar_Icc_T166 {q : ℕ}
    (χ : DirichletCharacter ℂ q) {X η : ℝ} (hX : 0 ≤ X) (hη : 0 ≤ η) :
    ContinuousOn (fun u : ℝ ↦ symSecondDiffPsiOneChar χ u η) (Set.Icc X (3 * X)) := by
  set B : ℝ := 3 * X * (1 + η) ^ 2
  let g : ℝ → ℂ := fun y ↦
    ∑ n ∈ Finset.Icc 1 ⌊B⌋₊,
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ)
  have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
    continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).max continuous_const))
  let F : ℝ → ℂ := fun u ↦
    g (u * (1 + η) ^ 2) - ((2 + η : ℝ) : ℂ) * g (u * (1 + η)) + ((1 + η : ℝ) : ℂ) * g u
  have hF_cont : Continuous F := by
    have hc1 : Continuous (fun u : ℝ ↦ g (u * (1 + η))) :=
      hg_cont.comp (continuous_id.mul continuous_const)
    have hc2 : Continuous (fun u : ℝ ↦ g (u * (1 + η) ^ 2)) :=
      hg_cont.comp (continuous_id.mul continuous_const)
    exact (hc2.sub (continuous_const.mul hc1)).add (continuous_const.mul hg_cont)
  have hcongr : Set.EqOn (fun u : ℝ ↦ symSecondDiffPsiOneChar χ u η) F (Set.Icc X (3 * X)) := by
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
    unfold symSecondDiffPsiOneChar
    rw [sum_Icc_char_eq_sum_max_T166 χ hu_le3, sum_Icc_char_eq_sum_max_T166 χ hu_le2,
      sum_Icc_char_eq_sum_max_T166 χ hu_le1]
  exact hF_cont.continuousOn.congr hcongr

private lemma sq_setIntegral_le_mul_setIntegral_sq_T166
    {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg1 : MeasureTheory.IntegrableOn g (Set.Icc a b))
    (hg2 : MeasureTheory.IntegrableOn (fun y ↦ (g y) ^ 2) (Set.Icc a b)) :
    (∫ y : ℝ in Set.Icc a b, g y) ^ 2 ≤
      (b - a) * ∫ y : ℝ in Set.Icc a b, (g y) ^ 2 := by
  set s : Set ℝ := Set.Icc a b
  set L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hvol_real : MeasureTheory.volume.real s = L := Real.volume_real_Icc_of_le hab.le
  set J : ℝ := ∫ y : ℝ in s, g y
  set c : ℝ := J / L
  have hc_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ c ^ 2) s :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hdiff_int : MeasureTheory.IntegrableOn (fun y : ℝ ↦ (g y) ^ 2 - 2 * c * g y) s :=
    hg2.sub (hg1.const_mul (2 * c))
  have h_nonneg : 0 ≤ ∫ y : ℝ in s, ((g y) ^ 2 - 2 * c * g y + c ^ 2) := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Icc fun y _ ↦ ?_
    have hsq : 0 ≤ (g y - c) ^ 2 := sq_nonneg (g y - c)
    linarith
  have h_eval :
      (∫ y : ℝ in s, ((g y) ^ 2 - 2 * c * g y + c ^ 2)) =
        (∫ y : ℝ in s, (g y) ^ 2) - 2 * c * J + L * c ^ 2 := by
    have hadd := MeasureTheory.integral_add hdiff_int hc_int
    have hsub := MeasureTheory.integral_sub hg2 (hg1.const_mul (2 * c))
    have hmul : (∫ y : ℝ in s, 2 * c * g y) = 2 * c * J :=
      MeasureTheory.integral_const_mul (2 * c) g
    have hconst : (∫ _ : ℝ in s, c ^ 2) = L * c ^ 2 := by
      rw [MeasureTheory.setIntegral_const, hvol_real, smul_eq_mul]
    rw [hadd, hsub, hmul, hconst]
  have h_alg :
      (∫ y : ℝ in s, (g y) ^ 2) - 2 * c * J + L * c ^ 2 =
        (∫ y : ℝ in s, (g y) ^ 2) - J ^ 2 / L := by
    dsimp [c]
    field_simp [hL_pos.ne']
    ring
  have h_div : J ^ 2 / L ≤ ∫ y : ℝ in s, (g y) ^ 2 := by linarith
  exact (div_le_iff₀ hL_pos).mp h_div |>.trans_eq (by ring)

private lemma hybrid_dyadic_bilinear_of_L2_bound_T166
    {K X : ℝ} {M : ℕ} {g : ℝ → ℝ}
    (hK_pos : 0 < K)
    (hX : (2 : ℝ) ^ (96 : ℕ) ≤ X) (hM : 1 ≤ M)
    (hM_hi : 2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2)
    (hg_cont : ContinuousOn g (Set.Icc (X / (2 * (M : ℝ))) (3 * (X / (2 * (M : ℝ))))))
    (hg_L2 :
      (∫ y : ℝ in Set.Icc (X / (2 * (M : ℝ))) (3 * (X / (2 * (M : ℝ)))), (g y) ^ 2) ≤
        K * (X / (2 * (M : ℝ))) ^ 4 * (1 / Real.sqrt X) ^ 3 *
          (Real.log (X / (2 * (M : ℝ)))) ^ 2) :
    |((2 * (M : ℝ)) / Real.sqrt X) ^ 2 *
      ∑ u ∈ Finset.Ioc M (2 * M),
        ArithmeticFunction.vonMangoldt u *
          (∫ y : ℝ in Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ))), g y)| ≤
      Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) := by
  have hlog4_pos : 0 < Real.log 4 + 4 := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hX_pos : 0 < X := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrt_lb : (2 : ℝ) ^ (48 : ℕ) ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ((2 : ℝ) ^ (48 : ℕ)) ^ 2 = (2 : ℝ) ^ (96 : ℕ) := by norm_num
      _ ≤ X := hX
  have hsqrt_pos : 0 < Real.sqrt X := by positivity
  have hsqrt_sq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_pos.le
  have hX_ge_two : (2 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set X' : ℝ := X / (2 * (M : ℝ))
  set h_N : ℝ := Real.sqrt X / (2 * (M : ℝ))
  set η : ℝ := 1 / Real.sqrt X
  have hh_pos : 0 < h_N := div_pos hsqrt_pos (by positivity)
  have h2M_le_half_sqrt : 2 * (M : ℝ) ≤ Real.sqrt X / 2 := by linarith
  have hX'_ge_two_sqrt : 2 * Real.sqrt X ≤ X' := by
    have h2 : X / (Real.sqrt X / 2) ≤ X / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) h2M_le_half_sqrt
    have h3 : X / (Real.sqrt X / 2) = 2 * Real.sqrt X := by
      field_simp [hsqrt_pos.ne']
      linarith [Real.mul_self_sqrt hX_pos.le]
    linarith
  have hX'_lb : (2 : ℝ) ^ (48 : ℕ) ≤ X' := by
    have : (2 : ℝ) ^ (48 : ℕ) ≤ 2 * (2 : ℝ) ^ (48 : ℕ) := by linarith
    linarith
  have hX'_pos : 0 < X' := by positivity
  have hX'_le_X : X' ≤ X := by
    have h2M_ge_two : (2 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    exact div_le_self hX_pos.le (by linarith)
  have hg_int : MeasureTheory.IntegrableOn g (Set.Icc X' (3 * X')) :=
    hg_cont.integrableOn_compact isCompact_Icc
  have hg2_int : MeasureTheory.IntegrableOn (fun y : ℝ ↦ (g y) ^ 2) (Set.Icc X' (3 * X')) :=
    (hg_cont.pow 2).integrableOn_compact isCompact_Icc
  obtain ⟨hI_sub, hI_disj⟩ := hybrid_dyadic_windows_pairwise_disjoint hX hM hM_hi
  let I : ℕ → Set ℝ := fun u ↦ Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + h_N)
  have hJ_sq_le :
      ∀ u ∈ Finset.Ioc M (2 * M),
        (∫ y : ℝ in I u, g y) ^ 2 ≤ h_N * ∫ y : ℝ in I u, (g y) ^ 2 := by
    intro u hu
    have hab : X / (u : ℝ) < X / (u : ℝ) + h_N := by linarith
    have hsub_u : I u ⊆ Set.Icc X' (3 * X') := hI_sub u hu
    have h_le := sq_setIntegral_le_mul_setIntegral_sq_T166 hab (hg_int.mono_set hsub_u)
      (hg2_int.mono_set hsub_u)
    simpa [I, add_sub_cancel_left] using h_le
  have hsum_J_sq :
      ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2 ≤
        h_N * (K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) := by
    have h1 :
        ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2 ≤
          ∑ u ∈ Finset.Ioc M (2 * M), h_N * ∫ y : ℝ in I u, (g y) ^ 2 :=
      Finset.sum_le_sum hJ_sq_le
    have h2 :
        ∑ u ∈ Finset.Ioc M (2 * M), h_N * ∫ y : ℝ in I u, (g y) ^ 2 =
          h_N * ∑ u ∈ Finset.Ioc M (2 * M), ∫ y : ℝ in I u, (g y) ^ 2 := by
      rw [← Finset.mul_sum]
    have h3 :
        ∑ u ∈ Finset.Ioc M (2 * M), ∫ y : ℝ in I u, (g y) ^ 2 =
          ∫ y : ℝ in ⋃ u ∈ Finset.Ioc M (2 * M), I u, (g y) ^ 2 := by
      symm
      exact MeasureTheory.integral_biUnion_finset (Finset.Ioc M (2 * M))
        (fun _ _ ↦ measurableSet_Icc) hI_disj (fun u hu ↦ hg2_int.mono_set (hI_sub u hu))
    have h4 :
        ∫ y : ℝ in ⋃ u ∈ Finset.Ioc M (2 * M), I u, (g y) ^ 2 ≤
          ∫ y : ℝ in Set.Icc X' (3 * X'), (g y) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_set hg2_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall ?_)
      intro y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      rcases hy with ⟨u, hu, hyu⟩
      exact hI_sub u hu hyu
    calc ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2
        ≤ h_N * ∑ u ∈ Finset.Ioc M (2 * M), ∫ y : ℝ in I u, (g y) ^ 2 := by linarith
      _ = h_N * ∫ y : ℝ in ⋃ u ∈ Finset.Ioc M (2 * M), I u, (g y) ^ 2 := by rw [h3]
      _ ≤ h_N * ∫ y : ℝ in Set.Icc X' (3 * X'), (g y) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 hh_pos.le
      _ ≤ h_N * (K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) :=
          mul_le_mul_of_nonneg_left hg_L2 hh_pos.le
  have hlogX'_le : (Real.log X') ^ 2 ≤ (Real.log X) ^ 2 := by
    have hX'_ge_one : 1 ≤ X' := le_trans (by norm_num) hX'_lb
    have h0 : 0 ≤ Real.log X' := Real.log_nonneg hX'_ge_one
    have h1 : Real.log X' ≤ Real.log X := Real.log_le_log hX'_pos hX'_le_X
    exact pow_le_pow_left₀ h0 h1 2
  have hJ_bound_clean :
      ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2 ≤
        K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2 := by
    have h_alg : h_N * X' ^ 4 * η ^ 3 = X ^ 3 / (32 * (M : ℝ) ^ 5) := by
      dsimp [h_N, X', η]
      field_simp [hM_pos.ne', hsqrt_pos.ne']
      rw [hsqrt_sq]
      ring
    calc ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2
        ≤ h_N * (K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) := hsum_J_sq
      _ = K * (h_N * X' ^ 4 * η ^ 3) * (Real.log X') ^ 2 := by ring
      _ = K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X') ^ 2 := by rw [h_alg]
      _ ≤ K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_left hlogX'_le (by positivity)
  have hΛ_sq_sum :
      ∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2 ≤
        2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X := by
    have h_term :
        ∀ u ∈ Finset.Ioc M (2 * M),
          (ArithmeticFunction.vonMangoldt u) ^ 2 ≤
            ArithmeticFunction.vonMangoldt u * Real.log X := by
      intro u hu
      rw [Finset.mem_Ioc] at hu
      have hu_pos : 0 < u := lt_of_le_of_lt (Nat.zero_le M) hu.1
      have hu_le_X : (u : ℝ) ≤ X := by
        have hu_le_2M : (u : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hu.2
        have hsqrt_le_X : Real.sqrt X ≤ X := by
          have h1 : (1 : ℝ) ≤ Real.sqrt X := le_trans (by norm_num) hsqrt_lb
          calc Real.sqrt X = Real.sqrt X * 1 := (mul_one _).symm
            _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
            _ = X := Real.mul_self_sqrt hX_pos.le
        linarith
      have hlog_u : Real.log (u : ℝ) ≤ Real.log X := Real.log_le_log (by positivity) hu_le_X
      have hΛ_le : ArithmeticFunction.vonMangoldt u ≤ Real.log X :=
        ArithmeticFunction.vonMangoldt_le_log.trans hlog_u
      calc (ArithmeticFunction.vonMangoldt u) ^ 2
          = ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt u := sq _
        _ ≤ ArithmeticFunction.vonMangoldt u * Real.log X :=
            mul_le_mul_of_nonneg_left hΛ_le ArithmeticFunction.vonMangoldt_nonneg
    have h_sum1 :
        ∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2 ≤
          (∑ u ∈ Finset.Ioc M (2 * M), ArithmeticFunction.vonMangoldt u) * Real.log X := by
      calc ∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2
          ≤ ∑ u ∈ Finset.Ioc M (2 * M), ArithmeticFunction.vonMangoldt u * Real.log X :=
            Finset.sum_le_sum h_term
        _ = (∑ u ∈ Finset.Ioc M (2 * M), ArithmeticFunction.vonMangoldt u) * Real.log X := by
            rw [← Finset.sum_mul]
    have h_sum_psi :
        ∑ u ∈ Finset.Ioc M (2 * M), ArithmeticFunction.vonMangoldt u ≤
          Chebyshev.psi (2 * (M : ℝ)) := by
      rw [Chebyshev.psi_eq_sum_Icc]
      have hfl : ⌊2 * (M : ℝ)⌋₊ = 2 * M := by
        rw [show 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hfl]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      intro u hu
      rw [Finset.mem_Ioc] at hu
      rw [Finset.mem_Icc]
      omega
    have h_psi_le : Chebyshev.psi (2 * (M : ℝ)) ≤ (Real.log 4 + 4) * (2 * (M : ℝ)) :=
      Chebyshev.psi_le_const_mul_self (by positivity)
    calc ∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2
        ≤ (∑ u ∈ Finset.Ioc M (2 * M), ArithmeticFunction.vonMangoldt u) * Real.log X := h_sum1
      _ ≤ Chebyshev.psi (2 * (M : ℝ)) * Real.log X :=
          mul_le_mul_of_nonneg_right h_sum_psi hlogX_pos.le
      _ ≤ ((Real.log 4 + 4) * (2 * (M : ℝ))) * Real.log X :=
          mul_le_mul_of_nonneg_right h_psi_le hlogX_pos.le
      _ = 2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X := by ring
  set S : ℝ :=
    ∑ u ∈ Finset.Ioc M (2 * M), ArithmeticFunction.vonMangoldt u * ∫ y : ℝ in I u, g y
  have hCS :
      S ^ 2 ≤
        (∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2) *
          ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M (2 * M))
      (fun u ↦ ArithmeticFunction.vonMangoldt u)
      (fun u ↦ ∫ y : ℝ in I u, g y)
  have hS_sq :
      S ^ 2 ≤
        (2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X) *
          (K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2) := by
    calc S ^ 2
        ≤ (∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2) *
            ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2 := hCS
      _ ≤ (2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X) *
            ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, g y) ^ 2 :=
          mul_le_mul_of_nonneg_right hΛ_sq_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X) *
            (K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left hJ_bound_clean (by positivity)
  have hnorm_sq :
      (((2 * (M : ℝ)) / Real.sqrt X) ^ 2 * S) ^ 2 ≤
        (Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3)) ^ 2 := by
    have hpow4 : ((2 * (M : ℝ)) / Real.sqrt X) ^ 4 = 16 * (M : ℝ) ^ 4 / X ^ 2 := by
      rw [div_pow]
      have hsqrt4 : Real.sqrt X ^ 4 = X ^ 2 := by
        calc Real.sqrt X ^ 4 = (Real.sqrt X ^ 2) ^ 2 := by ring
          _ = X ^ 2 := by rw [hsqrt_sq]
      rw [hsqrt4]
      ring
    have h_lhs_eq :
        (((2 * (M : ℝ)) / Real.sqrt X) ^ 2 * S) ^ 2 =
          ((2 * (M : ℝ)) / Real.sqrt X) ^ 4 * S ^ 2 := by ring
    have h_rhs_eq :
        (Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3)) ^ 2 =
          ((Real.log 4 + 4) * K) * X * (Real.log X) ^ 3 := by
      have h1 : Real.sqrt ((Real.log 4 + 4) * K) ^ 2 = (Real.log 4 + 4) * K :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt ((Real.log X) ^ 3) ^ 2 = (Real.log X) ^ 3 :=
        Real.sq_sqrt (by positivity)
      calc (Real.sqrt ((Real.log 4 + 4) * K) * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3)) ^ 2
          = Real.sqrt ((Real.log 4 + 4) * K) ^ 2 * Real.sqrt X ^ 2 *
              Real.sqrt ((Real.log X) ^ 3) ^ 2 := by ring
        _ = ((Real.log 4 + 4) * K) * X * (Real.log X) ^ 3 := by rw [h1, hsqrt_sq, h2]
    rw [h_lhs_eq, h_rhs_eq]
    calc ((2 * (M : ℝ)) / Real.sqrt X) ^ 4 * S ^ 2
        ≤ ((2 * (M : ℝ)) / Real.sqrt X) ^ 4 *
            ((2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X) *
              (K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2)) :=
          mul_le_mul_of_nonneg_left hS_sq (by positivity)
      _ = (16 * (M : ℝ) ^ 4 / X ^ 2) *
            ((2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X) *
              (K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2)) := by rw [hpow4]
      _ = ((Real.log 4 + 4) * K) * X * (Real.log X) ^ 3 := by
          field_simp [hM_pos.ne', hX_pos.ne']
          ring
  exact abs_le_of_sq_le_sq hnorm_sq (by positivity)

/-- **T166.1 (Zero-Bridge Character Symmetric Second-Difference Sharp $L^2$ Bound Under Solved GRH)**:
For every `[NeZero q]` and non-principal `χ : DirichletCharacter ℂ q` (`χ ≠ 1`),
`∫ u in Set.Icc X (3 * X), ‖symSecondDiffPsiOneChar χ u η‖ ^ 2 ≤ K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2`. -/
theorem exists_char_symSecondDiff_sharp_L2_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), ‖symSecondDiffPsiOneChar χ u η‖ ^ 2) ≤
        K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 :=
  exists_char_symSecondDiff_sharp_L2_of_factorization χ
    (fun hx ↦ psiOneChar_eq_smoothedPerron_vertical_two hχ hx)
    (exists_quarterLine_zero_factorization_of_char_grh hχ Fact.out)

/-- **T166.2 (Uniform `M`-Independent Hybrid Dyadic Bilinear $L^2$ Bound for `symSecondDiffPsiOneChar`)**:
Under `[Fact DirichletLNonvanishingRightOfHalf]`, for every `[NeZero q]` and `χ ≠ 1`, the short-window norm
bilinear sum across `u ∈ (M, 2M]` is `O_q(√X (log X)^{3/2})` uniformly across all `1 ≤ M` with `2M + 1 ≤ √X / 2`. -/
theorem exists_char_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ),
      (2 : ℝ) ^ (96 : ℕ) ≤ X → 1 ≤ M → 2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2 →
        ((2 * (M : ℝ)) / Real.sqrt X) ^ 2 *
          (∑ u ∈ Finset.Ioc M (2 * M),
            ArithmeticFunction.vonMangoldt u *
              (∫ y : ℝ in Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ))),
                ‖symSecondDiffPsiOneChar χ y (1 / Real.sqrt X)‖)) ≤
          C * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) := by
  obtain ⟨K, hK_pos, hL2⟩ := exists_char_symSecondDiff_sharp_L2_of_solvedGRH hχ
  have hlog4_pos : 0 < Real.log 4 + 4 := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    linarith
  refine ⟨Real.sqrt ((Real.log 4 + 4) * K), Real.sqrt_pos.mpr (mul_pos hlog4_pos hK_pos), ?_⟩
  intro X M hX hM hM_hi
  have hX_pos : 0 < X := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrt_lb : (2 : ℝ) ^ (48 : ℕ) ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ((2 : ℝ) ^ (48 : ℕ)) ^ 2 = (2 : ℝ) ^ (96 : ℕ) := by norm_num
      _ ≤ X := hX
  have hsqrt_pos : 0 < Real.sqrt X := by positivity
  set X' : ℝ := X / (2 * (M : ℝ))
  set η : ℝ := 1 / Real.sqrt X
  have hη_pos : 0 < η := div_pos one_pos hsqrt_pos
  have h2M_le_half_sqrt : 2 * (M : ℝ) ≤ Real.sqrt X / 2 := by linarith
  have hX'_ge_two_sqrt : 2 * Real.sqrt X ≤ X' := by
    have h2 : X / (Real.sqrt X / 2) ≤ X / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) h2M_le_half_sqrt
    have h3 : X / (Real.sqrt X / 2) = 2 * Real.sqrt X := by
      field_simp [hsqrt_pos.ne']
      linarith [Real.mul_self_sqrt hX_pos.le]
    linarith
  have hX'_lb : 100000 ≤ X' := by
    have h48 : (100000 : ℝ) ≤ 2 * (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hX'_pos : 0 < X' := by positivity
  have h1_div_X'_le_η : 1 / X' ≤ η := by
    have h_eq : 1 / X' = 2 * (M : ℝ) / X := by dsimp [X']; rw [one_div_div]
    rw [h_eq]
    calc 2 * (M : ℝ) / X
        ≤ (Real.sqrt X / 2) / X := div_le_div_of_nonneg_right h2M_le_half_sqrt hX_pos.le
      _ ≤ Real.sqrt X / X := div_le_div_of_nonneg_right (by linarith) hX_pos.le
      _ = 1 / Real.sqrt X := by
          field_simp [hX_pos.ne', hsqrt_pos.ne']
          exact Real.sq_sqrt hX_pos.le
  have hη_le_half : η ≤ 1 / 2 := by
    have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt X := le_trans (by norm_num) hsqrt_lb
    exact one_div_le_one_div_of_le (by norm_num) h2_le_sqrt
  have hg_cont :
      ContinuousOn (fun y : ℝ ↦ ‖symSecondDiffPsiOneChar χ y η‖) (Set.Icc X' (3 * X')) :=
    (continuousOn_symSecondDiffPsiOneChar_Icc_T166 χ hX'_pos.le hη_pos.le).norm
  have hg_L2 :
      (∫ y : ℝ in Set.Icc X' (3 * X'), ‖symSecondDiffPsiOneChar χ y η‖ ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2 :=
    hL2 X' η hX'_lb h1_div_X'_le_η hη_le_half
  exact (le_abs_self _).trans
    (hybrid_dyadic_bilinear_of_L2_bound_T166 hK_pos hX hM hM_hi hg_cont hg_L2)

/-- **T166.3 (Solved-GRH Joint `(ζ, L(·, χ))` Progression-Projected Hybrid Dyadic Bilinear `O_q(√X (log X)^{3/2})` Theorem)**:
Combines `T146.3` (`ζ`) with `T166.2` (`χ ≠ 1` mod `q`) to bound any `|w u| ≤ Λ(u)`-weighted hybrid dyadic bilinear
sum of `symSecondDiffPsiOneJointModEq q a` by `C * √X * √((log X)^3)` uniformly in `M` and `w`. -/
theorem exists_joint_modEq_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] (q a : ℕ) [NeZero q] :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ) (w : ℕ → ℝ),
      (∀ u ∈ Finset.Ioc M (2 * M), |w u| ≤ ArithmeticFunction.vonMangoldt u) →
      (2 : ℝ) ^ (96 : ℕ) ≤ X → 1 ≤ M → 2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2 →
        |((2 * (M : ℝ)) / Real.sqrt X) ^ 2 *
          ∑ u ∈ Finset.Ioc M (2 * M),
            w u *
              (∫ y : ℝ in Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ))),
                symSecondDiffPsiOneJointModEq q a y (1 / Real.sqrt X))| ≤
          C * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) := by
  classical
  obtain ⟨K₀, hK₀_pos, hL2₀⟩ := exists_sharp_symSecondDiff_L2_of_rh riemannHypothesis
  have hlog4_pos : 0 < Real.log 4 + 4 := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    linarith
  let C₀ : ℝ := Real.sqrt ((Real.log 4 + 4) * K₀)
  have hC₀_pos : 0 < C₀ := Real.sqrt_pos.mpr (mul_pos hlog4_pos hK₀_pos)
  let s : Finset (DirichletCharacter ℂ q) := Finset.univ.erase (1 : DirichletCharacter ℂ q)
  let C_fn : DirichletCharacter ℂ q → ℝ := fun χ ↦
    if hχ : χ = 1 then 0
    else Classical.choose (exists_char_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH hχ)
  have hC_fn_nn : ∀ χ, 0 ≤ C_fn χ := by
    intro χ
    dsimp [C_fn]
    split_ifs with hχ
    · exact le_rfl
    · exact (Classical.choose_spec
        (exists_char_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH hχ)).1.le
  have hC_fn_bound :
      ∀ χ ∈ s, ∀ (X : ℝ) (M : ℕ),
        (2 : ℝ) ^ (96 : ℕ) ≤ X → 1 ≤ M → 2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2 →
          ((2 * (M : ℝ)) / Real.sqrt X) ^ 2 *
            (∑ u ∈ Finset.Ioc M (2 * M),
              ArithmeticFunction.vonMangoldt u *
                (∫ y : ℝ in Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ))),
                  ‖symSecondDiffPsiOneChar χ y (1 / Real.sqrt X)‖)) ≤
            C_fn χ * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) := by
    intro χ hχ X M hX hM hM_hi
    have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    dsimp [C_fn]
    split_ifs with h1
    · exact absurd h1 hne
    · exact (Classical.choose_spec
        (exists_char_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH h1)).2 X M hX hM hM_hi
  refine ⟨C₀ + ∑ χ ∈ s, C_fn χ,
    add_pos_of_pos_of_nonneg hC₀_pos (Finset.sum_nonneg fun χ _ ↦ hC_fn_nn χ), ?_⟩
  intro X M w hw hX hM hM_hi
  have hX_pos : 0 < X := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrt_lb : (2 : ℝ) ^ (48 : ℕ) ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ((2 : ℝ) ^ (48 : ℕ)) ^ 2 = (2 : ℝ) ^ (96 : ℕ) := by norm_num
      _ ≤ X := hX
  have hsqrt_pos : 0 < Real.sqrt X := by positivity
  set X' : ℝ := X / (2 * (M : ℝ))
  set h_N : ℝ := Real.sqrt X / (2 * (M : ℝ))
  set η : ℝ := 1 / Real.sqrt X
  have hη_pos : 0 < η := div_pos one_pos hsqrt_pos
  have h2M_le_half_sqrt : 2 * (M : ℝ) ≤ Real.sqrt X / 2 := by linarith
  have hX'_ge_two_sqrt : 2 * Real.sqrt X ≤ X' := by
    have h2 : X / (Real.sqrt X / 2) ≤ X / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) h2M_le_half_sqrt
    have h3 : X / (Real.sqrt X / 2) = 2 * Real.sqrt X := by
      field_simp [hsqrt_pos.ne']
      linarith [Real.mul_self_sqrt hX_pos.le]
    linarith
  have hX'_lb : (2 : ℝ) ^ (48 : ℕ) ≤ X' := by
    have : (2 : ℝ) ^ (48 : ℕ) ≤ 2 * (2 : ℝ) ^ (48 : ℕ) := by linarith
    linarith
  have hX'_pos : 0 < X' := by positivity
  have h1_div_X'_le_η : 1 / X' ≤ η := by
    have h_eq : 1 / X' = 2 * (M : ℝ) / X := by dsimp [X']; rw [one_div_div]
    rw [h_eq]
    calc 2 * (M : ℝ) / X
        ≤ (Real.sqrt X / 2) / X := div_le_div_of_nonneg_right h2M_le_half_sqrt hX_pos.le
      _ ≤ Real.sqrt X / X := div_le_div_of_nonneg_right (by linarith) hX_pos.le
      _ = 1 / Real.sqrt X := by
          field_simp [hX_pos.ne', hsqrt_pos.ne']
          exact Real.sq_sqrt hX_pos.le
  have hη_le_half : η ≤ 1 / 2 := by
    have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt X := le_trans (by norm_num) hsqrt_lb
    exact one_div_le_one_div_of_le (by norm_num) h2_le_sqrt
  have herr_cont : ContinuousOn (fun y : ℝ ↦ symSecondDiffPsiOneErr y η) (Set.Icc X' (3 * X')) :=
    continuousOn_symSecondDiffPsiOneErr_Icc_T166 hX'_pos.le hη_pos.le
  have herr_abs_cont :
      ContinuousOn (fun y : ℝ ↦ |symSecondDiffPsiOneErr y η|) (Set.Icc X' (3 * X')) :=
    herr_cont.abs
  have herr_abs_L2 :
      (∫ y : ℝ in Set.Icc X' (3 * X'), |symSecondDiffPsiOneErr y η| ^ 2) ≤
        K₀ * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2 := by
    simpa [sq_abs] using hL2₀ X' η hX'_lb h1_div_X'_le_η hη_le_half
  have herr_bound :
      ((2 * (M : ℝ)) / Real.sqrt X) ^ 2 *
        ∑ u ∈ Finset.Ioc M (2 * M),
          ArithmeticFunction.vonMangoldt u *
            (∫ y : ℝ in Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + h_N), |symSecondDiffPsiOneErr y η|) ≤
        C₀ * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) :=
    (le_abs_self _).trans
      (hybrid_dyadic_bilinear_of_L2_bound_T166 hK₀_pos hX hM hM_hi herr_abs_cont herr_abs_L2)
  have hchar_cont : ∀ χ : DirichletCharacter ℂ q,
      ContinuousOn (fun y : ℝ ↦ symSecondDiffPsiOneChar χ y η) (Set.Icc X' (3 * X')) :=
    fun χ ↦ continuousOn_symSecondDiffPsiOneChar_Icc_T166 χ hX'_pos.le hη_pos.le
  have hjoint_cont :
      ContinuousOn (fun y : ℝ ↦ symSecondDiffPsiOneJointModEq q a y η) (Set.Icc X' (3 * X')) := by
    have hsum_cont :
        ContinuousOn
          (fun y : ℝ ↦ ∑ χ ∈ s, (χ (a : ZMod q)⁻¹ * symSecondDiffPsiOneChar χ y η).re)
          (Set.Icc X' (3 * X')) := by
      refine continuousOn_finsetSum s fun χ _ ↦ ?_
      exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (hchar_cont χ))
    change ContinuousOn
      (fun y : ℝ ↦ symSecondDiffPsiOneErr y η +
        ∑ χ ∈ s, (χ (a : ZMod q)⁻¹ * symSecondDiffPsiOneChar χ y η).re)
      (Set.Icc X' (3 * X'))
    exact herr_cont.add hsum_cont
  have herr_int_shell :
      MeasureTheory.IntegrableOn (fun y : ℝ ↦ |symSecondDiffPsiOneErr y η|) (Set.Icc X' (3 * X')) :=
    herr_abs_cont.integrableOn_compact isCompact_Icc
  have hchar_norm_int_shell : ∀ χ : DirichletCharacter ℂ q,
      MeasureTheory.IntegrableOn (fun y : ℝ ↦ ‖symSecondDiffPsiOneChar χ y η‖)
        (Set.Icc X' (3 * X')) :=
    fun χ ↦ (hchar_cont χ).norm.integrableOn_compact isCompact_Icc
  have hjoint_int_shell :
      MeasureTheory.IntegrableOn (fun y : ℝ ↦ symSecondDiffPsiOneJointModEq q a y η)
        (Set.Icc X' (3 * X')) :=
    hjoint_cont.integrableOn_compact isCompact_Icc
  obtain ⟨hI_sub, _⟩ := hybrid_dyadic_windows_pairwise_disjoint hX hM hM_hi
  let I : ℕ → Set ℝ := fun u ↦ Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + h_N)
  have hpt : ∀ y : ℝ,
      |symSecondDiffPsiOneJointModEq q a y η| ≤
        |symSecondDiffPsiOneErr y η| + ∑ χ ∈ s, ‖symSecondDiffPsiOneChar χ y η‖ := by
    intro y
    unfold symSecondDiffPsiOneJointModEq
    change |symSecondDiffPsiOneErr y η +
        ∑ χ ∈ s, (χ (a : ZMod q)⁻¹ * symSecondDiffPsiOneChar χ y η).re| ≤ _
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    calc ‖χ (a : ZMod q)⁻¹‖ * ‖symSecondDiffPsiOneChar χ y η‖
        ≤ 1 * ‖symSecondDiffPsiOneChar χ y η‖ :=
          mul_le_mul_of_nonneg_right (norm_dirichletCharacter_le_one χ _) (norm_nonneg _)
      _ = ‖symSecondDiffPsiOneChar χ y η‖ := one_mul _
  have hu_bound : ∀ u ∈ Finset.Ioc M (2 * M),
      |w u * ∫ y : ℝ in I u, symSecondDiffPsiOneJointModEq q a y η| ≤
        ArithmeticFunction.vonMangoldt u *
          ((∫ y : ℝ in I u, |symSecondDiffPsiOneErr y η|) +
            ∑ χ ∈ s, ∫ y : ℝ in I u, ‖symSecondDiffPsiOneChar χ y η‖) := by
    intro u hu
    have hsub_u : I u ⊆ Set.Icc X' (3 * X') := hI_sub u hu
    have h_joint_int_u :
        MeasureTheory.IntegrableOn (fun y : ℝ ↦ symSecondDiffPsiOneJointModEq q a y η) (I u) :=
      hjoint_int_shell.mono_set hsub_u
    have h_err_int_u :
        MeasureTheory.IntegrableOn (fun y : ℝ ↦ |symSecondDiffPsiOneErr y η|) (I u) :=
      herr_int_shell.mono_set hsub_u
    have h_char_int_u : ∀ χ ∈ s,
        MeasureTheory.IntegrableOn (fun y : ℝ ↦ ‖symSecondDiffPsiOneChar χ y η‖) (I u) :=
      fun χ _ ↦ (hchar_norm_int_shell χ).mono_set hsub_u
    have h_sum_int_u :
        MeasureTheory.IntegrableOn (fun y : ℝ ↦ ∑ χ ∈ s, ‖symSecondDiffPsiOneChar χ y η‖) (I u) :=
      MeasureTheory.integrable_finsetSum s h_char_int_u
    have h_rhs_int_u :
        MeasureTheory.IntegrableOn
          (fun y : ℝ ↦ |symSecondDiffPsiOneErr y η| + ∑ χ ∈ s, ‖symSecondDiffPsiOneChar χ y η‖)
          (I u) :=
      h_err_int_u.add h_sum_int_u
    have h_int_abs :
        |∫ y : ℝ in I u, symSecondDiffPsiOneJointModEq q a y η| ≤
          (∫ y : ℝ in I u, |symSecondDiffPsiOneErr y η|) +
            ∑ χ ∈ s, ∫ y : ℝ in I u, ‖symSecondDiffPsiOneChar χ y η‖ := by
      calc |∫ y : ℝ in I u, symSecondDiffPsiOneJointModEq q a y η|
          ≤ ∫ y : ℝ in I u, |symSecondDiffPsiOneJointModEq q a y η| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun y : ℝ ↦ symSecondDiffPsiOneJointModEq q a y η)
                (μ := MeasureTheory.volume.restrict (I u))
        _ ≤ ∫ y : ℝ in I u,
              (|symSecondDiffPsiOneErr y η| + ∑ χ ∈ s, ‖symSecondDiffPsiOneChar χ y η‖) :=
            MeasureTheory.setIntegral_mono_on h_joint_int_u.abs h_rhs_int_u measurableSet_Icc
              fun y _ ↦ hpt y
        _ = (∫ y : ℝ in I u, |symSecondDiffPsiOneErr y η|) +
              ∫ y : ℝ in I u, (∑ χ ∈ s, ‖symSecondDiffPsiOneChar χ y η‖) :=
            MeasureTheory.integral_add h_err_int_u h_sum_int_u
        _ = (∫ y : ℝ in I u, |symSecondDiffPsiOneErr y η|) +
              ∑ χ ∈ s, ∫ y : ℝ in I u, ‖symSecondDiffPsiOneChar χ y η‖ := by
            congr 1
            exact MeasureTheory.integral_finsetSum s h_char_int_u
    rw [abs_mul]
    exact mul_le_mul (hw u hu) h_int_abs (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  set pref : ℝ := ((2 * (M : ℝ)) / Real.sqrt X) ^ 2
  have hpref_nn : 0 ≤ pref := sq_nonneg _
  calc |pref * ∑ u ∈ Finset.Ioc M (2 * M), w u * ∫ y : ℝ in I u, symSecondDiffPsiOneJointModEq q a y η|
      = pref * |∑ u ∈ Finset.Ioc M (2 * M), w u * ∫ y : ℝ in I u, symSecondDiffPsiOneJointModEq q a y η| := by
        rw [abs_mul, abs_of_nonneg hpref_nn]
    _ ≤ pref * ∑ u ∈ Finset.Ioc M (2 * M),
          |w u * ∫ y : ℝ in I u, symSecondDiffPsiOneJointModEq q a y η| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpref_nn
    _ ≤ pref * ∑ u ∈ Finset.Ioc M (2 * M),
          ArithmeticFunction.vonMangoldt u *
            ((∫ y : ℝ in I u, |symSecondDiffPsiOneErr y η|) +
              ∑ χ ∈ s, ∫ y : ℝ in I u, ‖symSecondDiffPsiOneChar χ y η‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu_bound) hpref_nn
    _ = pref * ((∑ u ∈ Finset.Ioc M (2 * M),
          ArithmeticFunction.vonMangoldt u * ∫ y : ℝ in I u, |symSecondDiffPsiOneErr y η|) +
          ∑ χ ∈ s, ∑ u ∈ Finset.Ioc M (2 * M),
            ArithmeticFunction.vonMangoldt u * ∫ y : ℝ in I u, ‖symSecondDiffPsiOneChar χ y η‖) := by
        congr 1
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
    _ = pref * (∑ u ∈ Finset.Ioc M (2 * M),
          ArithmeticFunction.vonMangoldt u * ∫ y : ℝ in I u, |symSecondDiffPsiOneErr y η|) +
          ∑ χ ∈ s, pref * (∑ u ∈ Finset.Ioc M (2 * M),
            ArithmeticFunction.vonMangoldt u * ∫ y : ℝ in I u, ‖symSecondDiffPsiOneChar χ y η‖) := by
        rw [mul_add]
        congr 1
        exact Finset.mul_sum s _ pref
    _ ≤ C₀ * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) +
          ∑ χ ∈ s, C_fn χ * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) := by
        refine add_le_add herr_bound (Finset.sum_le_sum fun χ hχ ↦ ?_)
        exact hC_fn_bound χ hχ X M hX hM hM_hi
    _ = (C₀ + ∑ χ ∈ s, C_fn χ) * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) := by
        simp_rw [← Finset.sum_mul]
        ring

end Andrica
