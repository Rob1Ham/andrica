import Andrica.SharpSecondDiffL2
import Andrica.SelbergBridgeDischarge
import Andrica.GRHLean
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Task `T146` — Hybrid Selberg Dyadic Bilinear Second-Difference $L^2$ Bound (`O(√X (log X)^{3/2})`)

Isolated Neon proof task (`Andrica/Tasks/T146_HybridSelbergDyadicBilinearL2.lean`).
Read `research/mathlib_kb/14_wave11_selberg_dirichlet_poly_hyperbola.md` and
`Andrica/SelbergBridgeDischarge.lean` (lines 376–451, 597–649) first.

Formalizes the exact hybrid dyadic bilinear Cauchy–Schwarz + Selberg $L^2$ theorem discovered in
Wave 32 (`research/scratch/wave32_hybrid_mvt_rh_bilinear.py`), eliminating `100%` of the
`X^{1/4 - α/2}` power loss of naive variable-length bilinear sums:
1. `hybrid_dyadic_windows_pairwise_disjoint`: For `(2 : ℝ) ^ (96 : ℕ) ≤ X`, `1 ≤ M`, and
   `2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2`, the short cofactor windows
   `I_u = Set.Icc (X / u) (X / u + √X / (2 * M))` (`u ∈ Finset.Ioc M (2 * M)`) all lie inside
   the single Selberg dyadic shell `Set.Icc (X / (2 * M)) (3 * (X / (2 * M)))` and are pairwise
   disjoint (`X / u₂ + √X / (2 * M) < X / u₁` for `u₁ < u₂`, since `u₁ * u₂ < 2 * M * √X`).
2. `exists_hybrid_dyadic_bilinear_symSecondDiff_bound_of_rh`: Combining per-window Cauchy–Schwarz
   `(∫_{I_u} f)^2 ≤ (√X / (2 * M)) * ∫_{I_u} f^2` (`via 0 ≤ ∫_{I_u} (f y - c)^2`), disjoint union
   additivity (`MeasureTheory.integral_biUnion_finset`), `exists_sharp_symSecondDiff_L2_of_rh` at
   `X' = X / (2 * M) ≥ 2^48` and `η = 1 / √X`, and Chebyshev's bound
   `∑_{u ∈ Ioc M (2M)} Λ(u)^2 ≤ log X * Chebyshev.psi (2 * M) ≤ C₀ * M * log X`
   (`Chebyshev.psi_le_const_mul_self` + `ArithmeticFunction.vonMangoldt_le_log`) proves the
   uniformly `M`-independent `O(√X * √((log X)^3))` bilinear bound across all `1 ≤ M` with
   `2 * M + 1 ≤ √X / 2`.
3. `exists_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH`: Direct `[Fact DirichletLNonvanishingRightOfHalf]`
   specialization via `Andrica.riemannHypothesis` (`Andrica/GRHLean.lean`).

Do NOT edit any other file. Keep every `theorem` name and signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

private lemma psiOne_eq_sum_max_T146 {x B : ℝ} (hxB : x ≤ B) :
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

private lemma continuousOn_symSecondDiffPsiOneErr_Icc {X η : ℝ} (hX : 0 ≤ X) (hη : 0 ≤ η) :
    ContinuousOn (fun u : ℝ ↦ symSecondDiffPsiOneErr u η) (Set.Icc X (3 * X)) := by
  set B : ℝ := 3 * X * (1 + η) ^ 2
  let g : ℝ → ℝ := fun y ↦
    ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
  have hg_cont : Continuous g := by
    refine continuous_finsetSum _ fun n _ ↦ ?_
    exact continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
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
    rw [psiOne_eq_sum_max_T146 hu_le3, psiOne_eq_sum_max_T146 hu_le2,
      psiOne_eq_sum_max_T146 hu_le1]
  exact hF_cont.continuousOn.congr hcongr

private lemma sq_setIntegral_le_mul_setIntegral_sq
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

/-- **T146.1 (Pairwise Disjointness & Shell Inclusion of Hybrid Dyadic Cofactor Windows)**:
Whenever `(2 : ℝ) ^ (96 : ℕ) ≤ X`, `1 ≤ M`, and `2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2`, the intervals
`Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ)))` for `u ∈ Finset.Ioc M (2 * M)`
all lie inside `Set.Icc (X / (2 * (M : ℝ))) (3 * (X / (2 * (M : ℝ))))` and are pairwise disjoint. -/
theorem hybrid_dyadic_windows_pairwise_disjoint {X : ℝ} {M : ℕ}
    (hX : (2 : ℝ) ^ (96 : ℕ) ≤ X) (hM : 1 ≤ M)
    (hM_hi : 2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2) :
    (∀ u ∈ Finset.Ioc M (2 * M),
      Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ))) ⊆
        Set.Icc (X / (2 * (M : ℝ))) (3 * (X / (2 * (M : ℝ))))) ∧
    Set.Pairwise (↑(Finset.Ioc M (2 * M)) : Set ℕ) (fun u₁ u₂ ↦
      Disjoint
        (Set.Icc (X / (u₁ : ℝ)) (X / (u₁ : ℝ) + Real.sqrt X / (2 * (M : ℝ))))
        (Set.Icc (X / (u₂ : ℝ)) (X / (u₂ : ℝ) + Real.sqrt X / (2 * (M : ℝ))))) := by
  have hX_pos : 0 < X := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrt_lb : (2 : ℝ) ^ (48 : ℕ) ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ((2 : ℝ) ^ (48 : ℕ)) ^ 2 = (2 : ℝ) ^ (96 : ℕ) := by norm_num
      _ ≤ X := hX
  have hsqrt_pos : 0 < Real.sqrt X := by positivity
  have hsqrt_le_X : Real.sqrt X ≤ X := by
    have h1 : (1 : ℝ) ≤ Real.sqrt X := le_trans (by norm_num) hsqrt_lb
    calc Real.sqrt X = Real.sqrt X * 1 := (mul_one _).symm
      _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
      _ = X := Real.mul_self_sqrt hX_pos.le
  set X' : ℝ := X / (2 * (M : ℝ))
  set h_N : ℝ := Real.sqrt X / (2 * (M : ℝ))
  have hh_le_X' : h_N ≤ X' :=
    div_le_div_of_nonneg_right hsqrt_le_X (by positivity)
  constructor
  · intro u hu y hy
    rw [Finset.mem_Ioc] at hu
    have hu_ge : (M : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1.le
    have hu_le : (u : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hu.2
    have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le hM_pos hu_ge
    have h_lo : X' ≤ X / (u : ℝ) :=
      div_le_div_of_nonneg_left hX_pos.le hu_pos hu_le
    have h_hi : X / (u : ℝ) ≤ 2 * X' := by
      calc X / (u : ℝ) ≤ X / (M : ℝ) := div_le_div_of_nonneg_left hX_pos.le hM_pos hu_ge
        _ = 2 * X' := by dsimp [X']; ring
    exact ⟨h_lo.trans hy.1, hy.2.trans (by linarith)⟩
  · have h_lt_case : ∀ {u₁ u₂ : ℕ},
        u₁ ∈ Finset.Ioc M (2 * M) → u₂ ∈ Finset.Ioc M (2 * M) → u₁ < u₂ →
        Disjoint
          (Set.Icc (X / (u₁ : ℝ)) (X / (u₁ : ℝ) + h_N))
          (Set.Icc (X / (u₂ : ℝ)) (X / (u₂ : ℝ) + h_N)) := by
      intro u₁ u₂ hu₁ hu₂ hlt
      rw [Finset.mem_Ioc] at hu₁ hu₂
      have hu₁_pos : (0 : ℝ) < (u₁ : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (Nat.zero_le M) hu₁.1
      have hu₂_pos : (0 : ℝ) < (u₂ : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (Nat.zero_le M) hu₂.1
      have hu₁_lt : (u₁ : ℝ) < 2 * (M : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hlt hu₂.2
      have hu₂_lt : (u₂ : ℝ) < Real.sqrt X := by
        have h2M : (u₂ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hu₂.2
        linarith
      have hprod_lt : (u₁ : ℝ) * (u₂ : ℝ) < 2 * (M : ℝ) * Real.sqrt X := by
        calc (u₁ : ℝ) * (u₂ : ℝ)
            < (2 * (M : ℝ)) * (u₂ : ℝ) := mul_lt_mul_of_pos_right hu₁_lt hu₂_pos
          _ < (2 * (M : ℝ)) * Real.sqrt X := mul_lt_mul_of_pos_left hu₂_lt (by positivity)
      have hh_lt_div : h_N < X / ((u₁ : ℝ) * (u₂ : ℝ)) := by
        have hh_eq : h_N = X / (2 * (M : ℝ) * Real.sqrt X) := by
          dsimp [h_N]
          have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_pos.le
          field_simp [hM_pos.ne', hsqrt_pos.ne']
          rw [hsq]
        rw [hh_eq]
        exact div_lt_div_of_pos_left hX_pos (mul_pos hu₁_pos hu₂_pos) hprod_lt
      have hdiff_ge : X / ((u₁ : ℝ) * (u₂ : ℝ)) ≤ X / (u₁ : ℝ) - X / (u₂ : ℝ) := by
        have hsub1 : (1 : ℝ) ≤ (u₂ : ℝ) - (u₁ : ℝ) := by
          have : u₁ + 1 ≤ u₂ := hlt
          have : (u₁ : ℝ) + 1 ≤ (u₂ : ℝ) := by exact_mod_cast this
          linarith
        have h_eq : X / (u₁ : ℝ) - X / (u₂ : ℝ) = X * ((u₂ : ℝ) - (u₁ : ℝ)) / ((u₁ : ℝ) * (u₂ : ℝ)) := by
          field_simp [hu₁_pos.ne', hu₂_pos.ne']
        rw [h_eq]
        refine div_le_div_of_nonneg_right ?_ (mul_pos hu₁_pos hu₂_pos).le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hsub1 hX_pos.le
      have h_sep : X / (u₂ : ℝ) + h_N < X / (u₁ : ℝ) := by linarith
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      linarith [hy₁.1, hy₂.2]
    intro u₁ hu₁ u₂ hu₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_lt_case hu₁ hu₂ hlt
    · exact (h_lt_case hu₂ hu₁ hgt).symm

/-- **T146.2 (RH Uniform `O(√X (log X)^{3/2})` Hybrid Dyadic Bilinear Second-Difference Bound)**:
Under `RiemannHypothesis`, there exists an absolute constant `C > 0` such that for all
`X ≥ 2 ^ 96` and all `1 ≤ M` with `2 * M + 1 ≤ √X / 2`, the normalized bilinear sum of
`symSecondDiffPsiOneErr · (1 / √X)` against `Λ(u)` over `u ∈ (M, 2 * M]` is bounded by
`C * √X * √((log X) ^ 3)`, uniformly in `M` with zero `X^{1/4 - α/2}` power loss. -/
theorem exists_hybrid_dyadic_bilinear_symSecondDiff_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ),
      (2 : ℝ) ^ (96 : ℕ) ≤ X → 1 ≤ M → 2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2 →
        |((2 * (M : ℝ)) / Real.sqrt X) ^ 2 *
          ∑ u ∈ Finset.Ioc M (2 * M),
            ArithmeticFunction.vonMangoldt u *
              (∫ y : ℝ in Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ))),
                symSecondDiffPsiOneErr y (1 / Real.sqrt X))| ≤
          C * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) := by
  obtain ⟨K, hK_pos, hL2⟩ := exists_sharp_symSecondDiff_L2_of_rh hRH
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
  have hsqrt_sq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_pos.le
  have hX_ge_two : (2 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set X' : ℝ := X / (2 * (M : ℝ))
  set h_N : ℝ := Real.sqrt X / (2 * (M : ℝ))
  set η : ℝ := 1 / Real.sqrt X
  have hh_pos : 0 < h_N := div_pos hsqrt_pos (by positivity)
  have hη_pos : 0 < η := div_pos one_pos hsqrt_pos
  have h2M_le_half_sqrt : 2 * (M : ℝ) ≤ Real.sqrt X / 2 := by linarith
  have hX'_ge_two_sqrt : 2 * Real.sqrt X ≤ X' := by
    have h1 : X' = X / (2 * (M : ℝ)) := rfl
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
  have h1_div_X'_le_η : 1 / X' ≤ η := by
    have h_eq : 1 / X' = 2 * (M : ℝ) / X := by
      dsimp [X']
      rw [one_div_div]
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
  have hL2_X' :
      (∫ y : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr y η) ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2 :=
    hL2 X' η hX'_lb h1_div_X'_le_η hη_le_half
  have hcont_g : ContinuousOn (fun y : ℝ ↦ symSecondDiffPsiOneErr y η) (Set.Icc X' (3 * X')) :=
    continuousOn_symSecondDiffPsiOneErr_Icc hX'_pos.le hη_pos.le
  have hg_int :
      MeasureTheory.IntegrableOn (fun y : ℝ ↦ symSecondDiffPsiOneErr y η) (Set.Icc X' (3 * X')) :=
    hcont_g.integrableOn_compact isCompact_Icc
  have hg2_int :
      MeasureTheory.IntegrableOn (fun y : ℝ ↦ (symSecondDiffPsiOneErr y η) ^ 2)
        (Set.Icc X' (3 * X')) :=
    (hcont_g.pow 2).integrableOn_compact isCompact_Icc
  obtain ⟨hI_sub, hI_disj⟩ := hybrid_dyadic_windows_pairwise_disjoint hX hM hM_hi
  let I : ℕ → Set ℝ := fun u ↦ Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + h_N)
  have hJ_sq_le :
      ∀ u ∈ Finset.Ioc M (2 * M),
        (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2 ≤
          h_N * ∫ y : ℝ in I u, (symSecondDiffPsiOneErr y η) ^ 2 := by
    intro u hu
    have hab : X / (u : ℝ) < X / (u : ℝ) + h_N := by linarith
    have hsub_u : I u ⊆ Set.Icc X' (3 * X') := hI_sub u hu
    have h_le := sq_setIntegral_le_mul_setIntegral_sq hab (hg_int.mono_set hsub_u)
      (hg2_int.mono_set hsub_u)
    simpa [I, add_sub_cancel_left] using h_le
  have hsum_J_sq :
      ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2 ≤
        h_N * (K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) := by
    have h1 :
        ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2 ≤
          ∑ u ∈ Finset.Ioc M (2 * M), h_N * ∫ y : ℝ in I u, (symSecondDiffPsiOneErr y η) ^ 2 :=
      Finset.sum_le_sum hJ_sq_le
    have h2 :
        ∑ u ∈ Finset.Ioc M (2 * M), h_N * ∫ y : ℝ in I u, (symSecondDiffPsiOneErr y η) ^ 2 =
          h_N * ∑ u ∈ Finset.Ioc M (2 * M), ∫ y : ℝ in I u, (symSecondDiffPsiOneErr y η) ^ 2 := by
      rw [← Finset.mul_sum]
    have h3 :
        ∑ u ∈ Finset.Ioc M (2 * M), ∫ y : ℝ in I u, (symSecondDiffPsiOneErr y η) ^ 2 =
          ∫ y : ℝ in ⋃ u ∈ Finset.Ioc M (2 * M), I u, (symSecondDiffPsiOneErr y η) ^ 2 := by
      symm
      exact MeasureTheory.integral_biUnion_finset (Finset.Ioc M (2 * M))
        (fun _ _ ↦ measurableSet_Icc) hI_disj (fun u hu ↦ hg2_int.mono_set (hI_sub u hu))
    have h4 :
        ∫ y : ℝ in ⋃ u ∈ Finset.Ioc M (2 * M), I u, (symSecondDiffPsiOneErr y η) ^ 2 ≤
          ∫ y : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr y η) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_set hg2_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall ?_)
      intro y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      rcases hy with ⟨u, hu, hyu⟩
      exact hI_sub u hu hyu
    calc ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2
        ≤ h_N * ∑ u ∈ Finset.Ioc M (2 * M), ∫ y : ℝ in I u, (symSecondDiffPsiOneErr y η) ^ 2 := by
          linarith
      _ = h_N * ∫ y : ℝ in ⋃ u ∈ Finset.Ioc M (2 * M), I u, (symSecondDiffPsiOneErr y η) ^ 2 := by
          rw [h3]
      _ ≤ h_N * ∫ y : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr y η) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 hh_pos.le
      _ ≤ h_N * (K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) :=
          mul_le_mul_of_nonneg_left hL2_X' hh_pos.le
  have hlogX'_le : (Real.log X') ^ 2 ≤ (Real.log X) ^ 2 := by
    have hX'_ge_one : 1 ≤ X' := le_trans (by norm_num) hX'_lb
    have h0 : 0 ≤ Real.log X' := Real.log_nonneg hX'_ge_one
    have h1 : Real.log X' ≤ Real.log X := Real.log_le_log hX'_pos hX'_le_X
    exact pow_le_pow_left₀ h0 h1 2
  have hJ_bound_clean :
      ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2 ≤
        K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2 := by
    have h_alg : h_N * X' ^ 4 * η ^ 3 = X ^ 3 / (32 * (M : ℝ) ^ 5) := by
      dsimp [h_N, X', η]
      field_simp [hM_pos.ne', hsqrt_pos.ne']
      rw [hsqrt_sq]
      ring
    calc ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2
        ≤ h_N * (K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) := hsum_J_sq
      _ = K * (h_N * X' ^ 4 * η ^ 3) * (Real.log X') ^ 2 := by ring
      _ = K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X') ^ 2 := by rw [h_alg]
      _ ≤ K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2 := by
          refine mul_le_mul_of_nonneg_left hlogX'_le ?_
          positivity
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
      have hu_ge_one : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
      have hu_le_X : (u : ℝ) ≤ X := by
        have hu_le_2M : (u : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hu.2
        have hsqrt_le_X : Real.sqrt X ≤ X := by
          have h1 : (1 : ℝ) ≤ Real.sqrt X := le_trans (by norm_num) hsqrt_lb
          calc Real.sqrt X = Real.sqrt X * 1 := (mul_one _).symm
            _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
            _ = X := Real.mul_self_sqrt hX_pos.le
        linarith
      have hlog_u : Real.log (u : ℝ) ≤ Real.log X :=
        Real.log_le_log (by positivity) hu_le_X
      have hΛ_le : ArithmeticFunction.vonMangoldt u ≤ Real.log X :=
        ArithmeticFunction.vonMangoldt_le_log.trans hlog_u
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt u :=
        ArithmeticFunction.vonMangoldt_nonneg
      calc (ArithmeticFunction.vonMangoldt u) ^ 2
          = ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt u := sq _
        _ ≤ ArithmeticFunction.vonMangoldt u * Real.log X :=
            mul_le_mul_of_nonneg_left hΛ_le hΛ_nn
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
    ∑ u ∈ Finset.Ioc M (2 * M),
      ArithmeticFunction.vonMangoldt u * ∫ y : ℝ in I u, symSecondDiffPsiOneErr y η
  have hCS :
      S ^ 2 ≤
        (∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2) *
          ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M (2 * M))
      (fun u ↦ ArithmeticFunction.vonMangoldt u)
      (fun u ↦ ∫ y : ℝ in I u, symSecondDiffPsiOneErr y η)
  have hS_sq :
      S ^ 2 ≤
        (2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X) *
          (K * (X ^ 3 / (32 * (M : ℝ) ^ 5)) * (Real.log X) ^ 2) := by
    calc S ^ 2
        ≤ (∑ u ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt u) ^ 2) *
            ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2 := hCS
      _ ≤ (2 * (Real.log 4 + 4) * (M : ℝ) * Real.log X) *
            ∑ u ∈ Finset.Ioc M (2 * M), (∫ y : ℝ in I u, symSecondDiffPsiOneErr y η) ^ 2 :=
          mul_le_mul_of_nonneg_right hΛ_sq_sum
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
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

/-- **T146.3 (`grh-lean` Interface Specialization of Hybrid Dyadic Bilinear Bound)**:
Direct specialization of `exists_hybrid_dyadic_bilinear_symSecondDiff_bound_of_rh` under
`[Fact DirichletLNonvanishingRightOfHalf]` via `Andrica.riemannHypothesis`. -/
theorem exists_hybrid_dyadic_bilinear_symSecondDiff_bound_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ),
      (2 : ℝ) ^ (96 : ℕ) ≤ X → 1 ≤ M → 2 * (M : ℝ) + 1 ≤ Real.sqrt X / 2 →
        |((2 * (M : ℝ)) / Real.sqrt X) ^ 2 *
          ∑ u ∈ Finset.Ioc M (2 * M),
            ArithmeticFunction.vonMangoldt u *
              (∫ y : ℝ in Set.Icc (X / (u : ℝ)) (X / (u : ℝ) + Real.sqrt X / (2 * (M : ℝ))),
                symSecondDiffPsiOneErr y (1 / Real.sqrt X))| ≤
          C * Real.sqrt X * Real.sqrt ((Real.log X) ^ 3) :=
  exists_hybrid_dyadic_bilinear_symSecondDiff_bound_of_rh riemannHypothesis

end Andrica
