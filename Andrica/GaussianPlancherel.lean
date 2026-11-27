import Andrica.LFunctionGrowth
import Andrica.JensenZeroDecomp
import Andrica.ShortIntervalKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Track F & Stage II — Sharp `(σ - 1/2)⁻¹` `logDeriv` Bound, Gaussian-Plancherel $L^2$ & Second-Difference Engine (`T39`)

Establishes the $L^2$ Fourier/Mellin moment engine powering zero-bridge polylogarithmic exception sparsity:
1. `norm_logDeriv_entireL_one_le_inv_sub_half_of_grh`: Pole-subtracted `T35B.2` vertical bound
   `‖logDeriv (entireL 1) (σ + t * I)‖ ≤ C * (σ - 1 / 2)⁻¹ * log (7 + |t|)` on `1 / 2 < σ ≤ 2`.
2. `integral_Icc_norm_sq_fourier_le_gaussian`: General Gaussian-windowed Plancherel $L^2$ inequality
   for `L¹(ℝ) ∩ L²(ℝ)` integrands via `_root_.fourierIntegral_gaussian` and `integral_gaussian`.
3. `norm_symSecondDiffKernel_le_min` & `exists_symSecondDiff_L2_bound_of_grh`: Constant-annihilating
   second-difference kernel bound and `O(X^4 * η^3 * (log X)^4)` $L^2$ moment under solved GRH.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Centered Cesàro Chebyshev function `ψ₁(y) - (y - 1)^2 / 2`. -/
noncomputable def psiOneCentered (y : ℝ) : ℝ :=
  psiOne y - (y - 1) ^ 2 / 2

/-- Constant-annihilating symmetric multiplicative second difference of `psiOneCentered`. -/
noncomputable def symSecondDiffPsiOneErr (u η : ℝ) : ℝ :=
  psiOneCentered (u * (1 + η) ^ 2) -
    (2 + η) * psiOneCentered (u * (1 + η)) +
    (1 + η) * psiOneCentered u

/-- Mellin multiplier for `symSecondDiffPsiOneErr`:
`((1 + η)^(2*(s+1)) - (2 + η)*(1 + η)^(s+1) + (1 + η)) / (s * (s + 1))`. -/
noncomputable def symSecondDiffKernel (η : ℝ) (s : ℂ) : ℂ :=
  (((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
      ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) +
      ((1 + η : ℝ) : ℂ)) /
    (s * (s + 1))

private lemma list_sum_map_norm_le_length (L : List ℂ) (C : ℝ) (hC : ∀ z ∈ L, ‖z‖ ≤ C) :
    (L.map norm).sum ≤ (L.length : ℝ) * C := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      have ha : ‖a‖ ≤ C := hC a (List.mem_cons_self ..)
      have hL : (L.map norm).sum ≤ (L.length : ℝ) * C :=
        ih fun z hz ↦ hC z (List.mem_cons_of_mem a hz)
      linarith

private lemma norm_list_sum_le (L : List ℂ) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le a L.sum).trans (add_le_add le_rfl ih)

private lemma list_filter_length_le_sum_finset {α ι : Type*} [DecidableEq ι]
    (L : List α) (B : Finset ι)
    (Q : α → Prop) [DecidablePred Q] (P : ι → α → Prop) [∀ k, DecidablePred (P k)]
    (hcover : ∀ a ∈ L, Q a → ∃ k ∈ B, P k a) :
    (L.filter Q).length ≤ ∑ k ∈ B, (L.filter (P k)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have hsub := ih (fun x hx hQ ↦ hcover x (List.mem_cons_of_mem a hx) hQ)
      have hgrow : ∀ k : ι, (L.filter (P k)).length ≤ ((a :: L).filter (P k)).length := by
        intro k
        by_cases hPk : P k a <;> simp [hPk]
      by_cases hQa : Q a
      · obtain ⟨k₀, hk₀, hPk₀⟩ := hcover a (List.mem_cons_self ..) hQa
        have hsum_split :
            ∑ k ∈ B, (L.filter (P k)).length =
              (L.filter (P k₀)).length + ∑ k ∈ B.erase k₀, (L.filter (P k)).length :=
          (Finset.add_sum_erase B (fun k ↦ (L.filter (P k)).length) hk₀).symm
        have hsum_split' :
            ∑ k ∈ B, ((a :: L).filter (P k)).length =
              ((a :: L).filter (P k₀)).length +
                ∑ k ∈ B.erase k₀, ((a :: L).filter (P k)).length :=
          (Finset.add_sum_erase B (fun k ↦ ((a :: L).filter (P k)).length) hk₀).symm
        have htail :
            ∑ k ∈ B.erase k₀, (L.filter (P k)).length ≤
              ∑ k ∈ B.erase k₀, ((a :: L).filter (P k)).length :=
          Finset.sum_le_sum fun k _ ↦ hgrow k
        have hhead : ((a :: L).filter (P k₀)).length = (L.filter (P k₀)).length + 1 := by
          simp [hPk₀]
        have hQhead : ((a :: L).filter Q).length = (L.filter Q).length + 1 := by
          simp [hQa]
        omega
      · have hQhead : ((a :: L).filter Q).length = (L.filter Q).length := by
          simp [hQa]
        calc ((a :: L).filter Q).length = (L.filter Q).length := hQhead
          _ ≤ ∑ k ∈ B, (L.filter (P k)).length := hsub
          _ ≤ ∑ k ∈ B, ((a :: L).filter (P k)).length :=
              Finset.sum_le_sum fun k _ ↦ hgrow k

/-- **T39a (Sharp `(σ - 1/2)⁻¹` Pole-Subtracted `logDeriv (entireL 1)` Bound Under Solved GRH)**:
Upgrades naive Borel–Carathéodory's `(σ - 1/2)⁻²` blowup to sharp first-order `(σ - 1/2)⁻¹` using
`exists_criticalLine_zero_decomp_of_solvedGRH` (`T35B.2`) at `T = max 2 |t|`. -/
theorem norm_logDeriv_entireL_one_le_inv_sub_half_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (σ - 1 / 2)⁻¹ * Real.log (7 + |t|) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hdecomp⟩ := exists_criticalLine_zero_decomp_of_solvedGRH
  refine ⟨(3 / 2) * C₁ + 10 * C₀, by positivity, fun σ t hσ1 hσ2 ↦ ?_⟩
  let T : ℝ := max 2 |t|
  have hT2 : 2 ≤ T := le_max_left 2 |t|
  have ht_le_T : t ≤ T := (le_abs_self t).trans (le_max_right 2 |t|)
  have hnegT_le_t : -T ≤ t := by
    have : |t| ≤ T := le_max_right 2 |t|
    linarith [neg_abs_le t]
  obtain ⟨L, hL_re, hL_count, hL_sum⟩ := hdecomp T hT2
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let L_near : List ℂ := L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
  let S : ℂ := (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum
  have hS_tri := hL_sum σ t hσ1 hσ2 hnegT_le_t ht_le_T
  change ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s + S‖ ≤ C₁ * Real.log (5 + |t|) at hS_tri
  have hlog_tri : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ ≤
      C₁ * Real.log (5 + |t|) + ‖S‖ := by
    have heq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s =
        -((-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s + S) - S) := by ring
    rw [heq, norm_neg]
    exact (norm_sub_le _ _).trans (add_le_add hS_tri le_rfl)
  have hσ_pos : 0 < σ - 1 / 2 := by linarith
  have hterm_le : ∀ ρ ∈ L_near, ‖(s - ρ)⁻¹‖ ≤ (σ - 1 / 2)⁻¹ := by
    intro ρ hρ
    have hρL : ρ ∈ L := (List.mem_filter.mp hρ).1
    have hρ_re : ρ.re = 1 / 2 := (hL_re ρ hρL).1
    have hre : (s - ρ).re = σ - 1 / 2 := by
      simp [s, hρ_re]
    have hnorm : σ - 1 / 2 ≤ ‖s - ρ‖ := by
      calc σ - 1 / 2 ≤ |σ - 1 / 2| := le_abs_self _
        _ = |(s - ρ).re| := by rw [hre]
        _ ≤ ‖s - ρ‖ := Complex.abs_re_le_norm (s - ρ)
    rw [norm_inv]
    exact inv_anti₀ hσ_pos hnorm
  have hS_le : ‖S‖ ≤ (L_near.length : ℝ) * (σ - 1 / 2)⁻¹ := by
    have h1 : ‖S‖ ≤ ((L_near.map (fun ρ ↦ (s - ρ)⁻¹)).map norm).sum := norm_list_sum_le _
    have h2 : ((L_near.map (fun ρ ↦ (s - ρ)⁻¹)).map norm).sum ≤
        (L_near.length : ℝ) * (σ - 1 / 2)⁻¹ := by
      have h3 := list_sum_map_norm_le_length (L_near.map (fun ρ ↦ (s - ρ)⁻¹)) (σ - 1 / 2)⁻¹
        fun z hz ↦ by
          rw [List.mem_map] at hz
          obtain ⟨ρ, hρ, rfl⟩ := hz
          exact hterm_le ρ hρ
      simpa [List.length_map] using h3
    exact h1.trans h2
  let B : Finset ℤ := Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 2)
  have hcover : ∀ ρ ∈ L, |ρ.im - t| ≤ 9 / 8 →
      ∃ k ∈ B, (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 := by
    intro ρ _ hρ
    refine ⟨⌊ρ.im⌋, ?_, Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
    rw [Finset.mem_Icc]
    have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have habs : t - 9 / 8 ≤ ρ.im ∧ ρ.im ≤ t + 9 / 8 := by
      have h' := abs_sub_le_iff.mp hρ
      constructor <;> linarith
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · have h2 : ρ.im < ((⌊t⌋ + 3 : ℤ) : ℝ) := by
        push_cast
        linarith
      have hlt : ⌊ρ.im⌋ < ⌊t⌋ + 3 := Int.floor_lt.mpr h2
      omega
  have hlen_nat : L_near.length ≤
      ∑ k ∈ B, (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length :=
    list_filter_length_le_sum_finset L B _ _ hcover
  have h7t_pos : 0 < 7 + |t| := by positivity
  have hlen_real : (L_near.length : ℝ) ≤ 10 * C₀ * Real.log (7 + |t|) := by
    have hcast : (L_near.length : ℝ) ≤
        ∑ k ∈ B, ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) := by
      exact_mod_cast hlen_nat
    have hsum_le :
        ∑ k ∈ B, ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
          ∑ _k ∈ B, 2 * C₀ * Real.log (7 + |t|) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
      have hk_lo : t - 3 ≤ (k : ℝ) := by
        have : (⌊t⌋ - 2 : ℝ) ≤ k := by exact_mod_cast hk.1
        linarith
      have hk_hi : (k : ℝ) ≤ t + 2 := by
        have : (k : ℝ) ≤ ⌊t⌋ + 2 := by exact_mod_cast hk.2
        linarith
      have hk_abs : |(k : ℝ)| ≤ |t| + 3 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le t, le_abs_self t]
      have hlog_k : Real.log (5 + |(k : ℝ)|) ≤ 2 * Real.log (7 + |t|) := by
        have hle_sq : 5 + |(k : ℝ)| ≤ (7 + |t|) ^ 2 := by
          nlinarith [abs_nonneg t]
        have h5k_pos : 0 < 5 + |(k : ℝ)| := by positivity
        calc Real.log (5 + |(k : ℝ)|) ≤ Real.log ((7 + |t|) ^ 2) := Real.log_le_log h5k_pos hle_sq
          _ = 2 * Real.log (7 + |t|) := by rw [Real.log_pow]; ring
      calc ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ)
          ≤ C₀ * Real.log (5 + |(k : ℝ)|) := hL_count k
        _ ≤ C₀ * (2 * Real.log (7 + |t|)) := mul_le_mul_of_nonneg_left hlog_k hC₀.le
        _ = 2 * C₀ * Real.log (7 + |t|) := by ring
    have hB_card : B.card = 5 := by
      dsimp [B]
      rw [Int.card_Icc]
      omega
    calc (L_near.length : ℝ)
        ≤ ∑ _k ∈ B, 2 * C₀ * Real.log (7 + |t|) := hcast.trans hsum_le
      _ = (B.card : ℝ) * (2 * C₀ * Real.log (7 + |t|)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 10 * C₀ * Real.log (7 + |t|) := by rw [hB_card]; norm_num; ring
  have h1_le_inv : 1 ≤ (3 / 2 : ℝ) * (σ - 1 / 2)⁻¹ := by
    have : σ - 1 / 2 ≤ 3 / 2 := by linarith
    calc (1 : ℝ) = (σ - 1 / 2) * (σ - 1 / 2)⁻¹ := (mul_inv_cancel₀ hσ_pos.ne').symm
      _ ≤ (3 / 2 : ℝ) * (σ - 1 / 2)⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
  have hlog57 : Real.log (5 + |t|) ≤ Real.log (7 + |t|) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog7_nn : 0 ≤ Real.log (7 + |t|) :=
    Real.log_nonneg (by linarith [abs_nonneg t])
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖
      ≤ C₁ * Real.log (5 + |t|) + ‖S‖ := hlog_tri
    _ ≤ C₁ * Real.log (7 + |t|) + (L_near.length : ℝ) * (σ - 1 / 2)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left hlog57 hC₁.le) hS_le
    _ ≤ C₁ * ((3 / 2 : ℝ) * (σ - 1 / 2)⁻¹) * Real.log (7 + |t|) +
          (10 * C₀ * Real.log (7 + |t|)) * (σ - 1 / 2)⁻¹ := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hlen_real (by positivity))
        calc C₁ * Real.log (7 + |t|)
            = C₁ * 1 * Real.log (7 + |t|) := by ring
          _ ≤ C₁ * ((3 / 2 : ℝ) * (σ - 1 / 2)⁻¹) * Real.log (7 + |t|) := by
              gcongr
    _ = ((3 / 2) * C₁ + 10 * C₀) * (σ - 1 / 2)⁻¹ * Real.log (7 + |t|) := by ring

private lemma integrable_norm_sq_mul_exp_sub {g : ℝ → ℂ}
    (hg2 : MeasureTheory.Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2)) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ ‖g p.1‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hexp_gauss : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hexp_val : (∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2)) = 2 * Real.sqrt Real.pi := by
    have h : (∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2)) = Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by
      simpa [neg_mul] using integral_gaussian (1 / 4 : ℝ)
    rw [h, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [MeasureTheory.integrable_prod_iff]
  · constructor
    · refine Filter.Eventually.of_forall fun t₁ ↦ ?_
      exact (hexp_gauss.comp_sub_left t₁).const_mul (‖g t₁‖ ^ 2)
    · have heq : (fun t₁ : ℝ ↦ ∫ t₂ : ℝ, ‖‖g t₁‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (t₁ - t₂) ^ 2)‖) =
          fun t₁ : ℝ ↦ (2 * Real.sqrt Real.pi) * ‖g t₁‖ ^ 2 := by
        ext t₁
        have hnn : ∀ t₂ : ℝ, 0 ≤ ‖g t₁‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (t₁ - t₂) ^ 2) :=
          fun t₂ ↦ by positivity
        simp only [Real.norm_of_nonneg (hnn _)]
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self
            (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) MeasureTheory.volume t₁,
          hexp_val, mul_comm]
      rw [heq]
      exact hg2.const_mul (2 * Real.sqrt Real.pi)
  · exact (hg2.aestronglyMeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
      ((Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.sub continuous_snd).pow 2))).aestronglyMeasurable)

/-- **T39b (Gaussian-Windowed Plancherel $L^2$ Inequality)**:
For any `g : ℝ → ℂ` in `L¹(ℝ) ∩ L²(ℝ)` and any window start `v₀ : ℝ`, the `L²` norm of its inverse
Fourier transform over `[v₀, v₀ + 2]` is bounded by `(exp 4 / (2 * π)) * ∫ t, ‖g t‖ ^ 2`. -/
theorem integral_Icc_norm_sq_fourier_le_gaussian {g : ℝ → ℂ}
    (hg1 : MeasureTheory.Integrable g)
    (hg2 : MeasureTheory.Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2)) (v₀ : ℝ) :
    (∫ v : ℝ in Set.Icc v₀ (v₀ + 2),
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ≤
      (Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
  let F : ℝ → ℂ := fun v ↦ ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  let Φ : ℝ → ℂ := fun v ↦ (1 / (2 * Real.pi) : ℂ) * F v
  have hexp_norm : ∀ t v : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
    intro t v
    have hre : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre]
    exact Complex.norm_exp_ofReal_mul_I (t * v)
  have hF_cont : Continuous F := by
    refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖g t‖) ?_ ?_ hg1.norm ?_
    · intro v
      refine hg1.aestronglyMeasurable.mul ?_
      exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    · intro v
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, hexp_norm t v, mul_one]
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
  have hΦ_cont : Continuous Φ := continuous_const.mul hF_cont
  have hF_bound : ∀ v : ℝ, ‖F v‖ ≤ ∫ t : ℝ, ‖g t‖ := by
    intro v
    calc ‖F v‖ ≤ ∫ t : ℝ, ‖g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖g t‖ := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, hexp_norm t v, mul_one]
  let C_Φ : ℝ := (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖
  have hΦ_bound : ∀ v : ℝ, ‖Φ v‖ ≤ C_Φ := by
    intro v
    dsimp [Φ, C_Φ]
    rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left (hF_bound v) (by positivity)
  have hG_int : MeasureTheory.Integrable (fun v : ℝ ↦ Real.exp (-(v - v₀) ^ 2) * ‖Φ v‖ ^ 2) := by
    have hexp_shift : MeasureTheory.Integrable (fun v : ℝ ↦ Real.exp (-(v - v₀) ^ 2)) := by
      have h1 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      have h2 := h1.comp_sub_right v₀
      simpa using h2
    refine (hexp_shift.mul_const (C_Φ ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
    · exact ((Real.continuous_exp.comp ((continuous_id.sub continuous_const).pow 2 |>.neg)).mul
        (hΦ_cont.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖Φ v‖ ^ 2 ≤ C_Φ ^ 2 := by
        nlinarith [norm_nonneg (Φ v), hΦ_bound v]
      exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
  have h_dom_Icc :
      Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖Φ v‖ ^ 2) ≤
        ∫ u : ℝ, Real.exp (-u ^ 2) * ‖Φ (v₀ + u)‖ ^ 2 := by
    have hIcc_int : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖Φ v‖ ^ 2) (Set.Icc v₀ (v₀ + 2)) :=
      (hΦ_cont.norm.pow 2).integrableOn_Icc
    have h1 : Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖Φ v‖ ^ 2) =
        ∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-4) * ‖Φ v‖ ^ 2 :=
      (MeasureTheory.integral_const_mul _ _).symm
    have h2 : (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-4) * ‖Φ v‖ ^ 2) ≤
        ∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-(v - v₀) ^ 2) * ‖Φ v‖ ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on (hIcc_int.const_mul _) (hG_int.integrableOn)
        measurableSet_Icc fun v hv ↦ ?_
      have hv_sq : (v - v₀) ^ 2 ≤ 4 := by
        have h0 : 0 ≤ v - v₀ := by linarith [hv.1]
        have h2' : v - v₀ ≤ 2 := by linarith [hv.2]
        nlinarith
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    have h3 : (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-(v - v₀) ^ 2) * ‖Φ v‖ ^ 2) ≤
        ∫ v : ℝ, Real.exp (-(v - v₀) ^ 2) * ‖Φ v‖ ^ 2 :=
      MeasureTheory.setIntegral_le_integral hG_int (Filter.Eventually.of_forall fun v ↦ by positivity)
    have h4 : (∫ v : ℝ, Real.exp (-(v - v₀) ^ 2) * ‖Φ v‖ ^ 2) =
        ∫ u : ℝ, Real.exp (-u ^ 2) * ‖Φ (v₀ + u)‖ ^ 2 := by
      rw [← MeasureTheory.integral_add_left_eq_self
        (fun v : ℝ ↦ Real.exp (-(v - v₀) ^ 2) * ‖Φ v‖ ^ 2) v₀]
      simp [add_sub_cancel_left]
    exact h1.trans_le (h2.trans (h3.trans_eq h4))
  -- Now evaluate ∫ u, Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2
  have hF_sq_int :
      MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2) := by
    have hG_shift := hG_int.comp_add_left v₀
    have h_eq : (fun u : ℝ ↦ Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2) =
        fun u : ℝ ↦ (2 * Real.pi) ^ 2 * (Real.exp (-(v₀ + u - v₀) ^ 2) * ‖Φ (v₀ + u)‖ ^ 2) := by
      ext u
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      dsimp [Φ]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_div, norm_one,
        Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      field_simp [hpi]
    rw [h_eq]
    exact hG_shift.const_mul _
  let H : ℝ → ℝ × ℝ → ℂ := fun u p ↦
    ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
      (g p.1 * starRingEnd ℂ (g p.2) *
        Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * ((v₀ + u : ℝ) : ℂ)))
  have hH_int_prod : MeasureTheory.Integrable (Function.uncurry H)
      (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
    have hdom : MeasureTheory.Integrable
        (fun z : ℝ × (ℝ × ℝ) ↦ Real.exp (-z.1 ^ 2) * (‖g z.2.1‖ * ‖g z.2.2‖))
        (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
      have hexp1 : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by
        simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      exact hexp1.mul_prod (hg1.norm.mul_prod hg1.norm)
    have hmeas_g : MeasureTheory.AEStronglyMeasurable
        (fun z : ℝ × (ℝ × ℝ) ↦ g z.2.1 * starRingEnd ℂ (g z.2.2))
        (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
      have hg_conj : MeasureTheory.Integrable (fun t : ℝ ↦ starRingEnd ℂ (g t)) :=
        hg1.norm.mono' (continuous_star.comp_aestronglyMeasurable hg1.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun t ↦ by simp)
      exact (hg1.mul_prod hg_conj).aestronglyMeasurable.comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd
    have hmeas_exp : Continuous (fun z : ℝ × (ℝ × ℝ) ↦
        ((Real.exp (-z.1 ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * ((v₀ + z.1 : ℝ) : ℂ))) := by
      refine (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_fst.pow 2 |>.neg))).mul ?_
      refine Complex.continuous_exp.comp ?_
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_snd |>.sub (continuous_snd.comp continuous_snd)))).mul
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst))
    have hmeas : MeasureTheory.AEStronglyMeasurable (Function.uncurry H)
        (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
      have h_eq : Function.uncurry H = fun z : ℝ × (ℝ × ℝ) ↦
          (g z.2.1 * starRingEnd ℂ (g z.2.2)) *
            (((Real.exp (-z.1 ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * ((v₀ + z.1 : ℝ) : ℂ))) := by
        ext z
        simp only [Function.uncurry, H]
        ring
      rw [h_eq]
      exact hmeas_g.mul hmeas_exp.aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Function.uncurry, H, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      RCLike.norm_conj]
    have hexp_z : ‖Complex.exp (Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * ((v₀ + z.1 : ℝ) : ℂ))‖ = 1 := by
      have : Complex.I * ((z.2.1 - z.2.2 : ℝ) : ℂ) * ((v₀ + z.1 : ℝ) : ℂ) =
          (((z.2.1 - z.2.2) * (v₀ + z.1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp_z, mul_one]
  have hF_sq_eq : ∀ u : ℝ,
      (((Real.exp (-u ^ 2) : ℝ) : ℂ) * (F (v₀ + u) * starRingEnd ℂ (F (v₀ + u)))) =
        ∫ p : ℝ × ℝ, H u p := by
    intro u
    have hconj : starRingEnd ℂ (F (v₀ + u)) =
        ∫ t₂ : ℝ, starRingEnd ℂ (g t₂) *
          Complex.exp (-Complex.I * (t₂ : ℂ) * ((v₀ + u : ℝ) : ℂ)) := by
      dsimp [F]
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]
    rw [hconj]
    dsimp [F]
    rw [← MeasureTheory.integral_prod_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [H]
    have hexp_add :
        Complex.exp (Complex.I * (p.1 : ℂ) * ((v₀ + u : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (p.2 : ℂ) * ((v₀ + u : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * ((v₀ + u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
          ((g p.1 * Complex.exp (Complex.I * (p.1 : ℂ) * ((v₀ + u : ℝ) : ℂ))) *
            (starRingEnd ℂ (g p.2) * Complex.exp (-Complex.I * (p.2 : ℂ) * ((v₀ + u : ℝ) : ℂ))))
        = ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
            (g p.1 * starRingEnd ℂ (g p.2) *
              (Complex.exp (Complex.I * (p.1 : ℂ) * ((v₀ + u : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (p.2 : ℂ) * ((v₀ + u : ℝ) : ℂ)))) := by ring
      _ = ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
            (g p.1 * starRingEnd ℂ (g p.2) *
              Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * ((v₀ + u : ℝ) : ℂ))) := by
          rw [hexp_add]
  have h_complex_int : MeasureTheory.Integrable
      (fun u : ℝ ↦ ((Real.exp (-u ^ 2) : ℝ) : ℂ) * (F (v₀ + u) * starRingEnd ℂ (F (v₀ + u)))) := by
    refine hF_sq_int.mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_id.pow 2 |>.neg))).mul
        ((hF_cont.comp (continuous_const.add continuous_id)).mul
          (continuous_star.comp (hF_cont.comp (continuous_const.add continuous_id))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_mul, RCLike.norm_conj, ← sq]
  have h_re_eq : (∫ u : ℝ, Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2) =
      (∫ p : ℝ × ℝ, ∫ u : ℝ, H u p).re := by
    have h1 : (fun u : ℝ ↦ Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2) =
        fun u : ℝ ↦ Complex.reCLM
          (((Real.exp (-u ^ 2) : ℝ) : ℂ) * (F (v₀ + u) * starRingEnd ℂ (F (v₀ + u)))) := by
      ext u
      rw [Complex.reCLM_apply, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [h1, Complex.reCLM.integral_comp_comm h_complex_int, ← Complex.reCLM_apply]
    congr 1
    calc (∫ u : ℝ, ((Real.exp (-u ^ 2) : ℝ) : ℂ) * (F (v₀ + u) * starRingEnd ℂ (F (v₀ + u))))
        = ∫ u : ℝ, ∫ p : ℝ × ℝ, H u p := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hF_sq_eq)
      _ = ∫ p : ℝ × ℝ, ∫ u : ℝ, H u p :=
          MeasureTheory.integral_integral_swap hH_int_prod
  have h_inner_u : ∀ p : ℝ × ℝ,
      ∫ u : ℝ, H u p =
        (g p.1 * starRingEnd ℂ (g p.2) *
          Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v₀ : ℂ))) *
          ((Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-((p.1 - p.2 : ℝ) : ℂ) ^ 2 / (4 * (1 : ℂ)))) := by
    intro p
    have h_eq : (fun u : ℝ ↦ H u p) = fun u : ℝ ↦
        (g p.1 * starRingEnd ℂ (g p.2) *
          Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v₀ : ℂ))) *
          (Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (u : ℂ)) *
            Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)) := by
      ext u
      dsimp [H]
      have hexp_split :
          Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * ((v₀ + u : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v₀ : ℂ)) *
              Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp_gauss : ((Real.exp (-u ^ 2) : ℝ) : ℂ) = Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hexp_split, hexp_gauss]
      ring
    rw [h_eq, MeasureTheory.integral_const_mul,
      _root_.fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) ((p.1 - p.2 : ℝ) : ℂ)]
  have h_norm_inner : ∀ p : ℝ × ℝ,
      ‖∫ u : ℝ, H u p‖ =
        Real.sqrt Real.pi * (‖g p.1‖ * ‖g p.2‖ * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2)) := by
    intro p
    rw [h_inner_u p, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    have hexp_v0 : ‖Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v₀ : ℂ))‖ = 1 := by
      have : Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (v₀ : ℂ) =
          (((p.1 - p.2) * v₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    have hpi_sqrt : ‖((Real.pi : ℂ) / (1 : ℂ)) ^ (1 / 2 : ℂ)‖ = Real.sqrt Real.pi := by
      rw [div_one, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      simp [Real.sqrt_eq_rpow]
    have hexp_q : ‖Complex.exp (-((p.1 - p.2 : ℝ) : ℂ) ^ 2 / (4 * (1 : ℂ)))‖ =
        Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2) := by
      have : -((p.1 - p.2 : ℝ) : ℂ) ^ 2 / (4 * (1 : ℂ)) =
          (((-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hexp_v0, mul_one, norm_mul, hpi_sqrt, hexp_q]
    ring
  have h_int_left : MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ ‖g p.1‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    integrable_norm_sq_mul_exp_sub hg2
  have h_int_right : MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ ‖g p.2‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hswap := h_int_left.swap
    refine hswap.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub p.1 p.2, neg_sq]
  have h_dom_prod : MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦
        (Real.sqrt Real.pi / 2) *
          (‖g p.1‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2) +
            ‖g p.2‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2)))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (h_int_left.add h_int_right).const_mul _
  have h_int_left_val :
      (∫ p : ℝ × ℝ, ‖g p.1‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2)) =
        (2 * Real.sqrt Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
    rw [show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
        MeasureTheory.volume.prod MeasureTheory.volume from rfl,
      MeasureTheory.integral_prod _ h_int_left]
    have hinner : (fun t₁ : ℝ ↦ ∫ t₂ : ℝ, ‖g t₁‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (t₁ - t₂) ^ 2)) =
        fun t₁ : ℝ ↦ ‖g t₁‖ ^ 2 * (2 * Real.sqrt Real.pi) := by
      ext t₁
      have hexp_val : (∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2)) = 2 * Real.sqrt Real.pi := by
        have h : (∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2)) = Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by
          simpa [neg_mul] using integral_gaussian (1 / 4 : ℝ)
        rw [h, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) MeasureTheory.volume t₁, hexp_val]
    rw [hinner, MeasureTheory.integral_mul_const, mul_comm]
  have h_int_right_val :
      (∫ p : ℝ × ℝ, ‖g p.2‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2)) =
        (2 * Real.sqrt Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
    rw [show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
        MeasureTheory.volume.prod MeasureTheory.volume from rfl,
      MeasureTheory.integral_prod_symm _ h_int_right]
    have hinner : (fun t₂ : ℝ ↦ ∫ t₁ : ℝ, ‖g t₂‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (t₁ - t₂) ^ 2)) =
        fun t₂ : ℝ ↦ ‖g t₂‖ ^ 2 * (2 * Real.sqrt Real.pi) := by
      ext t₂
      have hexp_val : (∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2)) = 2 * Real.sqrt Real.pi := by
        have h : (∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2)) = Real.sqrt (Real.pi / (1 / 4 : ℝ)) := by
          simpa [neg_mul] using integral_gaussian (1 / 4 : ℝ)
        rw [h, show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self
        (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) t₂, hexp_val]
    rw [hinner, MeasureTheory.integral_mul_const, mul_comm]
  have hF_sq_bound :
      (∫ u : ℝ, Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2) ≤
        (2 * Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
    have h_int_norm_H : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ ‖∫ u : ℝ, H u p‖)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hH_int_prod.integral_prod_right.norm
    have h_mono :
        (∫ p : ℝ × ℝ, ‖∫ u : ℝ, H u p‖) ≤
          ∫ p : ℝ × ℝ,
            (Real.sqrt Real.pi / 2) *
              (‖g p.1‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2) +
                ‖g p.2‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2)) := by
      refine MeasureTheory.integral_mono h_int_norm_H h_dom_prod fun p ↦ ?_
      rw [h_norm_inner p]
      have h2mul : ‖g p.1‖ * ‖g p.2‖ ≤ (‖g p.1‖ ^ 2 + ‖g p.2‖ ^ 2) / 2 := by
        linarith [two_mul_le_add_sq ‖g p.1‖ ‖g p.2‖]
      have hexp_nn : 0 ≤ Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2) := (Real.exp_pos _).le
      have hsq_nn : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
      calc Real.sqrt Real.pi * (‖g p.1‖ * ‖g p.2‖ * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2))
          ≤ Real.sqrt Real.pi * (((‖g p.1‖ ^ 2 + ‖g p.2‖ ^ 2) / 2) *
              Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2)) := by
            gcongr
        _ = (Real.sqrt Real.pi / 2) *
              (‖g p.1‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2) +
                ‖g p.2‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2)) := by
            ring
    have h_eval :
        (∫ p : ℝ × ℝ,
            (Real.sqrt Real.pi / 2) *
              (‖g p.1‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2) +
                ‖g p.2‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * (p.1 - p.2) ^ 2))) =
          (2 * Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
      rw [MeasureTheory.integral_const_mul,
        show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
          MeasureTheory.volume.prod MeasureTheory.volume from rfl,
        MeasureTheory.integral_add h_int_left h_int_right,
        ← show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
          MeasureTheory.volume.prod MeasureTheory.volume from rfl,
        h_int_left_val, h_int_right_val]
      have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      have hring :
          (Real.sqrt Real.pi / 2) *
              ((2 * Real.sqrt Real.pi * ∫ t : ℝ, ‖g t‖ ^ 2) +
                2 * Real.sqrt Real.pi * ∫ t : ℝ, ‖g t‖ ^ 2) =
            2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
        ring
      rw [hring, hsqpi]
    calc (∫ u : ℝ, Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2)
        = (∫ p : ℝ × ℝ, ∫ u : ℝ, H u p).re := h_re_eq
      _ ≤ ‖∫ p : ℝ × ℝ, ∫ u : ℝ, H u p‖ := Complex.re_le_norm _
      _ ≤ ∫ p : ℝ × ℝ, ‖∫ u : ℝ, H u p‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ _ := h_mono
      _ = (2 * Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2 := h_eval
  have hΦ_eq_F :
      (∫ u : ℝ, Real.exp (-u ^ 2) * ‖Φ (v₀ + u)‖ ^ 2) =
        (1 / (2 * Real.pi)) ^ 2 * (∫ u : ℝ, Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [Φ]
    rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hexp4 : Real.exp 4 * Real.exp (-4) = 1 := by
    rw [← Real.exp_add]
    simp
  have hfinal : Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖Φ v‖ ^ 2) ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
    calc Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖Φ v‖ ^ 2)
        ≤ ∫ u : ℝ, Real.exp (-u ^ 2) * ‖Φ (v₀ + u)‖ ^ 2 := h_dom_Icc
      _ = (1 / (2 * Real.pi)) ^ 2 * (∫ u : ℝ, Real.exp (-u ^ 2) * ‖F (v₀ + u)‖ ^ 2) := hΦ_eq_F
      _ ≤ (1 / (2 * Real.pi)) ^ 2 * ((2 * Real.pi) * ∫ t : ℝ, ‖g t‖ ^ 2) := by gcongr
      _ = (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
          have hpi : (2 * Real.pi) ≠ 0 := by positivity
          field_simp [hpi]
  calc (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖Φ v‖ ^ 2)
      = Real.exp 4 * (Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖Φ v‖ ^ 2)) := by
        rw [← mul_assoc, hexp4, one_mul]
    _ ≤ Real.exp 4 * ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2) := by gcongr
    _ = (Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 := by ring

/-- **T39c (Two-Regime Norm Bound on `symSecondDiffKernel`)**:
Factors the numerator as `((1 + η)^(s+1) - 1) * (1 + η) * ((1 + η)^s - 1)` to cancel `s * (s + 1)`
at low frequencies (`≤ 16 * η^2`) while retaining `O(‖s‖⁻²)` decay at high frequencies. -/
theorem norm_symSecondDiffKernel_le_min {η : ℝ} {s : ℂ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 1) :
    ‖symSecondDiffKernel η s‖ ≤ min (16 * η ^ 2) (20 / ‖s‖ ^ 2) := by
  have ha_pos : 0 < 1 + η := by linarith
  have ha_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs1; linarith
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at this
    linarith
  have hfactor :
      ((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
          ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) +
          ((1 + η : ℝ) : ℂ) =
        (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) * ((1 + η : ℝ) : ℂ) *
          (((1 + η : ℝ) : ℂ) ^ s - 1) := by
    have h2 : ((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) =
        ((1 + η : ℝ) : ℂ) ^ (s + 1) * ((1 + η : ℝ) : ℂ) ^ (s + 1) := by
      rw [two_mul, Complex.cpow_add _ _ ha_ne]
    have h1 : ((1 + η : ℝ) : ℂ) ^ (s + 1) =
        ((1 + η : ℝ) : ℂ) ^ s * ((1 + η : ℝ) : ℂ) := by
      rw [Complex.cpow_add _ _ ha_ne, Complex.cpow_one]
    have h2eta : ((2 + η : ℝ) : ℂ) = 1 + ((1 + η : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, h2eta]
    calc ((1 + η : ℝ) : ℂ) ^ (s + 1) * ((1 + η : ℝ) : ℂ) ^ (s + 1) -
          (1 + ((1 + η : ℝ) : ℂ)) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)
        = (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) *
            (((1 + η : ℝ) : ℂ) ^ (s + 1) - ((1 + η : ℝ) : ℂ)) := by ring
      _ = (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) *
            (((1 + η : ℝ) : ℂ) ^ s * ((1 + η : ℝ) : ℂ) - ((1 + η : ℝ) : ℂ)) := by rw [← h1]
      _ = (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) * ((1 + η : ℝ) : ℂ) *
            (((1 + η : ℝ) : ℂ) ^ s - 1) := by ring
  refine le_min ?_ ?_
  · have hker_eq : symSecondDiffKernel η s =
        ((((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) / (s + 1)) * ((1 + η : ℝ) : ℂ) *
          ((((1 + η : ℝ) : ℂ) ^ s - 1) / s) := by
      dsimp [symSecondDiffKernel]
      rw [hfactor]
      field_simp [hs_ne, hs1_ne]
    have hsub1 : ∀ z : ℂ, z ≠ 0 →
        (((1 + η : ℝ) : ℂ) ^ z - 1) / z =
          ∫ u : ℝ in (1 : ℝ)..(1 + η), (u : ℂ) ^ (z - 1) := by
      intro z hz
      have := div_cpow_add_sub_cpow_eq_integral (x := 1) (h := η) zero_lt_one hη0.le hz
      simpa using this
    have hbound1 : ‖(((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) / (s + 1)‖ ≤ η * (1 + η) := by
      rw [hsub1 (s + 1) hs1_ne]
      have hle : ∀ u ∈ Set.uIoc (1 : ℝ) (1 + η), ‖(u : ℂ) ^ ((s + 1) - 1)‖ ≤ 1 + η := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [add_sub_cancel_right, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        calc u ^ s.re ≤ (1 + η) ^ s.re := Real.rpow_le_rpow hu_pos.le hu.2 (by linarith)
          _ ≤ (1 + η) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs2
          _ = 1 + η := Real.rpow_one _
      calc ‖∫ u : ℝ in (1 : ℝ)..(1 + η), (u : ℂ) ^ ((s + 1) - 1)‖
          ≤ (1 + η) * |(1 + η) - 1| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = η * (1 + η) := by
            rw [show (1 + η) - 1 = η by ring, abs_of_pos hη0]
            ring
    have hbound2 : ‖(((1 + η : ℝ) : ℂ) ^ s - 1) / s‖ ≤ η := by
      rw [hsub1 s hs_ne]
      have hle : ∀ u ∈ Set.uIoc (1 : ℝ) (1 + η), ‖(u : ℂ) ^ (s - 1)‖ ≤ 1 := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.sub_re, Complex.one_re]
        calc u ^ (s.re - 1) ≤ (1 : ℝ) ^ (s.re - 1) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one hu.1.le (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖∫ u : ℝ in (1 : ℝ)..(1 + η), (u : ℂ) ^ (s - 1)‖
          ≤ 1 * |(1 + η) - 1| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = η := by
            rw [show (1 + η) - 1 = η by ring, abs_of_pos hη0, one_mul]
    have ha_norm : ‖((1 + η : ℝ) : ℂ)‖ = 1 + η := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    rw [hker_eq, norm_mul, norm_mul, ha_norm]
    calc ‖(((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) / (s + 1)‖ * (1 + η) *
          ‖(((1 + η : ℝ) : ℂ) ^ s - 1) / s‖
        ≤ (η * (1 + η)) * (1 + η) * η := by gcongr
      _ = η ^ 2 * (1 + η) ^ 2 := by ring
      _ ≤ η ^ 2 * (3 / 2 : ℝ) ^ 2 := by gcongr; linarith
      _ ≤ 16 * η ^ 2 := by nlinarith [sq_nonneg η]
  · dsimp [symSecondDiffKernel]
    rw [norm_div]
    have hnum1 : ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1))‖ ≤ (3 / 2 : ℝ) ^ 4 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
      have hre : (2 * (s + 1)).re = 2 * s.re + 2 := by simp; ring
      rw [hre]
      calc (1 + η) ^ (2 * s.re + 2) ≤ (3 / 2 : ℝ) ^ (2 * s.re + 2) :=
            Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
        _ ≤ (3 / 2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (3 / 2 : ℝ) ^ 4 := by norm_cast
    have hnum2 : ‖((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖ ≤ (5 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos ha_pos, Complex.add_re, Complex.one_re]
      have hp : (1 + η) ^ (s.re + 1) ≤ (3 / 2 : ℝ) ^ 2 := by
        calc (1 + η) ^ (s.re + 1) ≤ (3 / 2 : ℝ) ^ (s.re + 1) :=
              Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
          _ ≤ (3 / 2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (3 / 2 : ℝ) ^ 2 := by norm_cast
      exact mul_le_mul (by linarith) hp (by positivity) (by positivity)
    have hnum3 : ‖((1 + η : ℝ) : ℂ)‖ ≤ 3 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      linarith
    have hnum : ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
        ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖ ≤ 20 := by
      calc ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
            ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖
          ≤ ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
              ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖ + ‖((1 + η : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ (‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1))‖ +
              ‖((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖) + ‖((1 + η : ℝ) : ℂ)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((3 / 2 : ℝ) ^ 4 + (5 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2) + 3 / 2 := by
            linarith
        _ ≤ 20 := by norm_num
    have hden_ge : ‖s‖ ^ 2 ≤ ‖s * (s + 1)‖ := by
      have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
          Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
        nlinarith
      rw [norm_mul, sq]
      exact mul_le_mul_of_nonneg_left hs_le_s1 (norm_nonneg s)
    have hs_norm_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
    calc ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
          ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖ /
          ‖s * (s + 1)‖
        ≤ 20 / ‖s * (s + 1)‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ 20 / ‖s‖ ^ 2 := div_le_div_of_nonneg_left (by norm_num) hs_norm_pos hden_ge

private lemma integral_Ioi_log_sq_div_pow_four {M : ℝ} (hM : 2 ≤ M) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ 4) (Set.Ioi M) ∧
      (∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4) =
        (9 * (Real.log M) ^ 2 + 6 * Real.log M + 2) / (27 * M ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ -(9 * (Real.log t) ^ 2 + 6 * Real.log t + 2) / (27 * t ^ 3)
  have hderiv : ∀ t ∈ Set.Ici M, HasDerivAt F ((Real.log t) ^ 2 / t ^ 4) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [show M ≤ t from ht]
    have hlog := Real.hasDerivAt_log ht_pos.ne'
    have hnum : HasDerivAt (fun u ↦ -(9 * (Real.log u) ^ 2 + 6 * Real.log u + 2))
        (-(9 * (2 * (Real.log t) ^ 1 * t⁻¹) + 6 * t⁻¹)) t := by
      exact ((((hlog.pow 2).const_mul 9).add (hlog.const_mul 6)).add_const 2).neg
    have hden : HasDerivAt (fun u : ℝ ↦ 27 * u ^ 3) (27 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul 27
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  have hnonneg : ∀ t ∈ Set.Ioi M, 0 ≤ (Real.log t) ^ 2 / t ^ 4 := fun t _ ↦ by positivity
  have htendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ t : ℝ in Filter.atTop, ‖F t‖ ≤ (50 / 27 : ℝ) * (t ^ 2)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hlog_sqrt : Real.log t ≤ 2 * Real.sqrt t := by
        have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
          rw [Real.log_sqrt ht_pos.le]
          ring
        have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
        linarith
      have hlog_sq : (Real.log t) ^ 2 ≤ 4 * t := by
        calc (Real.log t) ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := by gcongr
          _ = 4 * (Real.sqrt t) ^ 2 := by ring
          _ = 4 * t := by rw [Real.sq_sqrt ht_pos.le]
      have hsqrt_le : Real.sqrt t ≤ t := by
        rw [Real.sqrt_le_left ht_pos.le]
        nlinarith
      have hlog_le : Real.log t ≤ 2 * t := by linarith
      have hnum_le : 9 * (Real.log t) ^ 2 + 6 * Real.log t + 2 ≤ 50 * t := by
        linarith
      have hnum_nn : 0 ≤ 9 * (Real.log t) ^ 2 + 6 * Real.log t + 2 := by positivity
      dsimp [F]
      rw [abs_div, abs_neg, abs_of_nonneg hnum_nn,
        abs_of_pos (by positivity : 0 < 27 * t ^ 3)]
      calc (9 * (Real.log t) ^ 2 + 6 * Real.log t + 2) / (27 * t ^ 3)
          ≤ (50 * t) / (27 * t ^ 3) := by gcongr
        _ = (50 / 27 : ℝ) * (t ^ 2)⁻¹ := by
            field_simp [ht_pos.ne']
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (50 / 27 : ℝ) * (t ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num))
      simpa using tendsto_const_nhds.mul h0
    exact squeeze_zero_norm' hbound hlim
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  dsimp [F]
  ring

private lemma real_log_add_seven_le_two_sqrt (t : ℝ) :
    Real.log (7 + |t|) ≤ 2 * Real.sqrt 7 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have h7t_pos : 0 < 7 + |t| := by positivity
  have h1 : Real.log (7 + |t|) ≤ 2 * Real.sqrt (7 + |t|) := by
    have hlog : Real.log (7 + |t|) = 2 * Real.log (Real.sqrt (7 + |t|)) := by
      rw [Real.log_sqrt h7t_pos.le]; ring
    have h2 : Real.log (Real.sqrt (7 + |t|)) ≤ Real.sqrt (7 + |t|) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h7t_pos)
    linarith
  have h2 : Real.sqrt (7 + |t|) ≤ Real.sqrt 7 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have hle : 7 + |t| ≤ 7 * (1 + |t|) := by linarith [abs_nonneg t]
    calc Real.sqrt (7 + |t|) ≤ Real.sqrt (7 * (1 + |t|)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 7 * Real.sqrt (1 + |t|) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 7 * (1 + |t|) ^ (1 / 2 : ℝ) := by simp_rw [Real.sqrt_eq_rpow]
  linarith

private lemma exp_cpow_vertical_split (v σ t : ℝ) :
    ((Real.exp v : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) + 1) =
      (((Real.exp v) ^ (σ + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) := by
  have hexp_c : ((Real.exp v : ℝ) : ℂ) = Complex.exp (v : ℂ) := Complex.ofReal_exp v
  have hlog : Complex.log ((Real.exp v : ℝ) : ℂ) = (v : ℂ) := by
    rw [hexp_c, Complex.log_exp]
    · simp [Real.pi_pos]
    · simp [Real.pi_pos.le]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'), hlog]
  have hmul : (v : ℂ) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1) =
      ((v * (σ + 1) : ℝ) : ℂ) + Complex.I * (t : ℂ) * (v : ℂ) := by
    push_cast; ring
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp]

private lemma symSecondDiff_g_L2_bound {C X η : ℝ} (hC : 0 < C) (hX : 1000000 ≤ X)
    (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hlogDeriv : ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (σ - 1 / 2)⁻¹ * Real.log (7 + |t|))
    (hg2 : MeasureTheory.Integrable (fun t : ℝ ↦
      ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
          (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        symSecondDiffKernel η (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) :
    (∫ t : ℝ,
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          symSecondDiffKernel η (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
      (2048 + 204800) * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_two : 2 < Real.log X := by
    have h2_19 : (2 : ℝ) ^ 19 ≤ X := by
      have : (2 : ℝ) ^ 19 = 524288 := by norm_num
      linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (19 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2_19
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let σ : ℝ := 1 / 2 + (Real.log X)⁻¹
  have hσ1 : 1 / 2 < σ := by dsimp [σ]; linarith [inv_pos.mpr hlogX_pos]
  have hσ_le_one : σ ≤ 1 := by
    have hinv : (Real.log X)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hlogX_pos]
      linarith
    dsimp [σ]
    linarith
  have hσ2 : σ ≤ 2 := by linarith
  let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let g : ℝ → ℂ := fun t ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) * symSecondDiffKernel η (s t)
  change (∫ t : ℝ, ‖g t‖ ^ 2) ≤ _
  change MeasureTheory.Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) at hg2
  have hs_re : ∀ t : ℝ, (s t).re = σ := fun t ↦ by simp [s]
  have hlog_g : ∀ t : ℝ,
      ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ ≤
        C * Real.log X * Real.log (7 + |t|) := by
    intro t
    rw [norm_neg]
    have hinv : (σ - 1 / 2)⁻¹ = Real.log X := by dsimp [σ]; simp
    have hld := hlogDeriv σ t hσ1 hσ2
    rw [hinv] at hld
    simpa [s] using hld
  have hker_g : ∀ t : ℝ,
      ‖symSecondDiffKernel η (s t)‖ ≤ min (16 * η ^ 2) (20 / ‖s t‖ ^ 2) := by
    intro t
    exact norm_symSecondDiffKernel_le_min hη_pos hη2
      (by rw [hs_re]; exact hσ1.le) (by rw [hs_re]; exact hσ_le_one)
  let M : ℝ := 1 / η
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]
    rw [le_div_iff₀ hη_pos]
    linarith
  have hM_leX : M ≤ X := by
    dsimp [M]
    rw [div_le_iff₀ hη_pos]
    have h1 := mul_le_mul_of_nonneg_right hη1 hX_pos.le
    rw [one_div_mul_cancel hX_pos.ne'] at h1
    linarith
  have hsplit : (∫ t : ℝ, ‖g t‖ ^ 2) =
      (∫ t : ℝ in Set.Icc (-M) M, ‖g t‖ ^ 2) +
        (∫ t : ℝ in (Set.Icc (-M) M)ᶜ, ‖g t‖ ^ 2) :=
    (MeasureTheory.integral_add_compl measurableSet_Icc hg2).symm
  have h_low_piece :
      (∫ t : ℝ in Set.Icc (-M) M, ‖g t‖ ^ 2) ≤
        2048 * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by
    have hpw : ∀ t ∈ Set.Icc (-M) M,
        ‖g t‖ ^ 2 ≤ 1024 * C ^ 2 * η ^ 4 * (Real.log X) ^ 4 := by
      intro t ht
      have ht_abs : |t| ≤ M := abs_le.mpr ht
      have h7t_le : 7 + |t| ≤ X ^ 2 := by nlinarith
      have hlog_bnd : Real.log (7 + |t|) ≤ 2 * Real.log X := by
        calc Real.log (7 + |t|) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h7t_le
          _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      have hg_t : ‖g t‖ ≤ 32 * C * η ^ 2 * (Real.log X) ^ 2 := by
        dsimp [g]
        rw [norm_mul]
        have h1 : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ ≤
            2 * C * (Real.log X) ^ 2 := by
          calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖
              ≤ C * Real.log X * Real.log (7 + |t|) := hlog_g t
            _ ≤ C * Real.log X * (2 * Real.log X) := by gcongr
            _ = 2 * C * (Real.log X) ^ 2 := by ring
        have h2 : ‖symSecondDiffKernel η (s t)‖ ≤ 16 * η ^ 2 :=
          (hker_g t).trans (min_le_left _ _)
        calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ *
              ‖symSecondDiffKernel η (s t)‖
            ≤ (2 * C * (Real.log X) ^ 2) * (16 * η ^ 2) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 32 * C * η ^ 2 * (Real.log X) ^ 2 := by ring
      calc ‖g t‖ ^ 2 ≤ (32 * C * η ^ 2 * (Real.log X) ^ 2) ^ 2 := by gcongr
        _ = 1024 * C ^ 2 * η ^ 4 * (Real.log X) ^ 4 := by ring
    have hvol : (MeasureTheory.volume.real (Set.Icc (-M) M)) = 2 * M := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hconst_int :
        MeasureTheory.IntegrableOn (fun _ : ℝ ↦ 1024 * C ^ 2 * η ^ 4 * (Real.log X) ^ 4)
          (Set.Icc (-M) M) :=
      MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc (∫ t : ℝ in Set.Icc (-M) M, ‖g t‖ ^ 2)
        ≤ ∫ _t : ℝ in Set.Icc (-M) M, (1024 * C ^ 2 * η ^ 4 * (Real.log X) ^ 4) :=
          MeasureTheory.setIntegral_mono_on hg2.integrableOn hconst_int
            measurableSet_Icc hpw
      _ = (MeasureTheory.volume.real (Set.Icc (-M) M)) *
            (1024 * C ^ 2 * η ^ 4 * (Real.log X) ^ 4) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = (2 / η) * (1024 * C ^ 2 * η ^ 4 * (Real.log X) ^ 4) := by
          rw [hvol]
          dsimp [M]
          ring
      _ = 2048 * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by
          field_simp [hη_pos.ne']
          ring
  have hcompl_eq : (Set.Icc (-M) M)ᶜ = Set.Iio (-M) ∪ Set.Ioi M := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases ht : -M ≤ t
      · exact Or.inr (h ht)
      · exact Or.inl (not_le.mp ht)
    · rintro (h | h) ht
      · linarith
      · exact h
  have hdisj : Disjoint (Set.Iio (-M)) (Set.Ioi M) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_Iio] at ht1
    rw [Set.mem_Ioi] at ht2
    linarith
  have h_high_tail_bound : ∀ t : ℝ, M < |t| →
      ‖g t‖ ^ 2 ≤ 6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log |t|) ^ 2 / |t| ^ 4) := by
    intro t ht
    have ht_ge2 : 2 ≤ |t| := by linarith
    have ht_pos : 0 < |t| := by linarith
    have h7t_le : 7 + |t| ≤ |t| ^ 4 := by
      have hsq : 4 ≤ |t| ^ 2 := by nlinarith
      have hcu : 4 * |t| ≤ |t| ^ 3 := by nlinarith
      have h4 : 4 * |t| ^ 2 ≤ |t| ^ 4 := by nlinarith
      nlinarith
    have hlog_bnd : Real.log (7 + |t|) ≤ 4 * Real.log |t| := by
      calc Real.log (7 + |t|) ≤ Real.log (|t| ^ 4) := Real.log_le_log (by positivity) h7t_le
        _ = 4 * Real.log |t| := by rw [Real.log_pow]; norm_num
    have hs_ge_abs : |t| ^ 2 ≤ ‖s t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [sq_abs]
      nlinarith [sq_nonneg σ]
    have hker2 : ‖symSecondDiffKernel η (s t)‖ ≤ 20 / |t| ^ 2 :=
      (hker_g t).trans ((min_le_right _ _).trans
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht_pos) hs_ge_abs))
    have hg_t : ‖g t‖ ≤ 80 * C * Real.log X * (Real.log |t| / |t| ^ 2) := by
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ *
            ‖symSecondDiffKernel η (s t)‖
          ≤ (C * Real.log X * (4 * Real.log |t|)) * (20 / |t| ^ 2) := by
            have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ ≤
                C * Real.log X * (4 * Real.log |t|) := by
              calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖
                  ≤ C * Real.log X * Real.log (7 + |t|) := hlog_g t
                _ ≤ C * Real.log X * (4 * Real.log |t|) := by gcongr
            have hlogt_nn : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
            exact mul_le_mul hld hker2 (norm_nonneg _) (by positivity)
        _ = 80 * C * Real.log X * (Real.log |t| / |t| ^ 2) := by ring
    calc ‖g t‖ ^ 2 ≤ (80 * C * Real.log X * (Real.log |t| / |t| ^ 2)) ^ 2 := by gcongr
      _ = 6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log |t|) ^ 2 / |t| ^ 4) := by ring
  obtain ⟨hIoi_int, hIoi_val⟩ := integral_Ioi_log_sq_div_pow_four hM_ge2
  have hIoi_le :
      (∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4) ≤ (Real.log X) ^ 2 * η ^ 3 := by
    rw [hIoi_val]
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hlogM_le : Real.log M ≤ Real.log X := Real.log_le_log (by linarith) hM_leX
    have hlogX_ge1 : (1 : ℝ) ≤ (Real.log X) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log X := by linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Real.log X * Real.log X := mul_le_mul h1 h1 (by norm_num) hlogX_pos.le
        _ = (Real.log X) ^ 2 := (sq _).symm
    have hlogM_sq : (Real.log M) ^ 2 ≤ (Real.log X) ^ 2 := by gcongr
    have hlogM_le_sq : Real.log M ≤ (Real.log X) ^ 2 := by
      calc Real.log M ≤ Real.log X := hlogM_le
        _ = Real.log X * 1 := (mul_one _).symm
        _ ≤ Real.log X * Real.log X :=
            mul_le_mul_of_nonneg_left (by linarith) hlogX_pos.le
        _ = (Real.log X) ^ 2 := (sq _).symm
    have hnum_le : 9 * (Real.log M) ^ 2 + 6 * Real.log M + 2 ≤ 27 * (Real.log X) ^ 2 := by
      linarith
    have hM3_pos : 0 < 27 * M ^ 3 := by positivity
    calc (9 * (Real.log M) ^ 2 + 6 * Real.log M + 2) / (27 * M ^ 3)
        ≤ (27 * (Real.log X) ^ 2) / (27 * M ^ 3) := by gcongr
      _ = (Real.log X) ^ 2 * (M⁻¹) ^ 3 := by
          rw [mul_div_mul_left _ _ (by norm_num : (27 : ℝ) ≠ 0), div_eq_mul_inv, inv_pow]
      _ = (Real.log X) ^ 2 * η ^ 3 := by
          dsimp [M]
          rw [one_div, inv_inv]
  have h_Ioi_piece :
      (∫ t : ℝ in Set.Ioi M, ‖g t‖ ^ 2) ≤ 6400 * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by
    have hpw : ∀ t ∈ Set.Ioi M,
        ‖g t‖ ^ 2 ≤ 6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log t) ^ 2 / t ^ 4) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have ht_abs : |t| = t := abs_of_pos (by linarith)
      have h1 := h_high_tail_bound t (by rwa [ht_abs])
      rwa [ht_abs] at h1
    calc (∫ t : ℝ in Set.Ioi M, ‖g t‖ ^ 2)
        ≤ ∫ t : ℝ in Set.Ioi M,
            6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log t) ^ 2 / t ^ 4) :=
          MeasureTheory.setIntegral_mono_on hg2.integrableOn (hIoi_int.const_mul _)
            measurableSet_Ioi hpw
      _ = 6400 * C ^ 2 * (Real.log X) ^ 2 * ∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ 6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log X) ^ 2 * η ^ 3) := by gcongr
      _ = 6400 * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by ring
  have h_Iio_piece :
      (∫ t : ℝ in Set.Iio (-M), ‖g t‖ ^ 2) ≤ 6400 * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by
    have himg_neg : Neg.neg '' Set.Ioi M = Set.Iio (-M) := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      constructor
      · rintro ⟨u, hu, rfl⟩; linarith
      · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
    have hcov_neg :
        (∫ t : ℝ in Set.Iio (-M), ‖g t‖ ^ 2) = ∫ t : ℝ in Set.Ioi M, ‖g (-t)‖ ^ 2 := by
      rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have hpw : ∀ t ∈ Set.Ioi M,
        ‖g (-t)‖ ^ 2 ≤ 6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log t) ^ 2 / t ^ 4) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (by linarith)]
      have h1 := h_high_tail_bound (-t) (by rwa [ht_abs])
      rwa [ht_abs] at h1
    have hg_neg_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖g (-t)‖ ^ 2) (Set.Ioi M) :=
      (hg2.comp_neg).integrableOn
    rw [hcov_neg]
    calc (∫ t : ℝ in Set.Ioi M, ‖g (-t)‖ ^ 2)
        ≤ ∫ t : ℝ in Set.Ioi M,
            6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log t) ^ 2 / t ^ 4) :=
          MeasureTheory.setIntegral_mono_on hg_neg_int (hIoi_int.const_mul _)
            measurableSet_Ioi hpw
      _ = 6400 * C ^ 2 * (Real.log X) ^ 2 * ∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ 6400 * C ^ 2 * (Real.log X) ^ 2 * ((Real.log X) ^ 2 * η ^ 3) := by gcongr
      _ = 6400 * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by ring
  have h_high_piece :
      (∫ t : ℝ in (Set.Icc (-M) M)ᶜ, ‖g t‖ ^ 2) ≤
        204800 * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by
    rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hg2.integrableOn hg2.integrableOn]
    have hpos_term : 0 ≤ C ^ 2 * η ^ 3 * (Real.log X) ^ 4 := by positivity
    nlinarith
  rw [hsplit]
  linarith

/-- **T39d (Smoothed Second-Difference $L^2$ Moment Bound Under Solved GRH)**:
Combines `T39a`–`T39c` with `psiOne_sub_half_sq_eq_smoothedPerron_vertical_strip_of_grh` along
`σ = 1 / 2 + (Real.log X)⁻¹` (`X ≥ 1,000,000`, `1 / X ≤ η ≤ 1 / 2`). -/
theorem exists_symSecondDiff_L2_bound_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 1000000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X ^ 4 * η ^ 3 * (Real.log X) ^ 4 := by
  obtain ⟨C, hC, hlogDeriv⟩ := norm_logDeriv_entireL_one_le_inv_sub_half_of_grh
  let K : ℝ := (243 * Real.exp 2) * (Real.exp 4 / (2 * Real.pi)) *
    ((2048 + 204800) * C ^ 2)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun X η hX hη1 hη2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_two : 2 < Real.log X := by
    have h2_19 : (2 : ℝ) ^ 19 ≤ X := by
      have : (2 : ℝ) ^ 19 = 524288 := by norm_num
      linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (19 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2_19
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let σ : ℝ := 1 / 2 + (Real.log X)⁻¹
  have hσ1 : 1 / 2 < σ := by
    dsimp [σ]
    linarith [inv_pos.mpr hlogX_pos]
  have hσ_le_one : σ ≤ 1 := by
    have hinv : (Real.log X)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hlogX_pos]
      linarith
    dsimp [σ]
    linarith
  have hσ2 : σ ≤ 2 := by linarith
  let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let g : ℝ → ℂ := fun t ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) * symSecondDiffKernel η (s t)
  have hs_re : ∀ t : ℝ, (s t).re = σ := fun t ↦ by simp [s]
  have hs_ne : ∀ t : ℝ, s t ≠ 0 := fun t h0 ↦ by
    have := hs_re t; rw [h0, Complex.zero_re] at this; linarith
  have hs1_ne : ∀ t : ℝ, s t + 1 ≠ 0 := fun t h0 ↦ by
    have : (s t + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re, hs_re] at this
    linarith
  have hlog_g : ∀ t : ℝ,
      ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ ≤
        C * Real.log X * Real.log (7 + |t|) := by
    intro t
    rw [norm_neg]
    have hinv : (σ - 1 / 2)⁻¹ = Real.log X := by
      dsimp [σ]
      simp
    have hld := hlogDeriv σ t hσ1 hσ2
    rw [hinv] at hld
    simpa [s] using hld
  have hker_g : ∀ t : ℝ,
      ‖symSecondDiffKernel η (s t)‖ ≤ min (16 * η ^ 2) (20 / ‖s t‖ ^ 2) := by
    intro t
    exact norm_symSecondDiffKernel_le_min hη_pos hη2
      (by rw [hs_re]; exact hσ1.le) (by rw [hs_re]; exact hσ_le_one)
  have hg_cont : Continuous g := by
    have hs_cont : Continuous s :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hld_on : ContinuousOn (fun z ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z)
        {z : ℂ | 1 / 2 < z.re} :=
      (analyticOnNhd_logDeriv_entireL_rightOfHalf 1).differentiableOn.continuousOn.neg
    have hld_cont : Continuous (fun t : ℝ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) :=
      hld_on.comp_continuous hs_cont fun t ↦ by simpa [hs_re] using hσ1
    have hker_cont : Continuous (fun t : ℝ ↦ symSecondDiffKernel η (s t)) := by
      dsimp [symSecondDiffKernel]
      have h1η_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hnum : Continuous (fun t : ℝ ↦
          ((1 + η : ℝ) : ℂ) ^ (2 * (s t + 1)) -
            ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s t + 1) + ((1 + η : ℝ) : ℂ)) := by
        have hcpow1 : Continuous (fun t : ℝ ↦ ((1 + η : ℝ) : ℂ) ^ (2 * (s t + 1))) :=
          Continuous.const_cpow (continuous_const.mul (hs_cont.add continuous_const)) (Or.inl h1η_ne)
        have hcpow2 : Continuous (fun t : ℝ ↦ ((1 + η : ℝ) : ℂ) ^ (s t + 1)) :=
          Continuous.const_cpow (hs_cont.add continuous_const) (Or.inl h1η_ne)
        exact (hcpow1.sub (continuous_const.mul hcpow2)).add continuous_const
      exact hnum.div₀ (hs_cont.mul (hs_cont.add continuous_const))
        fun t ↦ mul_ne_zero (hs_ne t) (hs1_ne t)
    exact hld_cont.mul hker_cont
  have hs_sq_ge : ∀ t : ℝ, (1 + |t|) ^ 2 ≤ 8 * ‖s t‖ ^ 2 := by
    intro t
    have hnorm_sq : ‖s t‖ ^ 2 = σ ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s, pow_two]
    have h1 : 1 ≤ 4 * σ ^ 2 := by nlinarith
    have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 1)]
    have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
    rw [sq_abs] at h3
    rw [hnorm_sq]
    nlinarith
  have hg_decay : ∀ t : ℝ,
      ‖g t‖ ≤ (320 * Real.sqrt 7 * C * Real.log X) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    intro t
    have h1t_pos : 0 < 1 + |t| := by positivity
    have hs_pos : 0 < ‖s t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hs_ne t))
    have hinv_s : 20 / ‖s t‖ ^ 2 ≤ 160 * (1 + |t|) ^ (-2 : ℝ) := by
      have h1 : 1 / ‖s t‖ ^ 2 ≤ 8 / (1 + |t|) ^ 2 := by
        rw [div_le_div_iff₀ hs_pos (by positivity)]
        linarith [hs_sq_ge t]
      have h2 : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
        rw [Real.rpow_neg h1t_pos.le, Real.rpow_two]
      rw [h2]
      calc 20 / ‖s t‖ ^ 2 = 20 * (1 / ‖s t‖ ^ 2) := by ring
        _ ≤ 20 * (8 / (1 + |t|) ^ 2) := by gcongr
        _ = 160 * ((1 + |t|) ^ 2)⁻¹ := by ring
    have hlog_bnd : Real.log (7 + |t|) ≤ 2 * Real.sqrt 7 * (1 + |t|) ^ (1 / 2 : ℝ) :=
      real_log_add_seven_le_two_sqrt t
    have hker2 : ‖symSecondDiffKernel η (s t)‖ ≤ 160 * (1 + |t|) ^ (-2 : ℝ) :=
      (hker_g t).trans ((min_le_right _ _).trans hinv_s)
    have hlog7_nn : 0 ≤ Real.log (7 + |t|) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [g]
    rw [norm_mul]
    calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ * ‖symSecondDiffKernel η (s t)‖
        ≤ (C * Real.log X * Real.log (7 + |t|)) * (160 * (1 + |t|) ^ (-2 : ℝ)) :=
          mul_le_mul (hlog_g t) hker2 (norm_nonneg _) (by positivity)
      _ ≤ (C * Real.log X * (2 * Real.sqrt 7 * (1 + |t|) ^ (1 / 2 : ℝ))) *
            (160 * (1 + |t|) ^ (-2 : ℝ)) := by
          gcongr
      _ = (320 * Real.sqrt 7 * C * Real.log X) *
            ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
      _ = (320 * Real.sqrt 7 * C * Real.log X) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1t_pos]
          norm_num
  have hint_rpow : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (3 / 2 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  have hg1 : MeasureTheory.Integrable g := by
    refine (hint_rpow.const_mul (320 * Real.sqrt 7 * C * Real.log X)).mono'
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_decay)
  have hg2 : MeasureTheory.Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) := by
    let B : ℝ := (320 * Real.sqrt 7 * C * Real.log X) ^ 2
    refine (hint_rpow.const_mul B).mono' (hg_cont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1t_ge : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hrpow_le : (1 + |t|) ^ (-(3 : ℝ)) ≤ (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1t_ge (by norm_num)
    have hsq : ‖g t‖ ^ 2 ≤ B * (1 + |t|) ^ (-(3 : ℝ)) := by
      calc ‖g t‖ ^ 2
          ≤ ((320 * Real.sqrt 7 * C * Real.log X) * (1 + |t|) ^ (-(3 / 2 : ℝ))) ^ 2 := by
            gcongr; exact hg_decay t
        _ = B * ((1 + |t|) ^ (-(3 / 2 : ℝ))) ^ 2 := by dsimp [B]; ring
        _ = B * (1 + |t|) ^ (-(3 : ℝ)) := by
            rw [← Real.rpow_natCast ((1 + |t|) ^ (-(3 / 2 : ℝ))) 2,
              ← Real.rpow_mul (by positivity)]
            norm_num
    exact hsq.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
  -- Now relate symSecondDiffPsiOneErr (Real.exp v) η to the Fourier integral of g
  let Φ : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hpsi_centered_eq : ∀ y : ℝ, 1 ≤ y →
      ((psiOneCentered y : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y (s t) := by
    intro y hy
    have h := psiOne_sub_half_sq_eq_smoothedPerron_vertical_strip_of_grh hy hσ1 hσ2
    dsimp [psiOneCentered]
    push_cast at h ⊢
    linear_combination h
  have herr_eq : ∀ u : ℝ, 1 ≤ u →
      ((symSecondDiffPsiOneErr u η : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g t * (u : ℂ) ^ (s t + 1) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have h1η_pos : 0 < 1 + η := by linarith
    have h1η_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1η_pos.ne'
    have hu1 : 1 ≤ u * (1 + η) := by nlinarith
    have hu2 : 1 ≤ u * (1 + η) ^ 2 := by nlinarith
    have hi0 := integrable_smoothedPerronIntegrand_vertical_of_grh hu_pos hσ1 hσ2
    have hi1 := integrable_smoothedPerronIntegrand_vertical_of_grh (by linarith : 0 < u * (1 + η)) hσ1 hσ2
    have hi2 := integrable_smoothedPerronIntegrand_vertical_of_grh (by linarith : 0 < u * (1 + η) ^ 2) hσ1 hσ2
    dsimp [symSecondDiffPsiOneErr]
    push_cast
    rw [hpsi_centered_eq _ hu2, hpsi_centered_eq _ hu1, hpsi_centered_eq _ hu]
    have hfactor_pi :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2) (s t)) -
          ((2 + η : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η)) (s t))) +
          ((1 + η : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u (s t))) =
          (1 / (2 * Real.pi) : ℂ) *
            ((∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2) (s t)) -
              ((2 + η : ℝ) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η)) (s t)) +
              ((1 + η : ℝ) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u (s t))) := by
      ring
    push_cast at hfactor_pi
    rw [hfactor_pi]
    congr 1
    dsimp [s]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub hi2 (hi1.const_mul _)]
    have hadd_eq :
        (∫ a : ℝ,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2)
                ((σ : ℂ) + (a : ℂ) * Complex.I) -
              ((2 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                (u * (1 + η)) ((σ : ℂ) + (a : ℂ) * Complex.I)) +
          ∫ a : ℝ,
            ((1 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u
              ((σ : ℂ) + (a : ℂ) * Complex.I) =
        ∫ a : ℝ,
          (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2)
                ((σ : ℂ) + (a : ℂ) * Complex.I) -
              ((2 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                (u * (1 + η)) ((σ : ℂ) + (a : ℂ) * Complex.I)) +
            ((1 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u
              ((σ : ℂ) + (a : ℂ) * Complex.I) :=
      (MeasureTheory.integral_add (hi2.sub (hi1.const_mul _)) (hi0.const_mul _)).symm
    push_cast at hadd_eq
    rw [hadd_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [smoothedPerronIntegrand, g, symSecondDiffKernel]
    have hcp1 : ((u * (1 + η) : ℝ) : ℂ) ^ (s t + 1) =
        (u : ℂ) ^ (s t + 1) * ((1 + η : ℝ) : ℂ) ^ (s t + 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu_pos.le h1η_pos.le]
    have hcp2 : ((u * (1 + η) ^ 2 : ℝ) : ℂ) ^ (s t + 1) =
        (u : ℂ) ^ (s t + 1) * ((1 + η : ℝ) : ℂ) ^ (2 * (s t + 1)) := by
      have hsq : ((1 + η) ^ 2 : ℝ) = (1 + η) * (1 + η) := sq (1 + η)
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu_pos.le (sq_nonneg _),
        hsq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1η_pos.le h1η_pos.le,
        ← Complex.cpow_add _ _ h1η_ne, ← two_mul]
    dsimp [s] at hcp1 hcp2 ⊢
    rw [hcp1, hcp2]
    push_cast
    ring
  have herr_exp_eq : ∀ v : ℝ, 1 ≤ Real.exp v →
      (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 =
        (Real.exp v) ^ (2 * (σ + 1)) * ‖Φ v‖ ^ 2 := by
    intro v hv1
    have hc : ((symSecondDiffPsiOneErr (Real.exp v) η : ℝ) : ℂ) =
        (((Real.exp v) ^ (σ + 1) : ℝ) : ℂ) * Φ v := by
      rw [herr_eq (Real.exp v) hv1]
      dsimp [Φ]
      have hcongr : (fun t : ℝ ↦ g t * ((Real.exp v : ℝ) : ℂ) ^ (s t + 1)) =
          fun t : ℝ ↦ (((Real.exp v) ^ (σ + 1) : ℝ) : ℂ) *
            (g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
        ext t
        dsimp [s]
        rw [exp_cpow_vertical_split v σ t]
        ring
      rw [hcongr, MeasureTheory.integral_const_mul]
      ring
    have hnorm_sq : ‖((symSecondDiffPsiOneErr (Real.exp v) η : ℝ) : ℂ)‖ ^ 2 =
        (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq, hc, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos v).le _),
      ← Real.rpow_natCast ((Real.exp v) ^ (σ + 1)) 2,
      ← Real.rpow_mul (Real.exp_pos v).le, Nat.cast_ofNat, mul_comm (σ + 1) (2 : ℝ)]
  -- Change of variables u = Real.exp v on S = Icc (log X) (log (3 * X))
  let S : Set ℝ := Set.Icc (Real.log X) (Real.log (3 * X))
  have himage : Real.exp '' S = Set.Icc X (3 * X) := by
    ext u
    simp only [Set.mem_image, S, Set.mem_Icc]
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact ⟨(Real.exp_log hX_pos).symm.trans_le (Real.exp_le_exp.mpr hv1),
        (Real.exp_le_exp.mpr hv2).trans_eq (Real.exp_log (by linarith))⟩
    · rintro ⟨hu1, hu2⟩
      have hu_pos : 0 < u := by linarith
      refine ⟨Real.log u, ⟨Real.log_le_log hX_pos hu1, Real.log_le_log hu_pos hu2⟩,
        Real.exp_log hu_pos⟩
  have hcov :
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) =
        ∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := by
    rw [← himage, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos v), smul_eq_mul]
  -- Pointwise bound on S: Real.exp v * (Real.exp v) ^ (2 * (σ + 1)) ≤ 243 * exp 2 * X ^ 4
  have hexp_weight_le : ∀ v ∈ S,
      Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 ≤
        (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2 := by
    intro v hv
    have hv_exp_ge : X ≤ Real.exp v := by
      simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
    have hv_exp_le : Real.exp v ≤ 3 * X := by
      simpa [Real.exp_log (by linarith : 0 < 3 * X)] using Real.exp_le_exp.mpr hv.2
    have hv1 : 1 ≤ Real.exp v := by linarith
    rw [herr_exp_eq v hv1, ← mul_assoc]
    have hpow_eq : Real.exp v * (Real.exp v) ^ (2 * (σ + 1)) =
        (Real.exp v) ^ (2 * σ + 3) := by
      nth_rw 1 [← Real.rpow_one (Real.exp v)]
      rw [← Real.rpow_add (Real.exp_pos v)]
      congr 1
      ring
    rw [hpow_eq]
    have hexp_nn : 0 ≤ 2 * σ + 3 := by linarith
    have h_3X : (Real.exp v) ^ (2 * σ + 3) ≤ (3 * X) ^ (2 * σ + 3) :=
      Real.rpow_le_rpow (Real.exp_pos v).le hv_exp_le hexp_nn
    have h_split : (3 * X) ^ (2 * σ + 3) =
        (3 : ℝ) ^ (2 * σ + 3) * X ^ (4 : ℝ) * X ^ (2 / Real.log X) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le, mul_assoc ((3 : ℝ) ^ (2 * σ + 3)),
        ← Real.rpow_add hX_pos]
      congr 2
      dsimp [σ]
      ring
    have h3_le : (3 : ℝ) ^ (2 * σ + 3) ≤ 243 := by
      calc (3 : ℝ) ^ (2 * σ + 3) ≤ (3 : ℝ) ^ (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 243 := by norm_num
    have hX_log : X ^ (2 / Real.log X) = Real.exp 2 := by
      rw [Real.rpow_def_of_pos hX_pos]
      congr 1
      field_simp [hlogX_pos.ne']
    have hX4 : X ^ (4 : ℝ) = X ^ (4 : ℕ) := by norm_cast
    have h_weight : (Real.exp v) ^ (2 * σ + 3) ≤ 243 * Real.exp 2 * X ^ 4 := by
      calc (Real.exp v) ^ (2 * σ + 3)
          ≤ (3 * X) ^ (2 * σ + 3) := h_3X
        _ = (3 : ℝ) ^ (2 * σ + 3) * X ^ (4 : ℝ) * X ^ (2 / Real.log X) := h_split
        _ ≤ 243 * X ^ 4 * Real.exp 2 := by
            rw [hX4, hX_log]
            gcongr
        _ = 243 * Real.exp 2 * X ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right h_weight (sq_nonneg _)
  have hΦ_cont : Continuous Φ := by
    have hexp_norm : ∀ t v : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
      intro t v
      have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I (t * v)
    have hF_cont : Continuous (fun v : ℝ ↦
        ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
      refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖g t‖) ?_ ?_ hg1.norm ?_
      · intro v
        exact hg1.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
      · intro v
        refine Filter.Eventually.of_forall fun t ↦ ?_
        rw [norm_mul, hexp_norm t v, mul_one]
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    exact continuous_const.mul hF_cont
  have hΦ_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖Φ v‖ ^ 2) S :=
    (hΦ_cont.norm.pow 2).integrableOn_Icc
  have hS_sub : S ⊆ Set.Icc (Real.log X) (Real.log X + 2) := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    have hlog3 : Real.log 3 ≤ 2 := by
      have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hexp2 : (3 : ℝ) < Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      exact (Real.log_le_log (by norm_num) hexp2.le).trans_eq (Real.log_exp 2)
    have hlog3X : Real.log (3 * X) = Real.log 3 + Real.log X :=
      Real.log_mul (by norm_num) hX_pos.ne'
    linarith [hv.2]
  have hΦ_int_win : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖Φ v‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) :=
    (hΦ_cont.norm.pow 2).integrableOn_Icc
  have h_to_plancherel :
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        (243 * Real.exp 2 * X ^ 4) * (Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
    let W : ℝ → ℝ := fun v ↦ Real.exp v * (Real.exp v) ^ (2 * (σ + 1)) * ‖Φ v‖ ^ 2
    have hW_cont : Continuous W :=
      ((Real.continuous_exp.mul ((Real.continuous_exp.rpow_const
        fun v ↦ Or.inl (Real.exp_pos v).ne'))).mul (hΦ_cont.norm.pow 2))
    have hW_int_S : MeasureTheory.IntegrableOn W S := hW_cont.integrableOn_Icc
    have hcongr_W :
        (∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2) =
          ∫ v : ℝ in S, W v := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
      have hv_exp_ge : X ≤ Real.exp v := by
        simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
      rw [herr_exp_eq v (by linarith)]
      dsimp [W]
      ring
    have hW_le : ∀ v ∈ S, W v ≤ (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2 := by
      intro v hv
      have hv_exp_ge : X ≤ Real.exp v := by
        simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
      have hv1 : 1 ≤ Real.exp v := by linarith
      have h1 := hexp_weight_le v hv
      rw [herr_exp_eq v hv1] at h1
      simpa [W, mul_assoc] using h1
    have h1 : (∫ v : ℝ in S, W v) ≤
        ∫ v : ℝ in S, (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_on hW_int_S (hΦ_int_S.const_mul _)
        measurableSet_Icc hW_le
    have h2 : (∫ v : ℝ in S, (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2) =
        (243 * Real.exp 2 * X ^ 4) * ∫ v : ℝ in S, ‖Φ v‖ ^ 2 :=
      MeasureTheory.integral_const_mul _ _
    have h3 : (∫ v : ℝ in S, ‖Φ v‖ ^ 2) ≤
        ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2 :=
      MeasureTheory.setIntegral_mono_set hΦ_int_win
        (Filter.Eventually.of_forall fun v ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hS_sub h)
    have h4 : (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2) ≤
        (Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 :=
      integral_Icc_norm_sq_fourier_le_gaussian hg1 hg2 (Real.log X)
    calc (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2)
        = ∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := hcov
      _ = ∫ v : ℝ in S, W v := hcongr_W
      _ ≤ ∫ v : ℝ in S, (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2 := h1
      _ = (243 * Real.exp 2 * X ^ 4) * ∫ v : ℝ in S, ‖Φ v‖ ^ 2 := h2
      _ ≤ (243 * Real.exp 2 * X ^ 4) *
            ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2 := by
          gcongr
      _ ≤ (243 * Real.exp 2 * X ^ 4) *
            ((Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2) := by
          gcongr
      _ = (243 * Real.exp 2 * X ^ 4) * (Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 := by
          ring
  have hg2_total :
      (∫ t : ℝ, ‖g t‖ ^ 2) ≤ (2048 + 204800) * C ^ 2 * η ^ 3 * (Real.log X) ^ 4 :=
    symSecondDiff_g_L2_bound hC hX hη1 hη2 hlogDeriv hg2
  calc (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2)
      ≤ (243 * Real.exp 2 * X ^ 4) * (Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g t‖ ^ 2 :=
        h_to_plancherel
    _ ≤ (243 * Real.exp 2 * X ^ 4) * (Real.exp 4 / (2 * Real.pi)) *
          ((2048 + 204800) * C ^ 2 * η ^ 3 * (Real.log X) ^ 4) := by
        gcongr
    _ = K * X ^ 4 * η ^ 3 * (Real.log X) ^ 4 := by
        dsimp [K]
        ring

end Andrica
