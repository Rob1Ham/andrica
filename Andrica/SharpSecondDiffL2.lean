import Andrica.DirichletPolyL2
import Andrica.RHZeroDecomp
import Andrica.GaussianPlancherel
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Task `T43B` — Sharp `O(X^4 * η^3 * (log X)^2)` Second-Difference $L^2$ Moment Under `RiemannHypothesis`

Isolated Neon proof task (`Andrica/Tasks/T43B_SharpSecondDiffL2.lean`).
Read `research/mathlib_kb/14_wave11_selberg_dirichlet_poly_hyperbola.md`, `Andrica/GaussianPlancherel.lean`,
and `Andrica/RHZeroDecomp.lean` first.

Combines `exists_criticalLine_zero_decomp_of_rh` (`Andrica/RHZeroDecomp.lean`),
`integral_Icc_norm_sq_fourier_le_gaussian` (`Andrica/GaussianPlancherel.lean`), and the three `T43A`
analytic interfaces (`hPole`, `hBucket`, `hDslope`) to eliminate BOTH `(σ - 1/2)⁻¹ = log X` factors
from `exists_symSecondDiff_L2_bound_of_grh`, proving Selberg's sharp `O(X^4 * η^3 * (log X)^2)` $L^2$
bound under `RiemannHypothesis` alone!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

section Helpers1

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

private lemma L_near_length_le_of_decomp {L : List ℂ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hL_count : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|))
    (t : ℝ) :
    ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).length : ℝ) ≤
      10 * C₀ * Real.log (7 + |t|) := by
  let L_near : List ℂ := L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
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

private lemma norm_logDeriv_entireL_one_le_inv_sub_half_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (σ - 1 / 2)⁻¹ * Real.log (7 + |t|) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hdecomp⟩ := exists_criticalLine_zero_decomp_of_rh hRH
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
    have hre : (s - ρ).re = σ - 1 / 2 := by simp [s, hρ_re]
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
  have hlen_real : (L_near.length : ℝ) ≤ 10 * C₀ * Real.log (7 + |t|) :=
    L_near_length_le_of_decomp hC₀ hL_count t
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

private lemma real_log_add_seven_le_two_sqrt_aux (t : ℝ) :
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

end Helpers1

/-- **T43B.1 (`RiemannHypothesis`-Only Bochner Vertical Integral for `psiOneCentered`)**:
Combines `tendsto_intervalIntegral_smoothedPerron_of_rh` and `exists_criticalLine_zero_decomp_of_rh`
to establish Bochner integrability and exact Mellin–Perron representation on `1 / 2 < σ ≤ 2` under
`RiemannHypothesis` alone. -/
theorem psiOneCentered_eq_smoothedPerron_vertical_of_rh
    (hRH : RiemannHypothesis) {y σ : ℝ} (hy : 1 ≤ y) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
        ((σ : ℂ) + (t : ℂ) * Complex.I)) ∧
    ((psiOneCentered y : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
          ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  obtain ⟨C, hC, hlogDeriv⟩ := norm_logDeriv_entireL_one_le_inv_sub_half_of_rh hRH
  let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_cont : Continuous s :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_re : ∀ t : ℝ, (s t).re = σ := fun t ↦ by simp [s]
  have hs_ne : ∀ t : ℝ, s t ≠ 0 := fun t h0 ↦ by
    have := hs_re t; rw [h0, Complex.zero_re] at this; linarith
  have hs1_ne : ∀ t : ℝ, s t + 1 ≠ 0 := fun t h0 ↦ by
    have : (s t + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re, hs_re] at this
    linarith
  have hcont_ld : Continuous (fun t : ℝ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) := by
    have hlog : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun z ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) z /
          entireL (1 : DirichletCharacter ℂ 1) z := by
      ext z; exact logDeriv_apply _ z
    have hon : ContinuousOn (fun z ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z)
        {z : ℂ | 1 / 2 < z.re} := by
      rw [hlog]
      exact ((analyticOnNhd_entireL 1 _).deriv.div (analyticOnNhd_entireL 1 _)
        (fun _ hz ↦ entireL_one_ne_zero_of_rh hRH hz)).differentiableOn.continuousOn.neg
    exact hon.comp_continuous hs_cont fun t ↦ by simpa [hs_re] using hσ1
  have hcont_ker : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (s t + 1) / (s t * (s t + 1))) := by
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    have hnum : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (s t + 1)) :=
      Continuous.const_cpow (hs_cont.add continuous_const) (Or.inl hy_ne)
    exact hnum.div₀ (hs_cont.mul (hs_cont.add continuous_const))
      fun t ↦ mul_ne_zero (hs_ne t) (hs1_ne t)
  have hcont : Continuous
      (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y (s t)) :=
    hcont_ld.mul hcont_ker
  let K : ℝ := 16 * Real.sqrt 7 * C * (σ - 1 / 2)⁻¹ * y ^ (σ + 1)
  have hσ_pos : 0 < σ - 1 / 2 := by linarith
  have hK_nn : 0 ≤ K := by positivity
  have hbound : ∀ t : ℝ,
      ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y (s t)‖ ≤
        K * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    intro t
    have h1t_pos : 0 < 1 + |t| := by positivity
    have hy_pow : ‖(y : ℂ) ^ (s t + 1)‖ = y ^ (σ + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      simp [s]
    have hs_sq_ge : (1 + |t|) ^ 2 ≤ 8 * ‖s t‖ ^ 2 := by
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
    have hden_ge : ‖s t‖ ^ 2 ≤ ‖s t * (s t + 1)‖ := by
      have hle : ‖s t‖ ≤ ‖s t + 1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg (s t)) (norm_nonneg (s t + 1)),
          Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
          Complex.add_im, Complex.mul_im, zero_add, Complex.one_im]
        nlinarith
      rw [norm_mul, sq]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    have hs_pos : 0 < ‖s t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hs_ne t))
    have hinv_den : (‖s t * (s t + 1)‖)⁻¹ ≤ 8 * (1 + |t|) ^ (-2 : ℝ) := by
      have h1 : (‖s t * (s t + 1)‖)⁻¹ ≤ (‖s t‖ ^ 2)⁻¹ := inv_anti₀ hs_pos hden_ge
      have h2 : (‖s t‖ ^ 2)⁻¹ ≤ 8 * ((1 + |t|) ^ 2)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hs_pos]
        calc (1 : ℝ) = (1 + |t|) ^ 2 * ((1 + |t|) ^ 2)⁻¹ := by field_simp
          _ ≤ (8 * ‖s t‖ ^ 2) * ((1 + |t|) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hs_sq_ge (by positivity)
          _ = 8 * ((1 + |t|) ^ 2)⁻¹ * ‖s t‖ ^ 2 := by ring
      have h3 : ((1 + |t|) ^ 2)⁻¹ = (1 + |t|) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg h1t_pos.le, Real.rpow_two]
      exact h1.trans (h3 ▸ h2)
    have hker_le : ‖(y : ℂ) ^ (s t + 1) / (s t * (s t + 1))‖ ≤
        y ^ (σ + 1) * (8 * (1 + |t|) ^ (-2 : ℝ)) := by
      rw [norm_div, div_eq_mul_inv, hy_pow]
      exact mul_le_mul_of_nonneg_left hinv_den (by positivity)
    have hlog_t := hlogDeriv σ t hσ1 hσ2
    have hsqrt_bnd := real_log_add_seven_le_two_sqrt_aux t
    have hlog7_nn : 0 ≤ Real.log (7 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    change ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) *
        ((y : ℂ) ^ (s t + 1) / (s t * (s t + 1)))‖ ≤ _
    rw [norm_mul, norm_neg]
    calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ *
          ‖(y : ℂ) ^ (s t + 1) / (s t * (s t + 1))‖
        ≤ (C * (σ - 1 / 2)⁻¹ * Real.log (7 + |t|)) *
            (y ^ (σ + 1) * (8 * (1 + |t|) ^ (-2 : ℝ))) :=
          mul_le_mul hlog_t hker_le (norm_nonneg _) (by positivity)
      _ ≤ (C * (σ - 1 / 2)⁻¹ * (2 * Real.sqrt 7 * (1 + |t|) ^ (1 / 2 : ℝ))) *
            (y ^ (σ + 1) * (8 * (1 + |t|) ^ (-2 : ℝ))) := by
          gcongr
      _ = K * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by
          dsimp [K]; ring
      _ = K * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1t_pos]; norm_num
  have hint_rpow : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (3 / 2 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  have hInt : MeasureTheory.Integrable
      (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
        ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    (hint_rpow.const_mul K).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hInt, ?_⟩
  have hT1 : Filter.Tendsto
      (fun T : ℝ ↦
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in (-T)..T,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
              ((σ : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop
      (nhds ((1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
          ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    tendsto_const_nhds.mul
      (MeasureTheory.intervalIntegral_tendsto_integral hInt
        Filter.tendsto_neg_atTop_atBot Filter.tendsto_id)
  have hT2 := tendsto_intervalIntegral_smoothedPerron_of_rh hRH hy hσ1 hσ2
  exact (tendsto_nhds_unique hT2 hT1)

section Helpers2

private lemma exp_cpow_vertical_split_aux (v σ t : ℝ) :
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

private lemma list_filter_map_sum_aux {α β : Type*} [AddCommMonoid β]
    (L : List α) (q : α → Bool) (f : α → β) :
    ((L.filter q).map f).sum = (L.map (fun x ↦ if q x then f x else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hqa : q a <;> simp [hqa, ih]

private lemma list_filter_partition_map_sum_aux {α : Type*}
    (L : List α) (p q : α → Bool) (f : α → ℂ) :
    ((L.filter q).map f).sum =
      (((L.filter p).filter q).map f).sum +
        (((L.filter (fun x ↦ !p x)).filter q).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hpa : p a <;> cases hqa : q a <;> simp [hpa, hqa, ih] <;> ring

private lemma setIntegral_list_map_sum {α : Type*} (L : List α) (S : Set ℝ) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ L, MeasureTheory.IntegrableOn (f a) S) :
    (∫ t : ℝ in S, (L.map (fun a ↦ f a t)).sum) =
      (L.map (fun a ↦ ∫ t : ℝ in S, f a t)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : MeasureTheory.IntegrableOn (f a) S := hf a List.mem_cons_self
    have hL : MeasureTheory.IntegrableOn (fun t ↦ (L.map (fun b ↦ f b t)).sum) S := by
      have hfL : ∀ b ∈ L, MeasureTheory.IntegrableOn (f b) S :=
        fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
      clear ih ha hf
      induction L with
      | nil => simp
      | cons b L' ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact (hfL b (by simp)).add (ih' fun c hc ↦ hfL c (by simp [hc]))
    simp only [List.map_cons, List.sum_cons]
    rw [MeasureTheory.integral_add ha hL, ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)]

private lemma differentiableOn_symSecondDiffKernel {η : ℝ} (hη : 0 < η) :
    DifferentiableOn ℂ (symSecondDiffKernel η) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz_re : (0 : ℝ) < z.re := hz
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hz_re; linarith
  have hz1_ne : z + 1 ≠ 0 := by
    intro h0
    have hre : (z + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  have hden_ne : z * (z + 1) ≠ 0 := mul_ne_zero hz_ne hz1_ne
  have h1η_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hcp1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((1 + η : ℝ) : ℂ) ^ (2 * (w + 1))) z :=
    ((differentiableAt_id.add_const 1).const_mul 2).const_cpow (Or.inl h1η_ne)
  have hcp2 : DifferentiableAt ℂ (fun w : ℂ ↦ ((1 + η : ℝ) : ℂ) ^ (w + 1)) z :=
    (differentiableAt_id.add_const 1).const_cpow (Or.inl h1η_ne)
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦
      ((1 + η : ℝ) : ℂ) ^ (2 * (w + 1)) -
        ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (w + 1) + ((1 + η : ℝ) : ℂ)) z :=
    (hcp1.sub (hcp2.const_mul _)).add (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ w * (w + 1)) z :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  exact (hnum.div hden hden_ne).differentiableWithinAt

private lemma integral_Ioi_log_div_sq {M : ℝ} (hM : 2 ≤ M) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log t / t ^ 2) (Set.Ioi M) ∧
      (∫ t : ℝ in Set.Ioi M, Real.log t / t ^ 2) = (Real.log M + 1) / M := by
  let F : ℝ → ℝ := fun t ↦ -(Real.log t + 1) / t
  have hderiv : ∀ t ∈ Set.Ici M, HasDerivAt F (Real.log t / t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [show M ≤ t from ht]
    have hlog := Real.hasDerivAt_log ht_pos.ne'
    have hnum : HasDerivAt (fun u ↦ -(Real.log u + 1)) (-(t⁻¹)) t :=
      (hlog.add_const 1).neg
    have hden : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    refine (hnum.div hden ht_pos.ne').congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  have hnonneg : ∀ t ∈ Set.Ioi M, 0 ≤ Real.log t / t ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [show M < t from ht]
    exact div_nonneg (Real.log_nonneg ht1) (sq_nonneg t)
  have htendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ t : ℝ in Filter.atTop, ‖F t‖ ≤ 3 * t ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hlog_sqrt : Real.log t ≤ 2 * Real.sqrt t := by
        have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
          rw [Real.log_sqrt ht_pos.le]; ring
        have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
        linarith
      have h1_sqrt : 1 ≤ Real.sqrt t := by
        rw [Real.one_le_sqrt]; linarith
      have hnum_le : Real.log t + 1 ≤ 3 * Real.sqrt t := by linarith
      have hnum_nn : 0 ≤ Real.log t + 1 := by positivity
      dsimp [F]
      rw [abs_div, abs_neg, abs_of_nonneg hnum_nn, abs_of_pos ht_pos]
      have hsqrt_div : Real.sqrt t / t = t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
        norm_num
      calc (Real.log t + 1) / t ≤ (3 * Real.sqrt t) / t := by gcongr
        _ = 3 * (Real.sqrt t / t) := by ring
        _ = 3 * t ^ (-(1 / 2 : ℝ)) := by rw [hsqrt_div]
    have hlim : Filter.Tendsto (fun t : ℝ ↦ 3 * t ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
      have h0 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      simpa using tendsto_const_nhds.mul h0
    exact squeeze_zero_norm' hbound hlim
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  dsimp [F]
  ring

private lemma integral_Ioi_log_sq_div_pow_four_aux {M : ℝ} (hM : 2 ≤ M) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ 4) (Set.Ioi M) ∧
      (∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4) =
        (9 * (Real.log M) ^ 2 + 6 * Real.log M + 2) / (27 * M ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ -(9 * (Real.log t) ^ 2 + 6 * Real.log t + 2) / (27 * t ^ 3)
  have hderiv : ∀ t ∈ Set.Ici M, HasDerivAt F ((Real.log t) ^ 2 / t ^ 4) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [show M ≤ t from ht]
    have hlog := Real.hasDerivAt_log ht_pos.ne'
    have hnum : HasDerivAt (fun u ↦ -(9 * (Real.log u) ^ 2 + 6 * Real.log u + 2))
        (-(9 * (2 * (Real.log t) ^ 1 * t⁻¹) + 6 * t⁻¹)) t :=
      ((((hlog.pow 2).const_mul 9).add (hlog.const_mul 6)).add_const 2).neg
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
          rw [Real.log_sqrt ht_pos.le]; ring
        have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
        linarith
      have hlog_sq : (Real.log t) ^ 2 ≤ 4 * t := by
        calc (Real.log t) ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := by gcongr
          _ = 4 * (Real.sqrt t) ^ 2 := by ring
          _ = 4 * t := by rw [Real.sq_sqrt ht_pos.le]
      have hsqrt_le : Real.sqrt t ≤ t := by
        rw [Real.sqrt_le_left ht_pos.le]; nlinarith
      have hlog_le : Real.log t ≤ 2 * t := by linarith
      have hnum_le : 9 * (Real.log t) ^ 2 + 6 * Real.log t + 2 ≤ 50 * t := by linarith
      have hnum_nn : 0 ≤ 9 * (Real.log t) ^ 2 + 6 * Real.log t + 2 := by positivity
      dsimp [F]
      rw [abs_div, abs_neg, abs_of_nonneg hnum_nn,
        abs_of_pos (by positivity : 0 < 27 * t ^ 3)]
      calc (9 * (Real.log t) ^ 2 + 6 * Real.log t + 2) / (27 * t ^ 3)
          ≤ (50 * t) / (27 * t ^ 3) := by gcongr
        _ = (50 / 27 : ℝ) * (t ^ 2)⁻¹ := by field_simp [ht_pos.ne']
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (50 / 27 : ℝ) * (t ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num))
      simpa using tendsto_const_nhds.mul h0
    exact squeeze_zero_norm' hbound hlim
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  dsimp [F]
  ring

private lemma sum_inv_sq_le_aux {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have hmain :
      ∑ j ∈ Finset.Ico (K + 1) (N + 1), (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / (N : ℝ) := by
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ N hKN ih =>
      rw [Finset.sum_Ico_succ_top (by omega : K + 1 ≤ N + 1)]
      have hN1_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hN2_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hN1_pos.ne' hN2_pos.ne', one_mul, mul_one,
          add_sub_cancel_left, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast at hstep ⊢
      linarith
  have hN_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

private lemma one_add_abs_ge_half_of_floor_aux {k : ℤ} {γ : ℝ}
    (hk1 : (k : ℝ) ≤ γ) (hk2 : γ < (k : ℝ) + 1) :
    (1 + |(k : ℝ)|) / 2 ≤ 1 + |γ| := by
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonneg hk_nonneg, abs_of_nonneg (by linarith)]
    linarith
  · have hk_neg : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hγ_neg : γ < 0 := by linarith
    rw [abs_of_nonpos (by linarith : (k : ℝ) ≤ 0), abs_of_neg hγ_neg]
    linarith

private lemma L_length_le_of_decomp {L : List ℂ} {T C₀ : ℝ} (_hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    (L.length : ℝ) ≤
      (2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) := by
  let N : ℕ := Nat.ceil T + 2
  have hsum_len : L.length ≤
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length := by
    have hswap :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length =
          (L.map (fun ρ ↦
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)).sum := by
      have h1 : ∀ k : ℤ,
          (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length =
            (L.map (fun ρ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)).sum := by
        intro k
        clear hL_mem hL_cnt
        induction L with
        | nil => simp
        | cons ρ L' ih =>
          simp only [List.filter_cons, Bool.decide_and, List.map_cons, List.sum_cons]
          simp only [Bool.decide_and] at ih
          by_cases hk : (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1
          · simp [hk, ih, add_comm]
          · simp [hk, ih]
      simp_rw [h1]
      clear h1 hL_mem hL_cnt
      induction L with
      | nil => simp
      | cons ρ L' ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [hswap]
    clear hswap
    have hterm : ∀ ρ ∈ L,
        1 ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0 := by
      intro ρ hρ
      have hρ_im := (hL_mem ρ hρ).2
      let k₀ : ℤ := ⌊ρ.im⌋
      have hk₀_mem : k₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [Finset.mem_Icc]
        have hT_le_N : T + 2 ≤ (N : ℝ) := by
          have := Nat.le_ceil T
          dsimp [N]; push_cast; linarith
        have h1 : -(N : ℝ) ≤ ρ.im := by linarith [(abs_le.mp hρ_im).1]
        have h2 : ρ.im ≤ (N : ℝ) := by linarith [(abs_le.mp hρ_im).2]
        exact ⟨Int.le_floor.mpr (by exact_mod_cast h1),
          Int.cast_le.mp ((Int.floor_le ρ.im).trans h2)⟩
      have hk₀_cond : (k₀ : ℝ) ≤ ρ.im ∧ ρ.im < (k₀ : ℝ) + 1 :=
        ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      have hsingle := Finset.single_le_sum
        (f := fun k : ℤ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hk₀_mem
      simpa [hk₀_cond] using hsingle
    clear hL_mem hL_cnt
    revert hterm
    induction L with
    | nil => intro _; simp
    | cons ρ L' ih =>
      intro hterm
      simp only [List.map_cons, List.sum_cons, List.length_cons, add_comm _ 1]
      exact add_le_add (hterm ρ (by simp)) (ih fun r hr ↦ hterm r (by simp [hr]))
  have hcast : (L.length : ℝ) ≤
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C₀ * Real.log (5 + |(k : ℝ)|) := by
    have h1 : (L.length : ℝ) ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) := by
      exact_mod_cast hsum_len
    exact h1.trans (Finset.sum_le_sum fun k _ ↦ hL_cnt k)
  have hterm_max : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      C₀ * Real.log (5 + |(k : ℝ)|) ≤ C₀ * Real.log (5 + (N : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_abs : |(k : ℝ)| ≤ (N : ℝ) := by
      rw [abs_le]; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC₀.le
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  calc (L.length : ℝ)
      ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C₀ * Real.log (5 + (N : ℝ)) :=
          hcast.trans (Finset.sum_le_sum hterm_max)
    _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * (C₀ * Real.log (5 + (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (N : ℝ) + 1) * C₀ * Real.log (5 + (N : ℝ)) := by
          rw [hcard]; push_cast; ring

private lemma g_smooth_L2_bound {X η C_sm : ℝ} {g_sm : ℝ → ℂ}
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hC_sm : 0 < C_sm)
    (hg_sm_bnd : ∀ t : ℝ,
      ‖g_sm t‖ ≤ C_sm * Real.log (8 + |t|) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2))
    (hg_sm2 : MeasureTheory.Integrable (fun t : ℝ ↦ ‖g_sm t‖ ^ 2)) :
    (∫ t : ℝ, ‖g_sm t‖ ^ 2) ≤
      (2097152 + 12800000000) * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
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
  let M₀ : ℝ := 1 / η
  have hM₀_ge2 : 2 ≤ M₀ := by
    dsimp [M₀]; rw [le_div_iff₀ hη_pos]; linarith
  have hM₀_leX : M₀ ≤ X := by
    dsimp [M₀]; rw [div_le_iff₀ hη_pos]
    have h1 := mul_le_mul_of_nonneg_right hη1 hX_pos.le
    rw [one_div_mul_cancel hX_pos.ne'] at h1
    linarith
  have hsplit : (∫ t : ℝ, ‖g_sm t‖ ^ 2) =
      (∫ t : ℝ in Set.Icc (-M₀) M₀, ‖g_sm t‖ ^ 2) +
        (∫ t : ℝ in (Set.Icc (-M₀) M₀)ᶜ, ‖g_sm t‖ ^ 2) :=
    (MeasureTheory.integral_add_compl measurableSet_Icc hg_sm2).symm
  have h_low_piece :
      (∫ t : ℝ in Set.Icc (-M₀) M₀, ‖g_sm t‖ ^ 2) ≤
        2097152 * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    have hpw : ∀ t ∈ Set.Icc (-M₀) M₀,
        ‖g_sm t‖ ^ 2 ≤ 1048576 * C_sm ^ 2 * η ^ 4 * (Real.log X) ^ 2 := by
      intro t ht
      have ht_abs : |t| ≤ M₀ := abs_le.mpr ht
      have h8t_le : 8 + |t| ≤ X ^ 2 := by nlinarith
      have hlog_bnd : Real.log (8 + |t|) ≤ 2 * Real.log X := by
        calc Real.log (8 + |t|) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h8t_le
          _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      have hlog8_nn : 0 ≤ Real.log (8 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have hg_t : ‖g_sm t‖ ≤ 1024 * C_sm * η ^ 2 * Real.log X := by
        calc ‖g_sm t‖ ≤ C_sm * Real.log (8 + |t|) * (512 * η ^ 2) :=
              (hg_sm_bnd t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
          _ ≤ C_sm * (2 * Real.log X) * (512 * η ^ 2) := by gcongr
          _ = 1024 * C_sm * η ^ 2 * Real.log X := by ring
      calc ‖g_sm t‖ ^ 2 ≤ (1024 * C_sm * η ^ 2 * Real.log X) ^ 2 := by gcongr
        _ = 1048576 * C_sm ^ 2 * η ^ 4 * (Real.log X) ^ 2 := by ring
    have hvol : (MeasureTheory.volume.real (Set.Icc (-M₀) M₀)) = 2 * M₀ := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    have hconst_int :
        MeasureTheory.IntegrableOn (fun _ : ℝ ↦ 1048576 * C_sm ^ 2 * η ^ 4 * (Real.log X) ^ 2)
          (Set.Icc (-M₀) M₀) :=
      MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc (∫ t : ℝ in Set.Icc (-M₀) M₀, ‖g_sm t‖ ^ 2)
        ≤ ∫ _t : ℝ in Set.Icc (-M₀) M₀, (1048576 * C_sm ^ 2 * η ^ 4 * (Real.log X) ^ 2) :=
          MeasureTheory.setIntegral_mono_on hg_sm2.integrableOn hconst_int measurableSet_Icc hpw
      _ = (MeasureTheory.volume.real (Set.Icc (-M₀) M₀)) *
            (1048576 * C_sm ^ 2 * η ^ 4 * (Real.log X) ^ 2) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = (2 / η) * (1048576 * C_sm ^ 2 * η ^ 4 * (Real.log X) ^ 2) := by
          rw [hvol]; dsimp [M₀]; ring
      _ = 2097152 * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
          field_simp [hη_pos.ne']; ring
  have hcompl_eq : (Set.Icc (-M₀) M₀)ᶜ = Set.Iio (-M₀) ∪ Set.Ioi M₀ := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases ht : -M₀ ≤ t
      · exact Or.inr (h ht)
      · exact Or.inl (not_le.mp ht)
    · rintro (h | h) ht
      · linarith
      · exact h
  have hdisj : Disjoint (Set.Iio (-M₀)) (Set.Ioi M₀) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_Iio] at ht1; rw [Set.mem_Ioi] at ht2; linarith
  have h_high_tail_bound : ∀ t : ℝ, M₀ < |t| →
      ‖g_sm t‖ ^ 2 ≤ 6400000000 * C_sm ^ 2 * ((Real.log |t|) ^ 2 / |t| ^ 4) := by
    intro t ht
    have ht_ge2 : 2 ≤ |t| := by linarith
    have ht_pos : 0 < |t| := by linarith
    have h8t_le : 8 + |t| ≤ |t| ^ 4 := by
      have hsq : 4 ≤ |t| ^ 2 := by nlinarith
      have hcu : 4 * |t| ≤ |t| ^ 3 := by nlinarith
      have h4 : 4 * |t| ^ 2 ≤ |t| ^ 4 := by nlinarith
      nlinarith
    have hlog_bnd : Real.log (8 + |t|) ≤ 4 * Real.log |t| := by
      calc Real.log (8 + |t|) ≤ Real.log (|t| ^ 4) := Real.log_le_log (by positivity) h8t_le
        _ = 4 * Real.log |t| := by rw [Real.log_pow]; norm_num
    have h1t_sq : |t| ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith
    have hmin_bnd : min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) ≤ 20000 / |t| ^ 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht_pos) h1t_sq)
    have hlog8_nn : 0 ≤ Real.log (8 + |t|) := Real.log_nonneg (by linarith)
    have hlogt_nn : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
    have hg_t : ‖g_sm t‖ ≤ 80000 * C_sm * (Real.log |t| / |t| ^ 2) := by
      calc ‖g_sm t‖
          ≤ C_sm * Real.log (8 + |t|) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := hg_sm_bnd t
        _ ≤ C_sm * (4 * Real.log |t|) * (20000 / |t| ^ 2) := by
            gcongr
        _ = 80000 * C_sm * (Real.log |t| / |t| ^ 2) := by ring
    calc ‖g_sm t‖ ^ 2 ≤ (80000 * C_sm * (Real.log |t| / |t| ^ 2)) ^ 2 := by gcongr
      _ = 6400000000 * C_sm ^ 2 * ((Real.log |t|) ^ 2 / |t| ^ 4) := by ring
  obtain ⟨hIoi_int, hIoi_val⟩ := integral_Ioi_log_sq_div_pow_four_aux hM₀_ge2
  have hIoi_le :
      (∫ t : ℝ in Set.Ioi M₀, (Real.log t) ^ 2 / t ^ 4) ≤ (Real.log X) ^ 2 * η ^ 3 := by
    rw [hIoi_val]
    have hlogM_nn : 0 ≤ Real.log M₀ := Real.log_nonneg (by linarith)
    have hlogM_le : Real.log M₀ ≤ Real.log X := Real.log_le_log (by linarith) hM₀_leX
    have hlogM_sq : (Real.log M₀) ^ 2 ≤ (Real.log X) ^ 2 := by gcongr
    have hlogM_le_sq : Real.log M₀ ≤ (Real.log X) ^ 2 := by
      calc Real.log M₀ ≤ Real.log X := hlogM_le
        _ = Real.log X * 1 := (mul_one _).symm
        _ ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_left (by linarith) hlogX_pos.le
        _ = (Real.log X) ^ 2 := (sq _).symm
    have hlogX_ge1 : (1 : ℝ) ≤ (Real.log X) ^ 2 := by nlinarith
    have hnum_le : 9 * (Real.log M₀) ^ 2 + 6 * Real.log M₀ + 2 ≤ 27 * (Real.log X) ^ 2 := by
      linarith
    have hM3_pos : 0 < 27 * M₀ ^ 3 := by positivity
    calc (9 * (Real.log M₀) ^ 2 + 6 * Real.log M₀ + 2) / (27 * M₀ ^ 3)
        ≤ (27 * (Real.log X) ^ 2) / (27 * M₀ ^ 3) := by gcongr
      _ = (Real.log X) ^ 2 * (M₀⁻¹) ^ 3 := by
          rw [mul_div_mul_left _ _ (by norm_num : (27 : ℝ) ≠ 0), div_eq_mul_inv, inv_pow]
      _ = (Real.log X) ^ 2 * η ^ 3 := by dsimp [M₀]; rw [one_div, inv_inv]
  have h_Ioi_piece :
      (∫ t : ℝ in Set.Ioi M₀, ‖g_sm t‖ ^ 2) ≤ 6400000000 * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    have hpw : ∀ t ∈ Set.Ioi M₀,
        ‖g_sm t‖ ^ 2 ≤ 6400000000 * C_sm ^ 2 * ((Real.log t) ^ 2 / t ^ 4) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have ht_abs : |t| = t := abs_of_pos (by linarith)
      have h1 := h_high_tail_bound t (by rwa [ht_abs])
      rwa [ht_abs] at h1
    calc (∫ t : ℝ in Set.Ioi M₀, ‖g_sm t‖ ^ 2)
        ≤ ∫ t : ℝ in Set.Ioi M₀, 6400000000 * C_sm ^ 2 * ((Real.log t) ^ 2 / t ^ 4) :=
          MeasureTheory.setIntegral_mono_on hg_sm2.integrableOn (hIoi_int.const_mul _)
            measurableSet_Ioi hpw
      _ = 6400000000 * C_sm ^ 2 * ∫ t : ℝ in Set.Ioi M₀, (Real.log t) ^ 2 / t ^ 4 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ 6400000000 * C_sm ^ 2 * ((Real.log X) ^ 2 * η ^ 3) := by gcongr
      _ = 6400000000 * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by ring
  have h_Iio_piece :
      (∫ t : ℝ in Set.Iio (-M₀), ‖g_sm t‖ ^ 2) ≤ 6400000000 * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    have himg_neg : Neg.neg '' Set.Ioi M₀ = Set.Iio (-M₀) := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      constructor
      · rintro ⟨u, hu, rfl⟩; linarith
      · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
    have hcov_neg :
        (∫ t : ℝ in Set.Iio (-M₀), ‖g_sm t‖ ^ 2) = ∫ t : ℝ in Set.Ioi M₀, ‖g_sm (-t)‖ ^ 2 := by
      rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have hpw : ∀ t ∈ Set.Ioi M₀,
        ‖g_sm (-t)‖ ^ 2 ≤ 6400000000 * C_sm ^ 2 * ((Real.log t) ^ 2 / t ^ 4) := by
      intro t ht
      rw [Set.mem_Ioi] at ht
      have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (by linarith)]
      have h1 := h_high_tail_bound (-t) (by rwa [ht_abs])
      rwa [ht_abs] at h1
    have hg_neg_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖g_sm (-t)‖ ^ 2) (Set.Ioi M₀) :=
      (hg_sm2.comp_neg).integrableOn
    rw [hcov_neg]
    calc (∫ t : ℝ in Set.Ioi M₀, ‖g_sm (-t)‖ ^ 2)
        ≤ ∫ t : ℝ in Set.Ioi M₀, 6400000000 * C_sm ^ 2 * ((Real.log t) ^ 2 / t ^ 4) :=
          MeasureTheory.setIntegral_mono_on hg_neg_int (hIoi_int.const_mul _)
            measurableSet_Ioi hpw
      _ = 6400000000 * C_sm ^ 2 * ∫ t : ℝ in Set.Ioi M₀, (Real.log t) ^ 2 / t ^ 4 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ 6400000000 * C_sm ^ 2 * ((Real.log X) ^ 2 * η ^ 3) := by gcongr
      _ = 6400000000 * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by ring
  have h_high_piece :
      (∫ t : ℝ in (Set.Icc (-M₀) M₀)ᶜ, ‖g_sm t‖ ^ 2) ≤
        12800000000 * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hg_sm2.integrableOn hg_sm2.integrableOn]
    linarith
  rw [hsplit]
  linarith

private lemma pole_bucket_each_aux {η C₀ : ℝ} {L_int : List ℂ}
    (hη_pos : 0 < η) (hη2 : η ≤ 1 / 2) (_hC₀ : 0 < C₀)
    (hL_int_re : ∀ ρ ∈ L_int, ρ.re = 1 / 2)
    (hL_int_cnt : ∀ k : ℤ,
      ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|))
    (m : ℤ) :
    ((L_int.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map
      (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum ^ 2 ≤
      C₀ ^ 2 * (Real.log (5 + |(m : ℝ)|)) ^ 2 *
        min (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4) := by
  set Bm := L_int.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)
  let Mm : ℝ := min (16 * η ^ 2) (640 / (1 + |(m : ℝ)|) ^ 2)
  have hMm_nn : 0 ≤ Mm := le_min (by positivity) (by positivity)
  have hBm_each : ∀ ρ ∈ Bm, ‖symSecondDiffKernel η ρ‖ ≤ Mm := by
    intro ρ hρ
    have hmem := List.mem_filter.mp hρ
    have hρ_re : ρ.re = 1 / 2 := hL_int_re ρ hmem.1
    have hm_cond : (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1 := of_decide_eq_true hmem.2
    have hker := norm_symSecondDiffKernel_le_min hη_pos hη2 (by rw [hρ_re]) (by rw [hρ_re]; norm_num)
    refine le_min (hker.trans (min_le_left _ _)) ?_
    have hker2 := hker.trans (min_le_right _ _)
    have hρ_sq_ge : (1 + |ρ.im|) ^ 2 ≤ 8 * ‖ρ‖ ^ 2 := by
      have hnorm_sq : ‖ρ‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + ρ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hρ_re]; ring
      have h2 : 2 * |ρ.im| ≤ 1 + ρ.im ^ 2 := by
        have hsq : |ρ.im| ^ 2 = ρ.im ^ 2 := sq_abs ρ.im
        nlinarith [sq_nonneg (|ρ.im| - 1)]
      have h3 : (1 + |ρ.im|) ^ 2 = 1 + 2 * |ρ.im| + |ρ.im| ^ 2 := by ring
      rw [sq_abs] at h3
      rw [hnorm_sq]
      nlinarith
    have hρ_pos : 0 < ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hρ_re]; nlinarith [sq_nonneg ρ.im]
    have h1ρ_pos : 0 < 1 + |ρ.im| := by positivity
    have hm_pos : 0 < 1 + |(m : ℝ)| := by positivity
    have hden := one_add_abs_ge_half_of_floor_aux hm_cond.1 hm_cond.2
    have hsq : ((1 + |(m : ℝ)|) / 2) ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by nlinarith
    calc ‖symSecondDiffKernel η ρ‖
        ≤ 20 / ‖ρ‖ ^ 2 := hker2
      _ ≤ 160 / (1 + |ρ.im|) ^ 2 := by
          rw [div_le_div_iff₀ hρ_pos (by positivity)]
          linarith [hρ_sq_ge]
      _ ≤ 160 / ((1 + |(m : ℝ)|) / 2) ^ 2 := by gcongr
      _ = 640 / (1 + |(m : ℝ)|) ^ 2 := by field_simp [hm_pos.ne']; ring
  have hsum_le : (Bm.map (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum ≤ (Bm.length : ℝ) * Mm := by
    clear hL_int_re hL_int_cnt
    revert hBm_each
    induction Bm with
    | nil => intro _; simp
    | cons ρ B' ih =>
      intro hBm_each
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      linarith [hBm_each ρ (by simp), ih (fun r hr ↦ hBm_each r (by simp [hr]))]
  have hlen_le : (Bm.length : ℝ) ≤ C₀ * Real.log (5 + |(m : ℝ)|) := hL_int_cnt m
  have hsum_nn : 0 ≤ (Bm.map (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum :=
    List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; obtain ⟨ρ, _, rfl⟩ := hx; exact norm_nonneg _)
  have hsq_le :
      (Bm.map (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum ^ 2 ≤
        (C₀ * Real.log (5 + |(m : ℝ)|) * Mm) ^ 2 := by
    have h1 : (Bm.map (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum ≤
        C₀ * Real.log (5 + |(m : ℝ)|) * Mm :=
      hsum_le.trans (mul_le_mul_of_nonneg_right hlen_le hMm_nn)
    exact pow_le_pow_left₀ hsum_nn h1 2
  have hdiv_sq : (640 / (1 + |(m : ℝ)|) ^ 2) ^ 2 = 409600 / (1 + |(m : ℝ)|) ^ 4 := by
    rw [div_pow, ← pow_mul]; norm_num
  have hMm_sq : Mm ^ 2 = min (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4) := by
    dsimp [Mm]
    rcases le_total (16 * η ^ 2) (640 / (1 + |(m : ℝ)|) ^ 2) with h | h
    · rw [min_eq_left h, min_eq_left]
      · ring
      · have h1 : (16 * η ^ 2) ^ 2 ≤ (640 / (1 + |(m : ℝ)|) ^ 2) ^ 2 := by gcongr
        calc 256 * η ^ 4 = (16 * η ^ 2) ^ 2 := by ring
          _ ≤ (640 / (1 + |(m : ℝ)|) ^ 2) ^ 2 := h1
          _ = 409600 / (1 + |(m : ℝ)|) ^ 4 := hdiv_sq
    · rw [min_eq_right h, min_eq_right]
      · exact hdiv_sq
      · have h1 : (640 / (1 + |(m : ℝ)|) ^ 2) ^ 2 ≤ (16 * η ^ 2) ^ 2 := by gcongr
        calc 409600 / (1 + |(m : ℝ)|) ^ 4 = (640 / (1 + |(m : ℝ)|) ^ 2) ^ 2 := hdiv_sq.symm
          _ ≤ (16 * η ^ 2) ^ 2 := h1
          _ = 256 * η ^ 4 := by ring
  calc (Bm.map (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum ^ 2
      ≤ (C₀ * Real.log (5 + |(m : ℝ)|) * Mm) ^ 2 := hsq_le
    _ = C₀ ^ 2 * (Real.log (5 + |(m : ℝ)|)) ^ 2 * Mm ^ 2 := by ring
    _ = C₀ ^ 2 * (Real.log (5 + |(m : ℝ)|)) ^ 2 *
          min (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4) := by rw [hMm_sq]

private lemma pole_term_large_aux {X η C₀ M₀ : ℝ} {m : ℤ}
    (_hC₀ : 0 < C₀) (hM₀ : 2 ≤ M₀) (hM₀_lt_m : M₀ < |(m : ℝ)|)
    (hlog_5M₀ : Real.log (5 + M₀) ≤ 2 * Real.log X)
    (hlogX_ge1 : 1 ≤ (Real.log X) ^ 2) :
    C₀ ^ 2 * (Real.log (5 + |(m : ℝ)|)) ^ 2 *
        min (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4) ≤
      (409600 * C₀ ^ 2 * 16 * (Real.log X) ^ 2 / M₀ ^ 2) * (1 / |(m : ℝ)| ^ 2) := by
  have hm_pos : 0 < |(m : ℝ)| := by linarith
  have hM₀_pos : 0 < M₀ := by linarith
  have hratio : (5 + |(m : ℝ)|) / (5 + M₀) ≤ |(m : ℝ)| / M₀ := by
    rw [div_le_div_iff₀ (by positivity) hM₀_pos]
    nlinarith
  have hlog_m : Real.log (5 + |(m : ℝ)|) ≤
      Real.log (5 + M₀) + 2 * Real.sqrt (|(m : ℝ)| / M₀) := by
    have h1 : Real.log (5 + |(m : ℝ)|) =
        Real.log (5 + M₀) + Real.log ((5 + |(m : ℝ)|) / (5 + M₀)) := by
      rw [Real.log_div (by positivity) (by positivity)]; ring
    have h2 : Real.log ((5 + |(m : ℝ)|) / (5 + M₀)) ≤ Real.log (|(m : ℝ)| / M₀) :=
      Real.log_le_log (by positivity) hratio
    have h3 : Real.log (|(m : ℝ)| / M₀) ≤ 2 * Real.sqrt (|(m : ℝ)| / M₀) := by
      have hs_pos : 0 < Real.sqrt (|(m : ℝ)| / M₀) :=
        Real.sqrt_pos.mpr (div_pos hm_pos hM₀_pos)
      have hsq : Real.sqrt (|(m : ℝ)| / M₀) ^ 2 = |(m : ℝ)| / M₀ :=
        Real.sq_sqrt (div_pos hm_pos hM₀_pos).le
      calc Real.log (|(m : ℝ)| / M₀) = Real.log (Real.sqrt (|(m : ℝ)| / M₀) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (|(m : ℝ)| / M₀)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt (|(m : ℝ)| / M₀) - 1) := by
            linarith [Real.log_le_sub_one_of_pos hs_pos]
        _ ≤ 2 * Real.sqrt (|(m : ℝ)| / M₀) := by linarith
    linarith
  have hlog_m_nn : 0 ≤ Real.log (5 + |(m : ℝ)|) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log (5 + |(m : ℝ)|)) ^ 2 ≤
      8 * (Real.log X) ^ 2 + 8 * (|(m : ℝ)| / M₀) := by
    have hsq1 : (Real.log (5 + |(m : ℝ)|)) ^ 2 ≤
        (Real.log (5 + M₀) + 2 * Real.sqrt (|(m : ℝ)| / M₀)) ^ 2 := by gcongr
    have hsq2 : (Real.log (5 + M₀) + 2 * Real.sqrt (|(m : ℝ)| / M₀)) ^ 2 ≤
        2 * (Real.log (5 + M₀)) ^ 2 + 2 * (2 * Real.sqrt (|(m : ℝ)| / M₀)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (5 + M₀) - 2 * Real.sqrt (|(m : ℝ)| / M₀))]
    have hsqrt_sq : (2 * Real.sqrt (|(m : ℝ)| / M₀)) ^ 2 = 4 * (|(m : ℝ)| / M₀) := by
      rw [mul_pow, Real.sq_sqrt (div_pos hm_pos hM₀_pos).le]; ring
    have hlog5_nn : 0 ≤ Real.log (5 + M₀) := Real.log_nonneg (by linarith)
    have hlog5_sq : (Real.log (5 + M₀)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
      calc (Real.log (5 + M₀)) ^ 2 ≤ (2 * Real.log X) ^ 2 := by gcongr
        _ = 4 * (Real.log X) ^ 2 := by ring
    linarith
  have hden_le : |(m : ℝ)| ^ 4 ≤ (1 + |(m : ℝ)|) ^ 4 := by
    have h1 : |(m : ℝ)| ≤ 1 + |(m : ℝ)| := by linarith
    exact pow_le_pow_left₀ hm_pos.le h1 4
  have hmin_le : min (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4) ≤
      409600 / |(m : ℝ)| ^ 4 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hm_pos 4) hden_le)
  have hm2_ge : M₀ ^ 2 ≤ |(m : ℝ)| ^ 2 := by
    exact pow_le_pow_left₀ hM₀_pos.le hM₀_lt_m.le 2
  have h1 : (8 * (Real.log X) ^ 2) / |(m : ℝ)| ^ 4 ≤
      8 * (Real.log X) ^ 2 / M₀ ^ 2 * (1 / |(m : ℝ)| ^ 2) := by
    rw [show 8 * (Real.log X) ^ 2 / M₀ ^ 2 * (1 / |(m : ℝ)| ^ 2) =
        8 * (Real.log X) ^ 2 / (M₀ ^ 2 * |(m : ℝ)| ^ 2) by ring]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc M₀ ^ 2 * |(m : ℝ)| ^ 2 ≤ |(m : ℝ)| ^ 2 * |(m : ℝ)| ^ 2 := by gcongr
      _ = |(m : ℝ)| ^ 4 := by ring
  have h2 : (8 * (|(m : ℝ)| / M₀)) / |(m : ℝ)| ^ 4 ≤
      8 * (Real.log X) ^ 2 / M₀ ^ 2 * (1 / |(m : ℝ)| ^ 2) := by
    have hm_cancel : (8 * (|(m : ℝ)| / M₀)) / |(m : ℝ)| ^ 4 =
        8 / (M₀ * |(m : ℝ)| * |(m : ℝ)| ^ 2) := by
      field_simp [hm_pos.ne', hM₀_pos.ne']
    rw [hm_cancel, show 8 * (Real.log X) ^ 2 / M₀ ^ 2 * (1 / |(m : ℝ)| ^ 2) =
        8 * (Real.log X) ^ 2 / (M₀ ^ 2 * |(m : ℝ)| ^ 2) by ring]
    have hmul : M₀ ^ 2 * |(m : ℝ)| ^ 2 ≤ M₀ * |(m : ℝ)| * |(m : ℝ)| ^ 2 :=
      mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hM₀_lt_m.le hM₀_pos.le) (sq_nonneg _)
    calc 8 / (M₀ * |(m : ℝ)| * |(m : ℝ)| ^ 2)
        ≤ 8 / (M₀ ^ 2 * |(m : ℝ)| ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
      _ ≤ 8 * (Real.log X) ^ 2 / (M₀ ^ 2 * |(m : ℝ)| ^ 2) := by
          gcongr; exact le_mul_of_one_le_right (by norm_num) hlogX_ge1
  have hterm_div :
      (8 * (Real.log X) ^ 2 + 8 * (|(m : ℝ)| / M₀)) / |(m : ℝ)| ^ 4 ≤
        16 * (Real.log X) ^ 2 / M₀ ^ 2 * (1 / |(m : ℝ)| ^ 2) := by
    calc (8 * (Real.log X) ^ 2 + 8 * (|(m : ℝ)| / M₀)) / |(m : ℝ)| ^ 4
        = (8 * (Real.log X) ^ 2) / |(m : ℝ)| ^ 4 + (8 * (|(m : ℝ)| / M₀)) / |(m : ℝ)| ^ 4 := by
          ring
      _ ≤ _ := add_le_add h1 h2
      _ = 16 * (Real.log X) ^ 2 / M₀ ^ 2 * (1 / |(m : ℝ)| ^ 2) := by ring
  calc C₀ ^ 2 * (Real.log (5 + |(m : ℝ)|)) ^ 2 *
          min (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4)
      ≤ C₀ ^ 2 * (8 * (Real.log X) ^ 2 + 8 * (|(m : ℝ)| / M₀)) *
          (409600 / |(m : ℝ)| ^ 4) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg _)) hmin_le
          (le_min (by positivity) (by positivity)) (by positivity)
    _ = 409600 * C₀ ^ 2 * ((8 * (Real.log X) ^ 2 + 8 * (|(m : ℝ)| / M₀)) / |(m : ℝ)| ^ 4) := by
        ring
    _ ≤ 409600 * C₀ ^ 2 * (16 * (Real.log X) ^ 2 / M₀ ^ 2 * (1 / |(m : ℝ)| ^ 2)) := by
        gcongr
    _ = (409600 * C₀ ^ 2 * 16 * (Real.log X) ^ 2 / M₀ ^ 2) * (1 / |(m : ℝ)| ^ 2) := by ring

private lemma pole_bucket_sum_bound {X η C₀ : ℝ} {M_nat : ℕ} {L_int : List ℂ}
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hC₀ : 0 < C₀) (hL_int_re : ∀ ρ ∈ L_int, ρ.re = 1 / 2)
    (hL_int_cnt : ∀ k : ℤ,
      ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    ∑ m ∈ Finset.Icc (-(M_nat : ℤ)) (M_nat : ℤ),
        ((L_int.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map
          (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum ^ 2 ≤
      (4096 + 13107200) * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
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
  let M₀ : ℝ := 1 / η
  have hM₀_ge2 : 2 ≤ M₀ := by
    dsimp [M₀]; rw [le_div_iff₀ hη_pos]; linarith
  have hM₀_leX : M₀ ≤ X := by
    dsimp [M₀]; rw [div_le_iff₀ hη_pos]
    have h1 := mul_le_mul_of_nonneg_right hη1 hX_pos.le
    rw [one_div_mul_cancel hX_pos.ne'] at h1
    linarith
  let K : ℕ := Nat.ceil M₀
  have hK_ge2 : 2 ≤ K := by
    have : (1 : ℝ) < M₀ := by linarith
    exact_mod_cast (Nat.lt_ceil.mpr this)
  have hK_pos : 1 ≤ K := by omega
  have hM₀_le_K : M₀ ≤ (K : ℝ) := Nat.le_ceil M₀
  have hK_lt_M₀1 : (K : ℝ) < M₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  let M_fin : ℕ := max M_nat K
  have hsub_M : Finset.Icc (-(M_nat : ℤ)) (M_nat : ℤ) ⊆
      Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    have hle : (M_nat : ℤ) ≤ (M_fin : ℤ) := by exact_mod_cast le_max_left M_nat K
    exact ⟨by omega, by omega⟩
  let term : ℤ → ℝ := fun m ↦
    C₀ ^ 2 * (Real.log (5 + |(m : ℝ)|)) ^ 2 *
      min (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4)
  have hterm_nn : ∀ m : ℤ, 0 ≤ term m := fun m ↦ by
    dsimp [term]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (le_min (by positivity) (by positivity))
  have hsum_enlarge :
      ∑ m ∈ Finset.Icc (-(M_nat : ℤ)) (M_nat : ℤ),
          ((L_int.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map
            (fun ρ ↦ ‖symSecondDiffKernel η ρ‖)).sum ^ 2 ≤
        ∑ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ), term m :=
    (Finset.sum_le_sum fun m _ ↦ pole_bucket_each_aux hη_pos hη2 hC₀ hL_int_re hL_int_cnt m).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_M fun m _ _ ↦ hterm_nn m)
  let S_small : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsub_small : S_small ⊆ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    have hle : (K : ℤ) ≤ (M_fin : ℤ) := by exact_mod_cast le_max_right M_nat K
    exact ⟨by omega, by omega⟩
  rw [← Finset.sum_sdiff hsub_small] at hsum_enlarge
  have hsmall_bound :
      ∑ m ∈ S_small, term m ≤ 4096 * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    let Ms : ℝ := 1024 * C₀ ^ 2 * η ^ 4 * (Real.log X) ^ 2
    have hMs_nn : 0 ≤ Ms := by positivity
    have hterm_small : ∀ m ∈ S_small, term m ≤ Ms := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_abs : |(m : ℝ)| ≤ (K : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
      have h5m_le : 5 + |(m : ℝ)| ≤ X ^ 2 := by nlinarith
      have hlog_m : Real.log (5 + |(m : ℝ)|) ≤ 2 * Real.log X := by
        calc Real.log (5 + |(m : ℝ)|) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h5m_le
          _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      have hlog_m_nn : 0 ≤ Real.log (5 + |(m : ℝ)|) := Real.log_nonneg (by linarith [abs_nonneg (m : ℝ)])
      have hlog_sq : (Real.log (5 + |(m : ℝ)|)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
        calc (Real.log (5 + |(m : ℝ)|)) ^ 2 ≤ (2 * Real.log X) ^ 2 := by gcongr
          _ = 4 * (Real.log X) ^ 2 := by ring
      have hmin := min_le_left (256 * η ^ 4) (409600 / (1 + |(m : ℝ)|) ^ 4)
      calc term m
          ≤ C₀ ^ 2 * (4 * (Real.log X) ^ 2) * (256 * η ^ 4) := by
            dsimp [term]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg _)) hmin
              (le_min (by positivity) (by positivity)) (by positivity)
        _ = Ms := by dsimp [Ms]; ring
    have hsum1 := (Finset.sum_le_sum hterm_small).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard : (S_small.card : ℝ) = 2 * (K : ℝ) + 1 := by
      have hc : S_small.card = 2 * K + 1 := by
        dsimp [S_small]; rw [Int.card_Icc]; omega
      rw [hc]; push_cast; ring
    have hcard_le : (S_small.card : ℝ) ≤ 4 * M₀ := by
      rw [hcard]; linarith
    calc ∑ m ∈ S_small, term m
        ≤ (S_small.card : ℝ) * Ms := hsum1
      _ ≤ (4 * M₀) * Ms := mul_le_mul_of_nonneg_right hcard_le hMs_nn
      _ = 4 * (1 / η) * (1024 * C₀ ^ 2 * η ^ 4 * (Real.log X) ^ 2) := rfl
      _ = 4096 * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by field_simp [hη_pos.ne']; ring
  have hlarge_bound :
      ∑ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, term m ≤
        13107200 * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    have hlog_5M₀ : Real.log (5 + M₀) ≤ 2 * Real.log X := by
      have h1 : 5 + M₀ ≤ X ^ 2 := by nlinarith
      calc Real.log (5 + M₀) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
    have hlogX_ge1 : (1 : ℝ) ≤ (Real.log X) ^ 2 := by nlinarith
    have hterm_large : ∀ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
        term m ≤ (409600 * C₀ ^ 2 * 16 * (Real.log X) ^ 2 / M₀ ^ 2) * (1 / |(m : ℝ)| ^ 2) := by
      intro m hm
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm
      have hm_gt : (K : ℝ) < |(m : ℝ)| := by
        have hnot : ¬ (-(K : ℤ) ≤ m ∧ m ≤ (K : ℤ)) := hm.2
        rcases le_or_gt 0 m with hm0 | hm0
        · have h1 : (K : ℤ) < m := by omega
          have h2 : (K : ℝ) < (m : ℝ) := by exact_mod_cast h1
          rwa [abs_of_nonneg (by exact_mod_cast hm0)]
        · have h1 : m < -(K : ℤ) := by omega
          have h2 : (m : ℝ) < -(K : ℝ) := by exact_mod_cast h1
          rw [abs_of_neg (by exact_mod_cast hm0)]
          linarith
      have hM₀_lt_m : M₀ < |(m : ℝ)| := lt_of_le_of_lt hM₀_le_K hm_gt
      exact pole_term_large_aux hC₀ hM₀_ge2 hM₀_lt_m hlog_5M₀ hlogX_ge1
    have hIco_map :
        Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small ⊆
          (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
            (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)) := by
      intro m hm
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hm
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_or_gt 0 m with hm0 | hm0
      · left; refine ⟨m.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · right; refine ⟨(-m).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have hK_le_M : K ≤ M_fin := le_max_right M_nat K
    have hsum_pos :
        ∑ m ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)),
            (1 : ℝ) / |(m : ℝ)| ^ 2 ≤ η := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast h)]
      have hcongr : ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (1 : ℝ) / |((j : ℤ) : ℝ)| ^ 2 =
          ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j)]
      rw [hcongr]
      exact (sum_inv_sq_le_aux hK_pos hK_le_M).trans
        (by rw [one_div]; exact (inv_anti₀ (by linarith) hM₀_le_K).trans_eq (by dsimp [M₀]; simp))
    have hsum_neg :
        ∑ m ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)),
            (1 : ℝ) / |(m : ℝ)| ^ 2 ≤ η := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast neg_inj.mp h)]
      have hcongr : ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (1 : ℝ) / |((-(j : ℤ) : ℤ) : ℝ)| ^ 2 =
          ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
      rw [hcongr]
      exact (sum_inv_sq_le_aux hK_pos hK_le_M).trans
        (by rw [one_div]; exact (inv_anti₀ (by linarith) hM₀_le_K).trans_eq (by dsimp [M₀]; simp))
    have hsum_inv :
        ∑ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, (1 : ℝ) / |(m : ℝ)| ^ 2 ≤ 2 * η := by
      let finv : ℤ → ℝ := fun m ↦ (1 : ℝ) / |(m : ℝ)| ^ 2
      have h1 : ∑ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, finv m ≤
          ∑ m ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
              (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), finv m :=
        Finset.sum_le_sum_of_subset_of_nonneg hIco_map fun m _ _ ↦ by dsimp [finv]; positivity
      have h2 :
          ∑ m ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
              (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), finv m ≤
            (∑ m ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), finv m) +
              (∑ m ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), finv m) := by
        have hui := Finset.sum_union_inter (f := finv)
          (s₁ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)))
          (s₂ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)))
        have hinter_nn : 0 ≤ ∑ m ∈
            (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∩
              (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)),
            finv m := Finset.sum_nonneg fun _ _ ↦ by dsimp [finv]; positivity
        linarith
      change ∑ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, finv m ≤ 2 * η
      linarith
    have hsum_all := (Finset.sum_le_sum hterm_large).trans_eq
      (Finset.mul_sum _ (fun m : ℤ ↦ (1 : ℝ) / |(m : ℝ)| ^ 2) _).symm
    have hcoef_nn : 0 ≤ 409600 * C₀ ^ 2 * 16 * (Real.log X) ^ 2 / M₀ ^ 2 := by positivity
    calc ∑ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, term m
        ≤ (409600 * C₀ ^ 2 * 16 * (Real.log X) ^ 2 / M₀ ^ 2) *
            ∑ m ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, (1 : ℝ) / |(m : ℝ)| ^ 2 :=
          hsum_all
      _ ≤ (409600 * C₀ ^ 2 * 16 * (Real.log X) ^ 2 / M₀ ^ 2) * (2 * η) :=
          mul_le_mul_of_nonneg_left hsum_inv hcoef_nn
      _ = 13107200 * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
          dsimp [M₀]; field_simp [hη_pos.ne']; ring
  linarith

private lemma add4_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma ite_abs_sub_le_eq_indicator (a : ℝ) (f : ℝ → ℂ) :
    (fun t : ℝ ↦ if |a - t| ≤ 9 / 8 then f t else 0) =
      (Set.Icc (a - 9 / 8) (a + 9 / 8)).indicator f := by
  ext t
  have hmem : t ∈ Set.Icc (a - 9 / 8) (a + 9 / 8) ↔ |a - t| ≤ 9 / 8 := by
    rw [Set.mem_Icc, abs_sub_comm, abs_le]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_cases ht : |a - t| ≤ 9 / 8
  · simp [ht, hmem.mpr ht]
  · simp [ht, mt hmem.mp ht]

private lemma integrableOn_list_map_sum {α : Type*} (L : List α) (S : Set ℝ) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ L, MeasureTheory.IntegrableOn (f a) S) :
    MeasureTheory.IntegrableOn (fun t ↦ (L.map (fun a ↦ f a t)).sum) S := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private lemma aestronglyMeasurable_list_map_sum {α : Type*} (L : List α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ L, MeasureTheory.AEStronglyMeasurable (f a) MeasureTheory.volume) :
    MeasureTheory.AEStronglyMeasurable (fun t ↦ (L.map (fun a ↦ f a t)).sum) MeasureTheory.volume := by
  induction L with
  | nil => simp; exact MeasureTheory.aestronglyMeasurable_const
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private lemma list_map_mul_right_sum {α : Type*} (L : List α) (f : α → ℂ) (c : ℂ) :
    (L.map (fun a ↦ f a * c)).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, add_mul]

private lemma tail_piece_L2_bound {C X η : ℝ}
    (hC : 0 < C) (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hlogDeriv : ∀ σ' t : ℝ, 1 / 2 < σ' → σ' ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (σ' - 1 / 2)⁻¹ * Real.log (7 + |t|))
    (hg1 : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
          (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        symSecondDiffKernel η (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in (Set.Icc (-(X ^ 3)) (X ^ 3))ᶜ,
            ((-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              symSecondDiffKernel η (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) ∧
    (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in (Set.Icc (-(X ^ 3)) (X ^ 3))ᶜ,
            ((-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              symSecondDiffKernel η (((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ≤
      2 * (640 * C) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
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
      rw [inv_le_iff_one_le_mul₀ hlogX_pos]; linarith
    dsimp [σ]; linarith
  have hσ2 : σ ≤ 2 := by linarith
  let T : ℝ := X ^ 3
  have hT_ge2 : 2 ≤ T := by
    have hX2 : X ≤ X ^ 2 := by nlinarith
    have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
    dsimp [T]; linarith
  let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let g : ℝ → ℂ := fun t ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) * symSecondDiffKernel η (s t)
  change MeasureTheory.IntegrableOn (fun v : ℝ ↦
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) ∧
    (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ≤ _
  change MeasureTheory.Integrable g at hg1
  have hg_pw : ∀ t : ℝ, T < |t| →
      ‖g t‖ ≤ 80 * C * Real.log X * (Real.log |t| / |t| ^ 2) := by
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
    have hinv : (σ - 1 / 2)⁻¹ = Real.log X := by dsimp [σ]; simp
    have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ ≤
        C * Real.log X * (4 * Real.log |t|) := by
      rw [norm_neg]
      have h1 := hlogDeriv σ t hσ1 hσ2
      rw [hinv] at h1
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖
          ≤ C * Real.log X * Real.log (7 + |t|) := h1
        _ ≤ C * Real.log X * (4 * Real.log |t|) := by gcongr
    have hs_sq_ge : |t| ^ 2 ≤ ‖s t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [sq_abs]; nlinarith [sq_nonneg σ]
    have hker : ‖symSecondDiffKernel η (s t)‖ ≤ 20 / |t| ^ 2 :=
      ((norm_symSecondDiffKernel_le_min hη_pos hη2 (by simp [s, σ]; linarith)
        (by simp [s]; exact hσ_le_one)).trans (min_le_right _ _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht_pos) hs_sq_ge)
    have hlogt_nn : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
    dsimp [g]
    rw [norm_mul]
    calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ * ‖symSecondDiffKernel η (s t)‖
        ≤ (C * Real.log X * (4 * Real.log |t|)) * (20 / |t| ^ 2) :=
          mul_le_mul hld hker (norm_nonneg _) (by positivity)
      _ = 80 * C * Real.log X * (Real.log |t| / |t| ^ 2) := by ring
  obtain ⟨hIoi_int, hIoi_val⟩ := integral_Ioi_log_div_sq hT_ge2
  have hcompl_eq : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases ht : -T ≤ t
      · exact Or.inr (h ht)
      · exact Or.inl (not_le.mp ht)
    · rintro (h | h) ht
      · linarith
      · exact h
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro t ht1 ht2
    rw [Set.mem_Iio] at ht1; rw [Set.mem_Ioi] at ht2; linarith
  have hIoi_g : (∫ t : ℝ in Set.Ioi T, ‖g t‖) ≤ 80 * C * Real.log X * ((Real.log T + 1) / T) := by
    have hpw : ∀ t ∈ Set.Ioi T, ‖g t‖ ≤ 80 * C * Real.log X * (Real.log t / t ^ 2) := by
      intro t ht; rw [Set.mem_Ioi] at ht
      have htabs : |t| = t := abs_of_pos (by linarith)
      have h1 := hg_pw t (by rwa [htabs])
      rwa [htabs] at h1
    calc (∫ t : ℝ in Set.Ioi T, ‖g t‖)
        ≤ ∫ t : ℝ in Set.Ioi T, 80 * C * Real.log X * (Real.log t / t ^ 2) :=
          MeasureTheory.setIntegral_mono_on hg1.norm.integrableOn (hIoi_int.const_mul _)
            measurableSet_Ioi hpw
      _ = 80 * C * Real.log X * ∫ t : ℝ in Set.Ioi T, Real.log t / t ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ = 80 * C * Real.log X * ((Real.log T + 1) / T) := by rw [hIoi_val]
  have hIio_g : (∫ t : ℝ in Set.Iio (-T), ‖g t‖) ≤ 80 * C * Real.log X * ((Real.log T + 1) / T) := by
    have himg_neg : Neg.neg '' Set.Ioi T = Set.Iio (-T) := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      constructor
      · rintro ⟨u, hu, rfl⟩; linarith
      · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
    have hcov : (∫ t : ℝ in Set.Iio (-T), ‖g t‖) = ∫ t : ℝ in Set.Ioi T, ‖g (-t)‖ := by
      rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have hpw : ∀ t ∈ Set.Ioi T, ‖g (-t)‖ ≤ 80 * C * Real.log X * (Real.log t / t ^ 2) := by
      intro t ht; rw [Set.mem_Ioi] at ht
      have htabs : |-t| = t := by rw [abs_neg, abs_of_pos (by linarith)]
      have h1 := hg_pw (-t) (by rwa [htabs])
      rwa [htabs] at h1
    rw [hcov]
    calc (∫ t : ℝ in Set.Ioi T, ‖g (-t)‖)
        ≤ ∫ t : ℝ in Set.Ioi T, 80 * C * Real.log X * (Real.log t / t ^ 2) :=
          MeasureTheory.setIntegral_mono_on (hg1.norm.comp_neg).integrableOn (hIoi_int.const_mul _)
            measurableSet_Ioi hpw
      _ = 80 * C * Real.log X * ∫ t : ℝ in Set.Ioi T, Real.log t / t ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ = 80 * C * Real.log X * ((Real.log T + 1) / T) := by rw [hIoi_val]
  have hlogT_le : Real.log T + 1 ≤ 4 * Real.log X := by
    have hlogT : Real.log T = 3 * Real.log X := by
      dsimp [T]; rw [Real.log_pow]; norm_num
    linarith
  have htail_g : (∫ t : ℝ in (Set.Icc (-T) T)ᶜ, ‖g t‖) ≤ 640 * C * (Real.log X) ^ 2 / X ^ 3 := by
    rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hg1.norm.integrableOn hg1.norm.integrableOn]
    have h1 : (∫ t : ℝ in Set.Iio (-T), ‖g t‖) + ∫ t : ℝ in Set.Ioi T, ‖g t‖ ≤
        160 * C * Real.log X * ((Real.log T + 1) / T) := by linarith
    have hT_pos : 0 < T := by positivity
    calc (∫ t : ℝ in Set.Iio (-T), ‖g t‖) + ∫ t : ℝ in Set.Ioi T, ‖g t‖
        ≤ 160 * C * Real.log X * ((Real.log T + 1) / T) := h1
      _ ≤ 160 * C * Real.log X * ((4 * Real.log X) / T) := by gcongr
      _ = 640 * C * (Real.log X) ^ 2 / X ^ 3 := by dsimp [T]; ring
  have hexp_norm : ∀ t v : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
    intro t v
    have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I (t * v)
  let Φ_tail : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hΦ_tail_cont : Continuous Φ_tail := by
    let g_tail : ℝ → ℂ := (Set.Icc (-T) T)ᶜ.indicator g
    have hg_tail_int : MeasureTheory.Integrable g_tail :=
      hg1.indicator measurableSet_Icc.compl
    have h_eq : (fun v : ℝ ↦ ∫ t : ℝ in (Set.Icc (-T) T)ᶜ,
          g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) =
        fun v : ℝ ↦ ∫ t : ℝ, g_tail t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) := by
      ext v
      rw [← MeasureTheory.integral_indicator measurableSet_Icc.compl]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp [g_tail]; by_cases ht : t ∈ (Set.Icc (-T) T)ᶜ <;> simp [ht]
    have hF_cont : Continuous (fun v : ℝ ↦
        ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
      rw [h_eq]
      refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖g_tail t‖) ?_ ?_
        hg_tail_int.norm ?_
      · intro v
        exact hg_tail_int.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
      · intro v
        refine Filter.Eventually.of_forall fun t ↦ ?_
        rw [norm_mul, hexp_norm t v, mul_one]
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    exact continuous_const.mul hF_cont
  have hpi_le : (1 : ℝ) / (2 * Real.pi) ≤ 1 := by
    have : 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hpw_tail : ∀ v : ℝ, ‖Φ_tail v‖ ^ 2 ≤ (640 * C) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    intro v
    have h1 : ‖Φ_tail v‖ ≤ 640 * C * (Real.log X) ^ 2 / X ^ 3 := by
      dsimp [Φ_tail]
      rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hint_norm :
          ‖∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ≤
            ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, ‖g t‖ := by
        calc ‖∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖
            ≤ ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, ‖g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ = ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, ‖g t‖ := by
              refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc.compl fun t _ ↦ ?_
              rw [norm_mul, hexp_norm t v, mul_one]
      calc (1 / (2 * Real.pi)) *
            ‖∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖
          ≤ 1 * ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, ‖g t‖ :=
            mul_le_mul hpi_le hint_norm (norm_nonneg _) (by positivity)
        _ = ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, ‖g t‖ := one_mul _
        _ ≤ 640 * C * (Real.log X) ^ 2 / X ^ 3 := htail_g
    have hsq1 : ‖Φ_tail v‖ ^ 2 ≤ (640 * C) ^ 2 * ((Real.log X) ^ 4 / X ^ 6) := by
      calc ‖Φ_tail v‖ ^ 2 ≤ (640 * C * (Real.log X) ^ 2 / X ^ 3) ^ 2 := by gcongr
        _ = (640 * C) ^ 2 * ((Real.log X) ^ 4 / X ^ 6) := by ring
    have hlog_le_X : Real.log X ≤ X := by
      linarith [Real.log_le_sub_one_of_pos hX_pos]
    have hlog2_le_X3 : (Real.log X) ^ 2 ≤ X ^ 3 := by
      have h1 : (Real.log X) ^ 2 ≤ X ^ 2 := by gcongr
      have h2 : X ^ 2 ≤ X ^ 3 := by nlinarith
      linarith
    have hX3_le_eta3 : 1 / X ^ 3 ≤ η ^ 3 := by
      have h1 : (1 / X) ^ 3 ≤ η ^ 3 := by gcongr
      simpa [div_pow] using h1
    have hratio : (Real.log X) ^ 4 / X ^ 6 ≤ η ^ 3 * (Real.log X) ^ 2 := by
      calc (Real.log X) ^ 4 / X ^ 6
          = ((Real.log X) ^ 2 / X ^ 3) * (1 / X ^ 3) * (Real.log X) ^ 2 := by ring
        _ ≤ 1 * η ^ 3 * (Real.log X) ^ 2 := by
            gcongr
            rw [div_le_one (by positivity)]
            exact hlog2_le_X3
        _ = η ^ 3 * (Real.log X) ^ 2 := by ring
    calc ‖Φ_tail v‖ ^ 2 ≤ (640 * C) ^ 2 * ((Real.log X) ^ 4 / X ^ 6) := hsq1
      _ ≤ (640 * C) ^ 2 * (η ^ 3 * (Real.log X) ^ 2) := by gcongr
      _ = (640 * C) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by ring
  have hconst_int :
      MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (640 * C) ^ 2 * η ^ 3 * (Real.log X) ^ 2)
        (Set.Icc (Real.log X) (Real.log X + 2)) :=
    MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hvol : MeasureTheory.volume.real (Set.Icc (Real.log X) (Real.log X + 2)) = 2 := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  refine ⟨(hΦ_tail_cont.norm.pow 2).integrableOn_Icc, ?_⟩
  calc (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_tail v‖ ^ 2)
      ≤ ∫ _v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
          (640 * C) ^ 2 * η ^ 3 * (Real.log X) ^ 2 :=
        MeasureTheory.setIntegral_mono_on (hΦ_tail_cont.norm.pow 2).integrableOn_Icc hconst_int
          measurableSet_Icc (fun v _ ↦ hpw_tail v)
    _ = MeasureTheory.volume.real (Set.Icc (Real.log X) (Real.log X + 2)) *
          ((640 * C) ^ 2 * η ^ 3 * (Real.log X) ^ 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ = 2 * (640 * C) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by rw [hvol]; ring

private lemma pole_piece_L2_bound {X η C₀ : ℝ} {L_int : List ℂ}
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hC₀ : 0 < C₀) (hL_int_mem : ∀ ρ ∈ L_int, ρ.re = 1 / 2 ∧ |ρ.im| ≤ X ^ 3 - 2)
    (hL_int_cnt : ∀ k : ℤ,
      ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|))
    (hPole : ∀ {δ v : ℝ}, 0 < δ → 1 ≤ v →
      ‖∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8),
          Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) / ((δ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 12)
    (hBucket : ∀ (L : List ℂ) (c : ℂ → ℂ) (v₀ : ℝ) (M : ℕ),
      (∀ ρ ∈ L, |ρ.im| ≤ (M : ℝ)) →
      (∫ v : ℝ in Set.Icc v₀ (v₀ + 2),
          ‖(L.map (fun ρ ↦ c ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum‖ ^ 2) ≤
        1000 * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((L.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map
            (fun ρ ↦ ‖c ρ‖)).sum ^ 2) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in Set.Icc (-(X ^ 3)) (X ^ 3),
            ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
              (fun ρ ↦ symSecondDiffKernel η ρ /
                ((((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ))).sum *
              Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) ∧
    (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in Set.Icc (-(X ^ 3)) (X ^ 3),
            ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
              (fun ρ ↦ symSecondDiffKernel η ρ /
                ((((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ))).sum *
              Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ≤
      144 * 1000 * (4096 + 13107200) * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hX_pos : 0 < X := by linarith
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
  let δ : ℝ := (Real.log X)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hlogX_pos
  let σ : ℝ := 1 / 2 + δ
  let T : ℝ := X ^ 3
  let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let M : ℂ → ℂ := symSecondDiffKernel η
  let expV : ℝ → ℝ → ℂ := fun t v ↦ Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  let J : ℝ → ℂ := fun v ↦
    ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8),
      Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) / ((δ : ℂ) + (y : ℂ) * Complex.I)
  have hJ_cont : Continuous J := by
    have hden_ne : ∀ p : ℝ × ℝ, (δ : ℂ) + (p.2 : ℂ) * Complex.I ≠ 0 := by
      intro p h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
      linarith
    have hf_cont : Continuous (Function.uncurry fun v y : ℝ ↦
        Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) / ((δ : ℂ) + (y : ℂ) * Complex.I)) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp continuous_fst))).div₀
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
        hden_ne
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf_cont (-9 / 8) (9 / 8)
  have hΦ_eq : ∀ v : ℝ,
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in Set.Icc (-T) T,
          ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v) =
        ((1 / (2 * Real.pi) : ℂ) * J v) *
          (L_int.map (fun ρ ↦ M ρ * expV ρ.im v)).sum := by
    intro v
    have hrew_sum : ∀ t : ℝ,
        ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v =
          (L_int.map (fun ρ ↦
            if |ρ.im - t| ≤ 9 / 8 then (M ρ / (s t - ρ)) * expV t v else 0)).sum := by
      intro t
      rw [list_filter_map_sum_aux, ← list_map_mul_right_sum]
      congr 1; refine List.map_congr_left fun ρ _ ↦ ?_
      simp only [decide_eq_true_eq]
      split_ifs <;> ring
    simp_rw [hrew_sum]
    have hint_each : ∀ ρ ∈ L_int, MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then (M ρ / (s t - ρ)) * expV t v else 0)
        (Set.Icc (-T) T) := by
      intro ρ hρ
      have hρ_re : ρ.re = 1 / 2 := (hL_int_mem ρ hρ).1
      have hden_ne : ∀ t : ℝ, s t - ρ ≠ 0 := by
        intro t h0
        have hre := congr_arg Complex.re h0
        simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          hρ_re, Complex.zero_re] at hre
        dsimp [σ] at hre; linarith
      have hcont : Continuous (fun t : ℝ ↦ (M ρ / (s t - ρ)) * expV t v) :=
        (continuous_const.div₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
          hden_ne).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      have hind_eq :
          (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then (M ρ / (s t - ρ)) * expV t v else 0) =
            (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator
              (fun t : ℝ ↦ (M ρ / (s t - ρ)) * expV t v) := by
        ext t
        have hmem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
          rw [Set.mem_Icc, abs_sub_comm, abs_le]
          constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
        by_cases ht : |ρ.im - t| ≤ 9 / 8
        · simp [ht, hmem.mpr ht]
        · simp [ht, mt hmem.mp ht]
      rw [hind_eq]
      exact (hcont.integrableOn_Icc).indicator measurableSet_Icc
    rw [setIntegral_list_map_sum L_int (Set.Icc (-T) T) _ hint_each]
    have heval_each : ∀ ρ ∈ L_int,
        (∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M ρ / (s t - ρ)) * expV t v else 0) =
          (M ρ * expV ρ.im v) * J v := by
      intro ρ hρ
      have hρ_re : ρ.re = 1 / 2 := (hL_int_mem ρ hρ).1
      have hρ_im : |ρ.im| ≤ T - 2 := (hL_int_mem ρ hρ).2
      have hind_eq :
          (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then (M ρ / (s t - ρ)) * expV t v else 0) =
            (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator
              (fun t : ℝ ↦ (M ρ / (s t - ρ)) * expV t v) := by
        ext t
        have hmem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
          rw [Set.mem_Icc, abs_sub_comm, abs_le]
          constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
        by_cases ht : |ρ.im - t| ≤ 9 / 8
        · simp [ht, hmem.mpr ht]
        · simp [ht, mt hmem.mp ht]
      rw [hind_eq, MeasureTheory.setIntegral_indicator measurableSet_Icc]
      have him_bounds := abs_le.mp hρ_im
      have hinter_eq : Set.Icc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) =
          Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) :=
        Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [ht.1, him_bounds.1], by linarith [ht.2, him_bounds.2]⟩
      rw [hinter_eq, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith)]
      have hshift :
          (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8), (M ρ / (s t - ρ)) * expV t v) =
            ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8),
              (M ρ / (s (y + ρ.im) - ρ)) * expV (y + ρ.im) v := by
        have h := intervalIntegral.integral_comp_add_right
          (f := fun t : ℝ ↦ (M ρ / (s t - ρ)) * expV t v)
          (a := (-9 / 8 : ℝ)) (b := (9 / 8 : ℝ)) ρ.im
        rw [show (-9 / 8 : ℝ) + ρ.im = ρ.im - 9 / 8 by ring,
          show (9 / 8 : ℝ) + ρ.im = ρ.im + 9 / 8 by ring] at h
        exact h.symm
      rw [hshift]
      have hcongr :
          (fun y : ℝ ↦ (M ρ / (s (y + ρ.im) - ρ)) * expV (y + ρ.im) v) =
            fun y : ℝ ↦ (M ρ * expV ρ.im v) *
              (Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) / ((δ : ℂ) + (y : ℂ) * Complex.I)) := by
        ext y
        have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hρ_re]
        have hs_sub : s (y + ρ.im) - ρ = (δ : ℂ) + (y : ℂ) * Complex.I := by
          dsimp [s, σ]
          nth_rw 2 [hρ_eq]
          push_cast; ring
        have hexp_split : expV (y + ρ.im) v =
            expV ρ.im v * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) := by
          dsimp [expV]
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hs_sub, hexp_split]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    have hmap_eq :
        (L_int.map (fun ρ ↦ ∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M ρ / (s t - ρ)) * expV t v else 0)).sum =
          (L_int.map (fun ρ ↦ (M ρ * expV ρ.im v) * J v)).sum := by
      congr 1
      exact List.map_congr_left heval_each
    rw [hmap_eq, list_map_mul_right_sum]
    ring
  let Φ_pole : ℝ → ℂ := fun v ↦
    ((1 / (2 * Real.pi) : ℂ) * J v) * (L_int.map (fun ρ ↦ M ρ * expV ρ.im v)).sum
  have hsum_cont : Continuous (fun v : ℝ ↦ (L_int.map (fun ρ ↦ M ρ * expV ρ.im v)).sum) := by
    clear hL_int_mem hL_int_cnt hΦ_eq
    induction L_int with
    | nil => simp; exact continuous_const
    | cons ρ L' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : Continuous (fun v : ℝ ↦ M ρ * expV ρ.im v) :=
        continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal)))
      exact hterm.add ih
  have hΦ_pole_cont : Continuous Φ_pole :=
    (continuous_const.mul hJ_cont).mul hsum_cont
  have hpi_le : (1 : ℝ) / (2 * Real.pi) ≤ 1 := by
    have : 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hpw_pole : ∀ v ∈ Set.Icc (Real.log X) (Real.log X + 2),
      ‖Φ_pole v‖ ^ 2 ≤ 144 * ‖(L_int.map (fun ρ ↦ M ρ * expV ρ.im v)).sum‖ ^ 2 := by
    intro v hv
    have hv1 : 1 ≤ v := by linarith [hv.1]
    have hJ_le : ‖J v‖ ≤ 12 := hPole hδ hv1
    have hcoef_le : ‖(1 / (2 * Real.pi) : ℂ) * J v‖ ≤ 12 := by
      rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      calc (1 / (2 * Real.pi)) * ‖J v‖ ≤ 1 * 12 :=
            mul_le_mul hpi_le hJ_le (norm_nonneg _) (by positivity)
        _ = 12 := one_mul 12
    dsimp [Φ_pole]
    rw [norm_mul, mul_pow]
    have hsq : ‖(1 / (2 * Real.pi) : ℂ) * J v‖ ^ 2 ≤ 144 := by
      calc ‖(1 / (2 * Real.pi) : ℂ) * J v‖ ^ 2 ≤ 12 ^ 2 := by gcongr
        _ = 144 := by norm_num
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hcongr_int :
      (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
          ‖(1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ in Set.Icc (-T) T,
              ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
                (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v‖ ^ 2) =
        ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_pole v‖ ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [hΦ_eq v]
  have hint_orig : MeasureTheory.IntegrableOn (fun v : ℝ ↦
      ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in Set.Icc (-T) T,
          ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) := by
    refine (hΦ_pole_cont.norm.pow 2).integrableOn_Icc.congr_fun ?_ measurableSet_Icc
    intro v _
    exact (congr_arg (fun z ↦ ‖z‖ ^ 2) (hΦ_eq v)).symm
  refine ⟨hint_orig, ?_⟩
  rw [hcongr_int]
  let M_nat : ℕ := Nat.ceil T + 2
  have hM_nat_mem : ∀ ρ ∈ L_int, |ρ.im| ≤ (M_nat : ℝ) := by
    intro ρ hρ
    have h1 := (hL_int_mem ρ hρ).2
    have h2 : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
    dsimp [M_nat]; push_cast; linarith
  have hbucket_call := hBucket L_int M (Real.log X) M_nat hM_nat_mem
  have hpole_sum := pole_bucket_sum_bound (M_nat := M_nat) hX hη1 hη2 hC₀
    (fun ρ hρ ↦ (hL_int_mem ρ hρ).1) hL_int_cnt
  calc (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_pole v‖ ^ 2)
      ≤ ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
          144 * ‖(L_int.map (fun ρ ↦ M ρ * expV ρ.im v)).sum‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on (hΦ_pole_cont.norm.pow 2).integrableOn_Icc
          (continuous_const.mul (hsum_cont.norm.pow 2)).integrableOn_Icc
          measurableSet_Icc hpw_pole
    _ = 144 * ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
          ‖(L_int.map (fun ρ ↦ M ρ * expV ρ.im v)).sum‖ ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ 144 * (1000 * ∑ m ∈ Finset.Icc (-(M_nat : ℤ)) (M_nat : ℤ),
          ((L_int.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map
            (fun ρ ↦ ‖M ρ‖)).sum ^ 2) := by
        gcongr
    _ ≤ 144 * (1000 * ((4096 + 13107200) * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2)) := by
        gcongr
    _ = 144 * 1000 * (4096 + 13107200) * C₀ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by ring

private lemma bd_piece_L2_bound {X η C₀ : ℝ} {L L_bd : List ℂ}
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hC₀ : 0 < C₀) (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ X ^ 3 + 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|))
    (hL_bd_eq : L_bd = L.filter (fun ρ ↦ X ^ 3 - 2 < |ρ.im|)) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in Set.Icc (-(X ^ 3)) (X ^ 3),
            ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
              (fun ρ ↦ symSecondDiffKernel η ((((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) /
                ((((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ))).sum *
              Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) ∧
    (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in Set.Icc (-(X ^ 3)) (X ^ 3),
            ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
              (fun ρ ↦ symSecondDiffKernel η ((((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) /
                ((((1 / 2 + (Real.log X)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ))).sum *
              Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ≤
      2 * (3240 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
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
  let δ : ℝ := (Real.log X)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hlogX_pos
  let σ : ℝ := 1 / 2 + δ
  have hσ1 : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_le_one : σ ≤ 1 := by
    have hinv : (Real.log X)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hlogX_pos]; linarith
    dsimp [σ, δ]; linarith
  let T : ℝ := X ^ 3
  have hT_ge9 : 9 ≤ T := by
    have hX2 : X ≤ X ^ 2 := by nlinarith
    have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
    dsimp [T]; linarith
  have hT_ge2 : 2 ≤ T := by linarith
  let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let M : ℂ → ℂ := symSecondDiffKernel η
  let expV : ℝ → ℝ → ℂ := fun t v ↦ Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hL_bd_mem : ∀ ρ ∈ L_bd, ρ.re = 1 / 2 ∧ T - 2 < |ρ.im| := by
    intro ρ hρ
    rw [hL_bd_eq, List.mem_filter] at hρ
    exact ⟨(hL_mem ρ hρ.1).1, of_decide_eq_true hρ.2⟩
  have hL_len := L_length_le_of_decomp hT_ge2 hC₀ hL_mem hL_cnt
  let N : ℕ := Nat.ceil T + 2
  have hL_len_bound : (L_bd.length : ℝ) ≤ 18 * C₀ * T * Real.log X := by
    have hsub : (L_bd.length : ℝ) ≤ (L.length : ℝ) := by
      rw [hL_bd_eq]
      exact_mod_cast List.Sublist.length_le List.filter_sublist
    have hN_le : (N : ℝ) ≤ T + 3 := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ T)
      dsimp [N]; push_cast; linarith
    have h2N1 : 2 * (N : ℝ) + 1 ≤ 3 * T := by linarith
    have h5N : 5 + (N : ℝ) ≤ T ^ 2 := by nlinarith
    have hlog_5N : Real.log (5 + (N : ℝ)) ≤ 6 * Real.log X := by
      have h1 : Real.log (5 + (N : ℝ)) ≤ Real.log (T ^ 2) :=
        Real.log_le_log (by positivity) h5N
      have h2 : Real.log (T ^ 2) = 6 * Real.log X := by
        dsimp [T]; rw [Real.log_pow, Real.log_pow]; push_cast; ring
      linarith
    have hlog5N_nn : 0 ≤ Real.log (5 + (N : ℝ)) := Real.log_nonneg (by linarith)
    calc (L_bd.length : ℝ) ≤ (L.length : ℝ) := hsub
      _ ≤ (2 * (N : ℝ) + 1) * C₀ * Real.log (5 + (N : ℝ)) := hL_len
      _ ≤ (3 * T) * C₀ * (6 * Real.log X) := by gcongr
      _ = 18 * C₀ * T * Real.log X := by ring
  have hcont_term : ∀ ρ ∈ L_bd, Continuous (fun t : ℝ ↦ M (s t) / (s t - ρ)) := by
    intro ρ hρ
    have hρ_re : ρ.re = 1 / 2 := (hL_bd_mem ρ hρ).1
    have hden_ne : ∀ t : ℝ, s t - ρ ≠ 0 := by
      intro t h0
      have hre := congr_arg Complex.re h0
      simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        hρ_re, Complex.zero_re] at hre
      dsimp [σ] at hre; linarith
    have hM_cont : Continuous (fun t : ℝ ↦ M (s t)) :=
      (differentiableOn_symSecondDiffKernel hη_pos).continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (fun t ↦ by simp [s, σ]; linarith)
    exact hM_cont.div₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
      hden_ne
  have heach_bd : ∀ ρ ∈ L_bd, ∀ v : ℝ,
      ‖∫ t : ℝ in Set.Icc (-T) T,
        if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0‖ ≤
        180 * Real.log X / T ^ 2 := by
    intro ρ hρ v
    have hρ_re : ρ.re = 1 / 2 := (hL_bd_mem ρ hρ).1
    have hρ_gt : T - 2 < |ρ.im| := (hL_bd_mem ρ hρ).2
    let C_pt : ℝ := 80 * Real.log X / T ^ 2
    have hC_pt_nn : 0 ≤ C_pt := by positivity
    have hind_eq :
        (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0) =
          (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator
            (fun t : ℝ ↦ (M (s t) / (s t - ρ)) * expV t v) := by
      ext t
      have hmem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
        rw [Set.mem_Icc, abs_sub_comm, abs_le]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · simp [ht, hmem.mpr ht]
      · simp [ht, mt hmem.mp ht]
    have hcont_fv : Continuous (fun t : ℝ ↦ (M (s t) / (s t - ρ)) * expV t v) :=
      (hcont_term ρ hρ).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hint_fv : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0)
        (Set.Icc (-T) T) := by
      rw [hind_eq]
      exact (hcont_fv.integrableOn_Icc).indicator measurableSet_Icc
    have hpw : ∀ t ∈ Set.Icc (-T) T,
        ‖if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0‖ ≤
          (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt) t := by
      intro t _
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · have ht_mem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
          rw [Set.mem_Icc]; have := abs_le.mp ht; exact ⟨by linarith, by linarith⟩
        simp only [ht, ↓reduceIte, ht_mem, Set.indicator_of_mem]
        have ht_ge : T / 2 ≤ |t| := by
          have htri : |ρ.im| ≤ |t| + |ρ.im - t| := by
            simpa [sub_eq_add_neg] using abs_add_le t (ρ.im - t)
          linarith
        have ht_pos : 0 < |t| := by linarith
        have hs_sq_ge : (T / 2) ^ 2 ≤ ‖s t‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          have h1 : (T / 2) ^ 2 ≤ |t| ^ 2 := by gcongr
          rw [sq_abs] at h1
          nlinarith [sq_nonneg σ]
        have hM_le : ‖M (s t)‖ ≤ 20 / (T / 2) ^ 2 :=
          ((norm_symSecondDiffKernel_le_min hη_pos hη2 (by simp [s, σ]; linarith)
            (by simp [s]; exact hσ_le_one)).trans (min_le_right _ _)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_sq_ge)
        have hden_ge : δ ≤ ‖s t - ρ‖ := by
          have hre : (s t - ρ).re = δ := by simp [s, σ, hρ_re]
          calc δ = |δ| := (abs_of_pos hδ).symm
            _ = |(s t - ρ).re| := by rw [hre]
            _ ≤ ‖s t - ρ‖ := Complex.abs_re_le_norm _
        have hexp_n : ‖expV t v‖ = 1 := by
          have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
          dsimp [expV]; rw [this]; exact Complex.norm_exp_ofReal_mul_I (t * v)
        rw [norm_mul, norm_div, hexp_n, mul_one]
        calc ‖M (s t)‖ / ‖s t - ρ‖
            ≤ (20 / (T / 2) ^ 2) / δ := by gcongr
          _ = 80 * Real.log X / T ^ 2 := by dsimp [δ]; rw [div_inv_eq_mul]; ring
      · have ht_nmem : t ∉ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
          rw [Set.mem_Icc]; intro h; apply ht; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        simp [ht, ht_nmem]
    have hint_ind : MeasureTheory.IntegrableOn
        ((Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt))
        (Set.Icc (-T) T) :=
      (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
    calc ‖∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0‖
        ≤ ∫ t : ℝ in Set.Icc (-T) T,
            ‖if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Set.Icc (-T) T,
            (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt) t :=
          MeasureTheory.setIntegral_mono_on hint_fv.norm hint_ind measurableSet_Icc hpw
      _ = C_pt * MeasureTheory.volume.real (Set.Icc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)) := by
          rw [MeasureTheory.setIntegral_indicator measurableSet_Icc,
            MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ C_pt * (9 / 4) := by
          have hm : MeasureTheory.volume.real
              (Set.Icc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)) ≤ 9 / 4 := by
            have h1 := MeasureTheory.measureReal_mono (Set.inter_subset_right :
                Set.Icc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ⊆
                  Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8))
              (measure_Icc_lt_top (μ := MeasureTheory.volume)).ne
            rw [Real.volume_real_Icc] at h1
            have hlen : max ((ρ.im + 9 / 8) - (ρ.im - 9 / 8)) 0 = 9 / 4 := by norm_num
            linarith
          exact mul_le_mul_of_nonneg_left hm hC_pt_nn
      _ = 180 * Real.log X / T ^ 2 := by dsimp [C_pt]; ring
  let Φ_bd : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ in Set.Icc (-T) T,
        ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ M (s t) / (s t - ρ))).sum * expV t v
  have hΦ_bd_eq : ∀ v : ℝ,
      Φ_bd v = (1 / (2 * Real.pi) : ℂ) *
        (L_bd.map (fun ρ ↦ ∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0)).sum := by
    intro v
    dsimp [Φ_bd]
    congr 1
    have hrew : ∀ t : ℝ,
        ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ M (s t) / (s t - ρ))).sum * expV t v =
          (L_bd.map (fun ρ ↦
            if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0)).sum := by
      intro t
      rw [list_filter_map_sum_aux, ← list_map_mul_right_sum]
      congr 1; refine List.map_congr_left fun ρ _ ↦ ?_
      simp only [decide_eq_true_eq]
      split_ifs <;> ring
    simp_rw [hrew]
    refine setIntegral_list_map_sum L_bd (Set.Icc (-T) T) _ fun ρ hρ ↦ ?_
    have hind_eq :
        (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0) =
          (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator
            (fun t : ℝ ↦ (M (s t) / (s t - ρ)) * expV t v) := by
      ext t
      have hmem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
        rw [Set.mem_Icc, abs_sub_comm, abs_le]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · simp [ht, hmem.mpr ht]
      · simp [ht, mt hmem.mp ht]
    rw [hind_eq]
    have hcont_fv : Continuous (fun t : ℝ ↦ (M (s t) / (s t - ρ)) * expV t v) :=
      (hcont_term ρ hρ).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    exact (hcont_fv.integrableOn_Icc).indicator measurableSet_Icc
  have hΦ_bd_cont : Continuous Φ_bd := by
    have hsum_cont : Continuous (fun v : ℝ ↦
        (L_bd.map (fun ρ ↦ ∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0)).sum) := by
      have hterm_cont : ∀ ρ ∈ L_bd, Continuous (fun v : ℝ ↦
          ∫ t : ℝ in Set.Icc (-T) T,
            if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0) := by
        intro ρ hρ
        let f_ρ : ℝ → ℂ := (Set.Icc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator
          (fun t ↦ M (s t) / (s t - ρ))
        have hf_int : MeasureTheory.Integrable f_ρ := by
          have h1 : MeasureTheory.IntegrableOn (fun t ↦ M (s t) / (s t - ρ))
              (Set.Icc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)) :=
            ((hcont_term ρ hρ).integrableOn_Icc).mono_set Set.inter_subset_left
          exact (MeasureTheory.integrable_indicator_iff
            (measurableSet_Icc.inter measurableSet_Icc)).mpr h1
        have heq : (fun v : ℝ ↦ ∫ t : ℝ in Set.Icc (-T) T,
              if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0) =
            fun v : ℝ ↦ ∫ t : ℝ, f_ρ t * expV t v := by
          ext v
          rw [← MeasureTheory.integral_indicator measurableSet_Icc]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          have hmem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
            rw [Set.mem_Icc, abs_sub_comm, abs_le]
            constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
          dsimp [f_ρ]
          by_cases ht1 : t ∈ Set.Icc (-T) T <;> by_cases ht2 : |ρ.im - t| ≤ 9 / 8
          · simp [ht1, ht2, hmem.mpr ht2]
          · simp [ht1, ht2, mt hmem.mp ht2]
          · simp [ht1]
          · simp [ht1]
        rw [heq]
        refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖f_ρ t‖) ?_ ?_
          hf_int.norm ?_
        · intro v
          exact hf_int.aestronglyMeasurable.mul
            ((Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
        · intro v
          refine Filter.Eventually.of_forall fun t ↦ ?_
          have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [norm_mul]; dsimp [expV]; rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
        · refine Filter.Eventually.of_forall fun t ↦ ?_
          exact continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))
      clear hL_bd_eq hL_bd_mem hL_len_bound hcont_term heach_bd hΦ_bd_eq
      induction L_bd with
      | nil => simp; exact continuous_const
      | cons ρ L' ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hterm_cont ρ List.mem_cons_self).add
          (ih fun r hr ↦ hterm_cont r (List.mem_cons_of_mem ρ hr))
    have h_eq : Φ_bd = fun v : ℝ ↦ (1 / (2 * Real.pi) : ℂ) *
        (L_bd.map (fun ρ ↦ ∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0)).sum :=
      funext hΦ_bd_eq
    rw [h_eq]
    exact continuous_const.mul hsum_cont
  have hpi_le : (1 : ℝ) / (2 * Real.pi) ≤ 1 := by
    have : 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hpw_bd : ∀ v : ℝ, ‖Φ_bd v‖ ^ 2 ≤ (3240 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    intro v
    have h1 : ‖Φ_bd v‖ ≤ 3240 * C₀ * (Real.log X) ^ 2 / X ^ 3 := by
      rw [hΦ_bd_eq v, norm_mul, Complex.norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hsum_le :
          ‖(L_bd.map (fun ρ ↦ ∫ t : ℝ in Set.Icc (-T) T,
              if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0)).sum‖ ≤
            (L_bd.length : ℝ) * (180 * Real.log X / T ^ 2) := by
        have htri := norm_list_sum_le (L_bd.map (fun ρ ↦ ∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0))
        have hlen := list_sum_map_norm_le_length (L_bd.map (fun ρ ↦ ∫ t : ℝ in Set.Icc (-T) T,
          if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0))
          (180 * Real.log X / T ^ 2) fun z hz ↦ by
            rw [List.mem_map] at hz; obtain ⟨ρ, hρ, rfl⟩ := hz; exact heach_bd ρ hρ v
        simpa [List.length_map] using htri.trans hlen
      have hT_pos : 0 < T := by positivity
      calc (1 / (2 * Real.pi)) * ‖(L_bd.map _).sum‖
          ≤ 1 * ((L_bd.length : ℝ) * (180 * Real.log X / T ^ 2)) :=
            mul_le_mul hpi_le hsum_le (norm_nonneg _) (by positivity)
        _ = (L_bd.length : ℝ) * (180 * Real.log X / T ^ 2) := one_mul _
        _ ≤ (18 * C₀ * T * Real.log X) * (180 * Real.log X / T ^ 2) := by gcongr
        _ = 3240 * C₀ * (Real.log X) ^ 2 / X ^ 3 := by
            dsimp [T]; field_simp [hX_pos.ne']; ring
    have hsq1 : ‖Φ_bd v‖ ^ 2 ≤ (3240 * C₀) ^ 2 * ((Real.log X) ^ 4 / X ^ 6) := by
      calc ‖Φ_bd v‖ ^ 2 ≤ (3240 * C₀ * (Real.log X) ^ 2 / X ^ 3) ^ 2 := by gcongr
        _ = (3240 * C₀) ^ 2 * ((Real.log X) ^ 4 / X ^ 6) := by ring
    have hlog_le_X : Real.log X ≤ X := by
      linarith [Real.log_le_sub_one_of_pos hX_pos]
    have hlog2_le_X3 : (Real.log X) ^ 2 ≤ X ^ 3 := by
      have h1 : (Real.log X) ^ 2 ≤ X ^ 2 := by gcongr
      have h2 : X ^ 2 ≤ X ^ 3 := by nlinarith
      linarith
    have hX3_le_eta3 : 1 / X ^ 3 ≤ η ^ 3 := by
      have h1 : (1 / X) ^ 3 ≤ η ^ 3 := by gcongr
      simpa [div_pow] using h1
    have hratio : (Real.log X) ^ 4 / X ^ 6 ≤ η ^ 3 * (Real.log X) ^ 2 := by
      calc (Real.log X) ^ 4 / X ^ 6
          = ((Real.log X) ^ 2 / X ^ 3) * (1 / X ^ 3) * (Real.log X) ^ 2 := by ring
        _ ≤ 1 * η ^ 3 * (Real.log X) ^ 2 := by
            gcongr
            rw [div_le_one (by positivity)]
            exact hlog2_le_X3
        _ = η ^ 3 * (Real.log X) ^ 2 := by ring
    calc ‖Φ_bd v‖ ^ 2 ≤ (3240 * C₀) ^ 2 * ((Real.log X) ^ 4 / X ^ 6) := hsq1
      _ ≤ (3240 * C₀) ^ 2 * (η ^ 3 * (Real.log X) ^ 2) := by gcongr
      _ = (3240 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by ring
  have hconst_int :
      MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (3240 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2)
        (Set.Icc (Real.log X) (Real.log X + 2)) :=
    MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hvol : MeasureTheory.volume.real (Set.Icc (Real.log X) (Real.log X + 2)) = 2 := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  refine ⟨(hΦ_bd_cont.norm.pow 2).integrableOn_Icc, ?_⟩
  calc (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_bd v‖ ^ 2)
      ≤ ∫ _v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
          (3240 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2 :=
        MeasureTheory.setIntegral_mono_on (hΦ_bd_cont.norm.pow 2).integrableOn_Icc hconst_int
          measurableSet_Icc (fun v _ ↦ hpw_bd v)
    _ = MeasureTheory.volume.real (Set.Icc (Real.log X) (Real.log X + 2)) *
          ((3240 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ = 2 * (3240 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by rw [hvol]; ring

private lemma smooth_piece_L2_bound (hRH : RiemannHypothesis)
    {X η C₀ C₁ : ℝ} {L : List ℂ}
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ X ^ 3 + 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|))
    (hL_sum : ∀ σ' t : ℝ, 1 / 2 < σ' → σ' ≤ 2 → -(X ^ 3) ≤ t → t ≤ X ^ 3 →
      ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ' : ℂ) + (t : ℂ) * Complex.I) +
          ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ (((σ' : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum‖ ≤
        C₁ * Real.log (5 + |t|))
    (hDslope : ∀ {η' : ℝ} {ρ s : ℂ},
      0 < η' → η' ≤ 1 / 2 → ρ.re = 1 / 2 → 1 / 2 ≤ s.re → s.re ≤ 3 / 4 → |ρ.im - s.im| ≤ 9 / 8 →
      ‖dslope (symSecondDiffKernel η') ρ s‖ ≤ min (512 * η' ^ 2) (20000 / (1 + |s.im|) ^ 2)) :
    let σ : ℝ := 1 / 2 + (Real.log X)⁻¹
    let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
    let M : ℂ → ℂ := symSecondDiffKernel η
    let L_int : List ℂ := L.filter (fun ρ ↦ |ρ.im| ≤ X ^ 3 - 2)
    let E : ℝ → ℂ := fun t ↦
      -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t) +
        ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ (s t - ρ)⁻¹)).sum
    let g_smooth : ℝ → ℂ := (Set.Icc (-(X ^ 3)) (X ^ 3)).indicator (fun t ↦
      E t * M (s t) -
        ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum)
    MeasureTheory.Integrable g_smooth ∧
    MeasureTheory.IntegrableOn (fun v : ℝ ↦
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ, g_smooth t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) ∧
    (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ, g_smooth t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ ^ 2) ≤
      (Real.exp 4 / (2 * Real.pi)) *
        ((2097152 + 12800000000) * (C₁ + 10 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2) := by
  intro σ s M L_int E g_smooth
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_four : 4 < Real.log X := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (48 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) hX
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hσ1 : 1 / 2 < σ := by dsimp [σ]; linarith [inv_pos.mpr hlogX_pos]
  have hσ_le_34 : σ ≤ 3 / 4 := by
    have hinv : (Real.log X)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ hlogX_pos]; linarith
    dsimp [σ]; linarith
  have hσ_le_one : σ ≤ 1 := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  let T : ℝ := X ^ 3
  have hs_re : ∀ t : ℝ, (s t).re = σ := fun t ↦ by simp [s]
  have hs_ne : ∀ t : ℝ, s t ≠ 0 := fun t h0 ↦ by
    have := hs_re t; rw [h0, Complex.zero_re] at this; linarith
  have hs_sub_ne : ∀ ρ ∈ L, ∀ t : ℝ, s t - ρ ≠ 0 := by
    intro ρ hρ t h0
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      hρ_re, Complex.zero_re] at hre
    linarith
  let g : ℝ → ℂ := fun t ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) * M (s t)
  have hg_cont : Continuous g := by
    have hs_cont : Continuous s :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hlog : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun z ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) z /
          entireL (1 : DirichletCharacter ℂ 1) z := by
      ext z; exact logDeriv_apply _ z
    have hld_on : ContinuousOn (fun z ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z)
        {z : ℂ | 1 / 2 < z.re} := by
      rw [hlog]
      exact ((analyticOnNhd_entireL 1 _).deriv.div (analyticOnNhd_entireL 1 _)
        (fun _ hz ↦ entireL_one_ne_zero_of_rh hRH hz)).differentiableOn.continuousOn.neg
    have hld_cont : Continuous (fun t : ℝ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) :=
      hld_on.comp_continuous hs_cont fun t ↦ by simpa [hs_re] using hσ1
    have hker_cont : Continuous (fun t : ℝ ↦ M (s t)) :=
      (differentiableOn_symSecondDiffKernel hη_pos).continuousOn.comp_continuous hs_cont
        fun t ↦ by simp [hs_re]; linarith
    exact hld_cont.mul hker_cont
  have hg_smooth_meas : MeasureTheory.AEStronglyMeasurable g_smooth MeasureTheory.volume := by
    have hEM_eq : ∀ t : ℝ,
        E t * M (s t) = g t +
          ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M (s t) / (s t - ρ))).sum := by
      intro t
      dsimp [g, E]
      rw [add_mul]
      congr 1
      rw [← list_map_mul_right_sum]
      congr 1; refine List.map_congr_left fun ρ _ ↦ ?_
      rw [div_eq_mul_inv, mul_comm]
    have hM_cont : Continuous (fun t : ℝ ↦ M (s t)) :=
      (differentiableOn_symSecondDiffKernel hη_pos).continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (fun t ↦ by simp [s]; linarith)
    have hsum1_meas : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ M (s t) / (s t - ρ))).sum) MeasureTheory.volume := by
      have hrew : (fun t : ℝ ↦ ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ M (s t) / (s t - ρ))).sum) =
          fun t : ℝ ↦ (L.map (fun ρ ↦ if |ρ.im - t| ≤ 9 / 8 then M (s t) / (s t - ρ) else 0)).sum := by
        ext t; simpa [decide_eq_true_eq] using
          list_filter_map_sum_aux L (fun ρ ↦ decide (|ρ.im - t| ≤ 9 / 8)) (fun ρ ↦ M (s t) / (s t - ρ))
      rw [hrew]
      refine aestronglyMeasurable_list_map_sum L _ fun ρ hρ ↦ ?_
      rw [ite_abs_sub_le_eq_indicator]
      have hc : Continuous (fun t : ℝ ↦ M (s t) / (s t - ρ)) :=
        hM_cont.div₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
          (hs_sub_ne ρ hρ)
      exact hc.aestronglyMeasurable.indicator measurableSet_Icc
    have hsum2_meas : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ dslope M ρ (s t))).sum) MeasureTheory.volume := by
      have hrew : (fun t : ℝ ↦ ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ dslope M ρ (s t))).sum) =
          fun t : ℝ ↦ (L_int.map (fun ρ ↦ if |ρ.im - t| ≤ 9 / 8 then dslope M ρ (s t) else 0)).sum := by
        ext t; simpa [decide_eq_true_eq] using
          list_filter_map_sum_aux L_int (fun ρ ↦ decide (|ρ.im - t| ≤ 9 / 8)) (fun ρ ↦ dslope M ρ (s t))
      rw [hrew]
      refine aestronglyMeasurable_list_map_sum L_int _ fun ρ hρ ↦ ?_
      have hρL : ρ ∈ L := (List.mem_filter.mp hρ).1
      have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρL).1
      have hnhds : {z : ℂ | 0 < z.re} ∈ nhds ρ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [hρ_re])
      have hd_cont : Continuous (fun t : ℝ ↦ dslope M ρ (s t)) :=
        ((Complex.differentiableOn_dslope hnhds).mpr
          (differentiableOn_symSecondDiffKernel hη_pos)).continuousOn.comp_continuous
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          (fun t ↦ by simp [s]; linarith)
      rw [ite_abs_sub_le_eq_indicator]
      exact hd_cont.aestronglyMeasurable.indicator measurableSet_Icc
    have hbody_eq : (fun t : ℝ ↦ E t * M (s t) -
        ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum) =
        fun t : ℝ ↦ (g t + ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ M (s t) / (s t - ρ))).sum) -
          ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum := by
      ext t; rw [hEM_eq t]
    dsimp [g_smooth]
    rw [hbody_eq]
    exact ((hg_cont.aestronglyMeasurable.add hsum1_meas).sub hsum2_meas).indicator measurableSet_Icc
  let C_sm : ℝ := C₁ + 10 * C₀
  have hg_smooth_pw : ∀ t : ℝ,
      ‖g_smooth t‖ ≤ C_sm * Real.log (8 + |t|) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := by
    intro t
    by_cases ht : t ∈ Set.Icc (-T) T
    · simp only [g_smooth, T, ht, Set.indicator_of_mem]
      have hE_le : ‖E t‖ ≤ C₁ * Real.log (8 + |t|) := by
        have h1 := hL_sum σ t hσ1 hσ2 ht.1 ht.2
        have h2 : Real.log (5 + |t|) ≤ Real.log (8 + |t|) :=
          Real.log_le_log (by positivity) (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁.le)
      have hM_le : ‖M (s t)‖ ≤ min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := by
        have hσ_12 : (1 / 2 : ℝ) ≤ (s t).re := by rw [hs_re]; linarith
        have hσ_1 : (s t).re ≤ (1 : ℝ) := by rw [hs_re]; exact hσ_le_one
        have hker : ‖M (s t)‖ ≤ min (16 * η ^ 2) (20 / ‖s t‖ ^ 2) :=
          norm_symSecondDiffKernel_le_min hη_pos hη2 hσ_12 hσ_1
        refine le_min ?_ ?_
        · exact (hker.trans (min_le_left (16 * η ^ 2) (20 / ‖s t‖ ^ 2))).trans
            (by nlinarith [sq_nonneg η])
        · have hs_sq_ge : (1 + |t|) ^ 2 ≤ 8 * ‖s t‖ ^ 2 := by
            have hnorm_sq : ‖s t‖ ^ 2 = σ ^ 2 + t ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [s, pow_two]
            have h1 : 1 ≤ 4 * σ ^ 2 := by nlinarith
            have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
              have hsq : |t| ^ 2 = t ^ 2 := sq_abs t; nlinarith [sq_nonneg (|t| - 1)]
            have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
            rw [sq_abs] at h3; rw [hnorm_sq]; nlinarith
          have hs_pos : 0 < ‖s t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hs_ne t))
          have h1 : 20 / ‖s t‖ ^ 2 ≤ 160 / (1 + |t|) ^ 2 := by
            rw [div_le_div_iff₀ hs_pos (by positivity)]; linarith [hs_sq_ge]
          have h2 : 160 / (1 + |t|) ^ 2 ≤ 20000 / (1 + |t|) ^ 2 := by
            gcongr; norm_num
          exact (hker.trans (min_le_right (16 * η ^ 2) (20 / ‖s t‖ ^ 2))).trans (h1.trans h2)
      have hEM_le : ‖E t * M (s t)‖ ≤
          C₁ * Real.log (8 + |t|) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := by
        rw [norm_mul]
        exact mul_le_mul hE_le hM_le (norm_nonneg _)
          (mul_nonneg hC₁.le (Real.log_nonneg (by linarith [abs_nonneg t])))
      have hlen_near : ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).length : ℝ) ≤
          10 * C₀ * Real.log (8 + |t|) := by
        have hsub : (L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).length ≤
            (L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).length :=
          List.Sublist.length_le (List.filter_sublist.filter _)
        have h1 : ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).length : ℝ) ≤
            10 * C₀ * Real.log (7 + |t|) := L_near_length_le_of_decomp hC₀ hL_cnt t
        have h2 : Real.log (7 + |t|) ≤ Real.log (8 + |t|) :=
          Real.log_le_log (by positivity) (by linarith)
        exact ((Nat.cast_le.mpr hsub).trans h1).trans (by gcongr)
      have hdslope_sum_le :
          ‖((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum‖ ≤
            10 * C₀ * Real.log (8 + |t|) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := by
        let Ln := L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
        have htri := norm_list_sum_le (Ln.map (fun ρ ↦ dslope M ρ (s t)))
        have hlen := list_sum_map_norm_le_length (Ln.map (fun ρ ↦ dslope M ρ (s t)))
          (min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2)) fun z hz ↦ by
            rw [List.mem_map] at hz; obtain ⟨ρ, hρ, rfl⟩ := hz
            have hρ1 := List.mem_filter.mp hρ
            have hρL : ρ ∈ L := (List.mem_filter.mp hρ1.1).1
            have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρL).1
            have hρ_im : |ρ.im - (s t).im| ≤ 9 / 8 := by
              simpa [s] using of_decide_eq_true hρ1.2
            have hs_im : (s t).im = t := by simp [s]
            have hre_lo : (1 / 2 : ℝ) ≤ (s t).re := by rw [hs_re]; linarith
            have hre_hi : (s t).re ≤ (3 / 4 : ℝ) := by rw [hs_re]; exact hσ_le_34
            simpa [M, hs_im] using hDslope hη_pos hη2 hρ_re hre_lo hre_hi hρ_im
        simp only [List.length_map] at hlen
        have hmin_nn : 0 ≤ min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) :=
          le_min (by positivity) (by positivity)
        calc ‖(Ln.map (fun ρ ↦ dslope M ρ (s t))).sum‖
            ≤ (Ln.length : ℝ) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := htri.trans hlen
          _ ≤ (10 * C₀ * Real.log (8 + |t|)) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) :=
              mul_le_mul_of_nonneg_right hlen_near hmin_nn
      calc ‖E t * M (s t) -
              ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum‖
          ≤ ‖E t * M (s t)‖ +
              ‖((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum‖ :=
            norm_sub_le _ _
        _ ≤ _ := add_le_add hEM_le hdslope_sum_le
        _ = C_sm * Real.log (8 + |t|) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := by
            dsimp [C_sm]; ring
    · simp only [g_smooth, T, ht, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      have hlog8_nn : 0 ≤ Real.log (8 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      exact mul_nonneg (mul_nonneg (by positivity) hlog8_nn) (le_min (by positivity) (by positivity))
  have hint_rpow : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (3 / 2 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  let B_sm : ℝ := 20000 * 2 * Real.sqrt 8 * C_sm
  have hB_sm : ∀ t : ℝ, ‖g_smooth t‖ ≤ B_sm * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    intro t
    have h1t_pos : 0 < 1 + |t| := by positivity
    have hlog8 : Real.log (8 + |t|) ≤ 2 * Real.sqrt 8 * (1 + |t|) ^ (1 / 2 : ℝ) := by
      have h8t_pos : 0 < 8 + |t| := by positivity
      have h1 : Real.log (8 + |t|) ≤ 2 * Real.sqrt (8 + |t|) := by
        have hlog : Real.log (8 + |t|) = 2 * Real.log (Real.sqrt (8 + |t|)) := by
          rw [Real.log_sqrt h8t_pos.le]; ring
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h8t_pos)]
      have h2 : Real.sqrt (8 + |t|) ≤ Real.sqrt 8 * (1 + |t|) ^ (1 / 2 : ℝ) := by
        have hle : 8 + |t| ≤ 8 * (1 + |t|) := by linarith [abs_nonneg t]
        calc Real.sqrt (8 + |t|) ≤ Real.sqrt (8 * (1 + |t|)) := Real.sqrt_le_sqrt hle
          _ = Real.sqrt 8 * Real.sqrt (1 + |t|) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 8 * (1 + |t|) ^ (1 / 2 : ℝ) := by simp_rw [Real.sqrt_eq_rpow]
      linarith
    have hmin_le : min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) ≤ 20000 * (1 + |t|) ^ (-2 : ℝ) := by
      refine (min_le_right _ _).trans_eq ?_
      rw [Real.rpow_neg h1t_pos.le, Real.rpow_two, div_eq_mul_inv]
    have hlog8_nn : 0 ≤ Real.log (8 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    calc ‖g_smooth t‖
        ≤ C_sm * Real.log (8 + |t|) * min (512 * η ^ 2) (20000 / (1 + |t|) ^ 2) := hg_smooth_pw t
      _ ≤ C_sm * (2 * Real.sqrt 8 * (1 + |t|) ^ (1 / 2 : ℝ)) * (20000 * (1 + |t|) ^ (-2 : ℝ)) := by
          gcongr
      _ = B_sm * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by dsimp [B_sm]; ring
      _ = B_sm * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add h1t_pos]; norm_num
  have hg_smooth_int1 : MeasureTheory.Integrable g_smooth :=
    (hint_rpow.const_mul B_sm).mono' hg_smooth_meas (Filter.Eventually.of_forall hB_sm)
  have hg_smooth_int2 : MeasureTheory.Integrable (fun t : ℝ ↦ ‖g_smooth t‖ ^ 2) := by
    refine (hint_rpow.const_mul (B_sm ^ 2)).mono' (hg_smooth_meas.norm.pow 2)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1t_pos : 0 < 1 + |t| := by positivity
    have h1t_ge : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hrpow_le : (1 + |t|) ^ (-(3 : ℝ)) ≤ (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1t_ge (by norm_num)
    calc ‖g_smooth t‖ ^ 2
        ≤ (B_sm * (1 + |t|) ^ (-(3 / 2 : ℝ))) ^ 2 := by gcongr; exact hB_sm t
      _ = B_sm ^ 2 * ((1 + |t|) ^ (-(3 / 2 : ℝ))) ^ 2 := by ring
      _ = B_sm ^ 2 * (1 + |t|) ^ (-(3 : ℝ)) := by
          rw [← Real.rpow_natCast ((1 + |t|) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul h1t_pos.le]; norm_num
      _ ≤ B_sm ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by gcongr
  have hexp_norm : ∀ t v : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
    intro t v
    have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I (t * v)
  let Φ_smooth : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g_smooth t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hΦ_smooth_cont : Continuous Φ_smooth := by
    have hF_cont : Continuous (fun v : ℝ ↦
        ∫ t : ℝ, g_smooth t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
      refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖g_smooth t‖) ?_ ?_
        hg_smooth_int1.norm ?_
      · intro v
        exact hg_smooth_int1.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
      · intro v; refine Filter.Eventually.of_forall fun t ↦ ?_; rw [norm_mul, hexp_norm t v, mul_one]
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    exact continuous_const.mul hF_cont
  refine ⟨hg_smooth_int1, (hΦ_smooth_cont.norm.pow 2).integrableOn_Icc, ?_⟩
  have hpl := integral_Icc_norm_sq_fourier_le_gaussian hg_smooth_int1 hg_smooth_int2 (Real.log X)
  have hg_sm := g_smooth_L2_bound hX hη1 hη2 (by positivity : 0 < C_sm) hg_smooth_pw hg_smooth_int2
  calc (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_smooth v‖ ^ 2)
      ≤ (Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g_smooth t‖ ^ 2 := hpl
    _ ≤ (Real.exp 4 / (2 * Real.pi)) *
          ((2097152 + 12800000000) * C_sm ^ 2 * η ^ 3 * (Real.log X) ^ 2) := by gcongr
    _ = (Real.exp 4 / (2 * Real.pi)) *
          ((2097152 + 12800000000) * (C₁ + 10 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2) := rfl

private lemma to_win_L2_reduction (hRH : RiemannHypothesis) {C X η : ℝ}
    (hC : 0 < C) (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hlogDeriv : ∀ σ' t : ℝ, 1 / 2 < σ' → σ' ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (σ' - 1 / 2)⁻¹ * Real.log (7 + |t|)) :
    let σ : ℝ := 1 / 2 + (Real.log X)⁻¹
    let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
    let g : ℝ → ℂ := fun t ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) * symSecondDiffKernel η (s t)
    let Φ : ℝ → ℂ := fun v ↦
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
    MeasureTheory.Integrable g ∧
    Continuous Φ ∧
    (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
      (243 * Real.exp 2 * X ^ 4) *
        ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2 := by
  intro σ s g Φ
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_four : 4 < Real.log X := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (48 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) hX
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hσ1 : 1 / 2 < σ := by dsimp [σ]; linarith [inv_pos.mpr hlogX_pos]
  have hσ_le_34 : σ ≤ 3 / 4 := by
    have hinv : (Real.log X)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ hlogX_pos]; linarith
    dsimp [σ]; linarith
  have hσ_le_one : σ ≤ 1 := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  let M : ℂ → ℂ := symSecondDiffKernel η
  let expV : ℝ → ℝ → ℂ := fun t v ↦ Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hs_re : ∀ t : ℝ, (s t).re = σ := fun t ↦ by simp [s]
  have hs_ne : ∀ t : ℝ, s t ≠ 0 := fun t h0 ↦ by
    have := hs_re t; rw [h0, Complex.zero_re] at this; linarith
  have hg_cont : Continuous g := by
    have hs_cont : Continuous s :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hlog : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun z ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) z /
          entireL (1 : DirichletCharacter ℂ 1) z := by
      ext z; exact logDeriv_apply _ z
    have hld_on : ContinuousOn (fun z ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z)
        {z : ℂ | 1 / 2 < z.re} := by
      rw [hlog]
      exact ((analyticOnNhd_entireL 1 _).deriv.div (analyticOnNhd_entireL 1 _)
        (fun _ hz ↦ entireL_one_ne_zero_of_rh hRH hz)).differentiableOn.continuousOn.neg
    have hld_cont : Continuous (fun t : ℝ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) :=
      hld_on.comp_continuous hs_cont fun t ↦ by simpa [hs_re] using hσ1
    have hker_cont : Continuous (fun t : ℝ ↦ M (s t)) :=
      (differentiableOn_symSecondDiffKernel hη_pos).continuousOn.comp_continuous hs_cont
        fun t ↦ by simp [hs_re]; linarith
    exact hld_cont.mul hker_cont
  have hg_decay : ∀ t : ℝ,
      ‖g t‖ ≤ (320 * Real.sqrt 7 * C * Real.log X) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    intro t
    have h1t_pos : 0 < 1 + |t| := by positivity
    have hs_sq_ge : (1 + |t|) ^ 2 ≤ 8 * ‖s t‖ ^ 2 := by
      have hnorm_sq : ‖s t‖ ^ 2 = σ ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s, pow_two]
      have h1 : 1 ≤ 4 * σ ^ 2 := by nlinarith
      have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t; nlinarith [sq_nonneg (|t| - 1)]
      have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
      rw [sq_abs] at h3; rw [hnorm_sq]; nlinarith
    have hs_pos : 0 < ‖s t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hs_ne t))
    have hinv_s : 20 / ‖s t‖ ^ 2 ≤ 160 * (1 + |t|) ^ (-2 : ℝ) := by
      have h1 : 1 / ‖s t‖ ^ 2 ≤ 8 / (1 + |t|) ^ 2 := by
        rw [div_le_div_iff₀ hs_pos (by positivity)]; linarith [hs_sq_ge]
      have h2 : (1 + |t|) ^ (-2 : ℝ) = ((1 + |t|) ^ 2)⁻¹ := by
        rw [Real.rpow_neg h1t_pos.le, Real.rpow_two]
      rw [h2]; calc 20 / ‖s t‖ ^ 2 = 20 * (1 / ‖s t‖ ^ 2) := by ring
        _ ≤ 20 * (8 / (1 + |t|) ^ 2) := by gcongr
        _ = 160 * ((1 + |t|) ^ 2)⁻¹ := by ring
    have hker : ‖M (s t)‖ ≤ 160 * (1 + |t|) ^ (-2 : ℝ) :=
      ((norm_symSecondDiffKernel_le_min hη_pos hη2 (by rw [hs_re]; exact hσ1.le)
        (by rw [hs_re]; exact hσ_le_one)).trans (min_le_right _ _)).trans hinv_s
    have hinv : (σ - 1 / 2)⁻¹ = Real.log X := by dsimp [σ]; simp
    have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ ≤
        C * Real.log X * Real.log (7 + |t|) := by
      rw [norm_neg]; have h1 := hlogDeriv σ t hσ1 hσ2; rwa [hinv] at h1
    have hsqrt_bnd := real_log_add_seven_le_two_sqrt_aux t
    have hlog7_nn : 0 ≤ Real.log (7 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [g]; rw [norm_mul]
    calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)‖ * ‖M (s t)‖
        ≤ (C * Real.log X * Real.log (7 + |t|)) * (160 * (1 + |t|) ^ (-2 : ℝ)) :=
          mul_le_mul hld hker (norm_nonneg _) (by positivity)
      _ ≤ (C * Real.log X * (2 * Real.sqrt 7 * (1 + |t|) ^ (1 / 2 : ℝ))) *
            (160 * (1 + |t|) ^ (-2 : ℝ)) := by gcongr
      _ = (320 * Real.sqrt 7 * C * Real.log X) * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by
          ring
      _ = (320 * Real.sqrt 7 * C * Real.log X) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1t_pos]; norm_num
  have hint_rpow : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (3 / 2 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  have hg1 : MeasureTheory.Integrable g :=
    (hint_rpow.const_mul (320 * Real.sqrt 7 * C * Real.log X)).mono'
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_decay)
  have herr_eq : ∀ u : ℝ, 1 ≤ u →
      ((symSecondDiffPsiOneErr u η : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g t * (u : ℂ) ^ (s t + 1) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have h1η_pos : 0 < 1 + η := by linarith
    have h1η_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1η_pos.ne'
    have hu1 : 1 ≤ u * (1 + η) := by nlinarith
    have hu2 : 1 ≤ u * (1 + η) ^ 2 := by nlinarith
    obtain ⟨hi0, hp0⟩ := psiOneCentered_eq_smoothedPerron_vertical_of_rh hRH hu hσ1 hσ2
    obtain ⟨hi1, hp1⟩ := psiOneCentered_eq_smoothedPerron_vertical_of_rh hRH hu1 hσ1 hσ2
    obtain ⟨hi2, hp2⟩ := psiOneCentered_eq_smoothedPerron_vertical_of_rh hRH hu2 hσ1 hσ2
    dsimp [symSecondDiffPsiOneErr]; push_cast
    rw [hp2, hp1, hp0]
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
    rw [hfactor_pi]; congr 1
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
    dsimp [smoothedPerronIntegrand, g, M, symSecondDiffKernel]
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
    rw [hcp1, hcp2]; push_cast; ring
  have herr_exp_eq : ∀ v : ℝ, 1 ≤ Real.exp v →
      (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 =
        (Real.exp v) ^ (2 * (σ + 1)) * ‖Φ v‖ ^ 2 := by
    intro v hv1
    have hc : ((symSecondDiffPsiOneErr (Real.exp v) η : ℝ) : ℂ) =
        (((Real.exp v) ^ (σ + 1) : ℝ) : ℂ) * Φ v := by
      rw [herr_eq (Real.exp v) hv1]
      dsimp [Φ, expV]
      have hcongr : (fun t : ℝ ↦ g t * ((Real.exp v : ℝ) : ℂ) ^ (s t + 1)) =
          fun t : ℝ ↦ (((Real.exp v) ^ (σ + 1) : ℝ) : ℂ) *
            (g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
        ext t; dsimp [s]; rw [exp_cpow_vertical_split_aux v σ t]; ring
      rw [hcongr, MeasureTheory.integral_const_mul]; ring
    have hnorm_sq : ‖((symSecondDiffPsiOneErr (Real.exp v) η : ℝ) : ℂ)‖ ^ 2 =
        (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq, hc, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos v).le _),
      ← Real.rpow_natCast ((Real.exp v) ^ (σ + 1)) 2,
      ← Real.rpow_mul (Real.exp_pos v).le, Nat.cast_ofNat, mul_comm (σ + 1) (2 : ℝ)]
  let S : Set ℝ := Set.Icc (Real.log X) (Real.log (3 * X))
  have himage : Real.exp '' S = Set.Icc X (3 * X) := by
    ext u; simp only [Set.mem_image, S, Set.mem_Icc]
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact ⟨(Real.exp_log hX_pos).symm.trans_le (Real.exp_le_exp.mpr hv1),
        (Real.exp_le_exp.mpr hv2).trans_eq (Real.exp_log (by linarith))⟩
    · rintro ⟨hu1, hu2⟩
      have hu_pos : 0 < u := by linarith
      exact ⟨Real.log u, ⟨Real.log_le_log hX_pos hu1, Real.log_le_log hu_pos hu2⟩,
        Real.exp_log hu_pos⟩
  have hcov :
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) =
        ∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := by
    rw [← himage, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos v), smul_eq_mul]
  have hexp_weight_le : ∀ v ∈ S,
      Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 ≤
        (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2 := by
    intro v hv
    have hv_exp_le : Real.exp v ≤ 3 * X := by
      simpa [Real.exp_log (by linarith : 0 < 3 * X)] using Real.exp_le_exp.mpr hv.2
    have hv_exp_ge : X ≤ Real.exp v := by
      simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
    rw [herr_exp_eq v (by linarith), ← mul_assoc]
    have hpow_eq : Real.exp v * (Real.exp v) ^ (2 * (σ + 1)) = (Real.exp v) ^ (2 * σ + 3) := by
      nth_rw 1 [← Real.rpow_one (Real.exp v)]
      rw [← Real.rpow_add (Real.exp_pos v)]; congr 1; ring
    rw [hpow_eq]
    have h_3X : (Real.exp v) ^ (2 * σ + 3) ≤ (3 * X) ^ (2 * σ + 3) :=
      Real.rpow_le_rpow (Real.exp_pos v).le hv_exp_le (by linarith)
    have h_split : (3 * X) ^ (2 * σ + 3) =
        (3 : ℝ) ^ (2 * σ + 3) * X ^ (4 : ℝ) * X ^ (2 / Real.log X) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le, mul_assoc ((3 : ℝ) ^ (2 * σ + 3)),
        ← Real.rpow_add hX_pos]
      congr 2; dsimp [σ]; ring
    have h3_le : (3 : ℝ) ^ (2 * σ + 3) ≤ 243 := by
      calc (3 : ℝ) ^ (2 * σ + 3) ≤ (3 : ℝ) ^ (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 243 := by norm_num
    have hX_log : X ^ (2 / Real.log X) = Real.exp 2 := by
      rw [Real.rpow_def_of_pos hX_pos]; congr 1; field_simp [hlogX_pos.ne']
    have hX4 : X ^ (4 : ℝ) = X ^ (4 : ℕ) := by norm_cast
    have h_weight : (Real.exp v) ^ (2 * σ + 3) ≤ 243 * Real.exp 2 * X ^ 4 := by
      calc (Real.exp v) ^ (2 * σ + 3) ≤ (3 * X) ^ (2 * σ + 3) := h_3X
        _ = (3 : ℝ) ^ (2 * σ + 3) * X ^ (4 : ℝ) * X ^ (2 / Real.log X) := h_split
        _ ≤ 243 * X ^ 4 * Real.exp 2 := by rw [hX4, hX_log]; gcongr
        _ = 243 * Real.exp 2 * X ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right h_weight (sq_nonneg _)
  have hexp_norm : ∀ t v : ℝ, ‖expV t v‖ = 1 := by
    intro t v
    have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [expV]; rw [this]; exact Complex.norm_exp_ofReal_mul_I (t * v)
  have hΦ_cont : Continuous Φ := by
    have hF_cont : Continuous (fun v : ℝ ↦ ∫ t : ℝ, g t * expV t v) := by
      refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖g t‖) ?_ ?_ hg1.norm ?_
      · intro v
        exact hg1.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
      · intro v; refine Filter.Eventually.of_forall fun t ↦ ?_; rw [norm_mul, hexp_norm t v, mul_one]
      · refine Filter.Eventually.of_forall fun t ↦ ?_
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    exact continuous_const.mul hF_cont
  have hS_sub : S ⊆ Set.Icc (Real.log X) (Real.log X + 2) := by
    intro v hv; refine ⟨hv.1, ?_⟩
    have hlog3 : Real.log 3 ≤ 2 := by
      have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hexp2 : (3 : ℝ) < Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      exact (Real.log_le_log (by norm_num) hexp2.le).trans_eq (Real.log_exp 2)
    have hlog3X : Real.log (3 * X) = Real.log 3 + Real.log X :=
      Real.log_mul (by norm_num) hX_pos.ne'
    linarith [hv.2]
  refine ⟨hg1, hΦ_cont, ?_⟩
  let W : ℝ → ℝ := fun v ↦ Real.exp v * (Real.exp v) ^ (2 * (σ + 1)) * ‖Φ v‖ ^ 2
  have hW_cont : Continuous W :=
    ((Real.continuous_exp.mul ((Real.continuous_exp.rpow_const
      fun v ↦ Or.inl (Real.exp_pos v).ne'))).mul (hΦ_cont.norm.pow 2))
  have hcongr_W :
      (∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2) =
        ∫ v : ℝ in S, W v := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
    have hv_exp_ge : X ≤ Real.exp v := by
      simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
    rw [herr_exp_eq v (by linarith)]; dsimp [W]; ring
  have hW_le : ∀ v ∈ S, W v ≤ (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2 := by
    intro v hv
    have hv_exp_ge : X ≤ Real.exp v := by
      simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
    have h1 := hexp_weight_le v hv
    rw [herr_exp_eq v (by linarith)] at h1
    simpa [W, mul_assoc] using h1
  have hΦ_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖Φ v‖ ^ 2) S :=
    (hΦ_cont.norm.pow 2).integrableOn_Icc
  have hΦ_int_win : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖Φ v‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) :=
    (hΦ_cont.norm.pow 2).integrableOn_Icc
  have hwin_le :
      (∫ v : ℝ in S, ‖Φ v‖ ^ 2) ≤
        ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hΦ_int_win
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hS_sub h)
  calc (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2)
      = ∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := hcov
    _ = ∫ v : ℝ in S, W v := hcongr_W
    _ ≤ ∫ v : ℝ in S, (243 * Real.exp 2 * X ^ 4) * ‖Φ v‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hW_cont.integrableOn_Icc (hΦ_int_S.const_mul _)
          measurableSet_Icc hW_le
    _ = (243 * Real.exp 2 * X ^ 4) * ∫ v : ℝ in S, ‖Φ v‖ ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (243 * Real.exp 2 * X ^ 4) *
          ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2 := by
        gcongr

end Helpers2

/-- **T43B.2 (Selberg-Sharp `O(X^4 * η^3 * (log X)^2)` Second-Difference $L^2$ Moment)**:
At `σ = 1 / 2 + (Real.log X)⁻¹` and truncation height `T = X ^ 3`:
1. Bounds the high-frequency tail `|t| > T` pointwise (`O((log X)^2 / X^3)`),
2. Decomposes `[-T, T]` via `exists_criticalLine_zero_decomp_of_rh hRH T` and `sub_smul_dslope` into:
   - `g_smooth` (supported on `[-T, T]`, `‖g_smooth t‖ ≤ C * log(8 + |t|) * min(η^2, (1 + |t|)⁻²)` with
     zero `log X` blowup!), bounded via `integral_Icc_norm_sq_fourier_le_gaussian`,
   - `L_int` (`|ρ.im| ≤ T - 2`) shifted-pole Fourier sum `J(δ, v) * ∑_{ρ ∈ L_int} M(ρ) * e^{I * ρ.im * v}`,
     bounded via `hPole` (`‖J(δ, v)‖ ≤ 12`) and `hBucket` (`≤ 1000 * ∑_m B_m^2`),
   - `L_bd` (`T - 2 < |ρ.im| ≤ T + 2`), bounded pointwise (`O((log X)^2 / X^6)`). -/
theorem exists_sharp_symSecondDiff_L2_of_helpers
    (hRH : RiemannHypothesis)
    (hPole : ∀ {δ v : ℝ}, 0 < δ → 1 ≤ v →
      ‖∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8),
          Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) / ((δ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 12)
    (hBucket : ∀ (L : List ℂ) (c : ℂ → ℂ) (v₀ : ℝ) (M : ℕ),
      (∀ ρ ∈ L, |ρ.im| ≤ (M : ℝ)) →
      (∫ v : ℝ in Set.Icc v₀ (v₀ + 2),
          ‖(L.map (fun ρ ↦ c ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum‖ ^ 2) ≤
        1000 * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((L.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map
            (fun ρ ↦ ‖c ρ‖)).sum ^ 2)
    (hDslope : ∀ {η : ℝ} {ρ s : ℂ},
      0 < η → η ≤ 1 / 2 → ρ.re = 1 / 2 → 1 / 2 ≤ s.re → s.re ≤ 3 / 4 → |ρ.im - s.im| ≤ 9 / 8 →
      ‖dslope (symSecondDiffKernel η) ρ s‖ ≤ min (512 * η ^ 2) (20000 / (1 + |s.im|) ^ 2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, (2 : ℝ) ^ (48 : ℕ) ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
  obtain ⟨C, hC, hlogDeriv⟩ := norm_logDeriv_entireL_one_le_inv_sub_half_of_rh hRH
  obtain ⟨C₀, C₁, hC₀, hC₁, hdecomp⟩ := exists_criticalLine_zero_decomp_of_rh hRH
  let C_sm : ℝ := C₁ + 10 * C₀
  let K_tail : ℝ := 2 * (640 * C) ^ 2
  let K_sm : ℝ := (Real.exp 4 / (2 * Real.pi)) * ((2097152 + 12800000000) * C_sm ^ 2)
  let K_pole : ℝ := 144 * 1000 * (4096 + 13107200) * C₀ ^ 2
  let K_bd : ℝ := 2 * (3240 * C₀) ^ 2
  let K : ℝ := (243 * Real.exp 2) * (4 * (K_tail + K_sm + K_pole + K_bd))
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun X η hX hη1 hη2 ↦ ?_⟩
  have hX_ge : (1000000 : ℝ) ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_four : 4 < Real.log X := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (48 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) hX
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let σ : ℝ := 1 / 2 + (Real.log X)⁻¹
  have hσ1 : 1 / 2 < σ := by dsimp [σ]; linarith [inv_pos.mpr hlogX_pos]
  have hσ_le_34 : σ ≤ 3 / 4 := by
    have hinv : (Real.log X)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ hlogX_pos]; linarith
    dsimp [σ]; linarith
  have hσ_le_one : σ ≤ 1 := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  let T : ℝ := X ^ 3
  have hT_ge2 : 2 ≤ T := by
    have hX2 : X ≤ X ^ 2 := by nlinarith
    have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
    dsimp [T]; linarith
  obtain ⟨L, hL_mem, hL_cnt, hL_sum⟩ := hdecomp T hT_ge2
  let s : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let M : ℂ → ℂ := symSecondDiffKernel η
  let g : ℝ → ℂ := fun t ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t)) * M (s t)
  let expV : ℝ → ℝ → ℂ := fun t v ↦ Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  let Φ : ℝ → ℂ := fun v ↦ (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g t * expV t v
  obtain ⟨hg1, hΦ_cont, h_to_win⟩ := to_win_L2_reduction hRH hC hX hη1 hη2 hlogDeriv
  change MeasureTheory.Integrable g at hg1
  change Continuous Φ at hΦ_cont
  change (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
    (243 * Real.exp 2 * X ^ 4) *
      ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2 at h_to_win
  have hexp_norm : ∀ t v : ℝ, ‖expV t v‖ = 1 := by
    intro t v
    have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [expV]; rw [this]; exact Complex.norm_exp_ofReal_mul_I (t * v)
  -- Now split Φ into the 4 pieces
  let L_int : List ℂ := L.filter (fun ρ ↦ |ρ.im| ≤ T - 2)
  let L_bd : List ℂ := L.filter (fun ρ ↦ T - 2 < |ρ.im|)
  let E : ℝ → ℂ := fun t ↦
    -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t) +
      ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ (s t - ρ)⁻¹)).sum
  let g_smooth : ℝ → ℂ := (Set.Icc (-T) T).indicator (fun t ↦
    E t * M (s t) -
      ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum)
  let Φ_tail : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T) T)ᶜ, g t * expV t v
  let Φ_smooth : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g_smooth t * expV t v
  let Φ_pole : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in Set.Icc (-T) T,
      ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
        (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v
  let Φ_bd : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in Set.Icc (-T) T,
      ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
        (fun ρ ↦ M (s t) / (s t - ρ))).sum * expV t v
  -- 1. Pointwise identity Φ v = Φ_tail v + Φ_smooth v - Φ_pole v - Φ_bd v
  have hs_sub_ne : ∀ ρ ∈ L, ∀ t : ℝ, s t - ρ ≠ 0 := by
    intro ρ hρ t h0
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      hρ_re, Complex.zero_re] at hre
    linarith
  have hL_bd_alt : L_bd = L.filter (fun ρ ↦ !(decide (|ρ.im| ≤ T - 2))) := by
    dsimp [L_bd]; congr 1; ext ρ
    by_cases h : |ρ.im| ≤ T - 2
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hg_decomp_pt : ∀ t ∈ Set.Icc (-T) T,
      g t = (E t * M (s t) -
          ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum) -
        ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M ρ / (s t - ρ))).sum -
        ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M (s t) / (s t - ρ))).sum := by
    intro t _
    have hld_eq : -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) (s t) =
        E t - ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ (s t - ρ)⁻¹)).sum := by
      dsimp [E]; ring
    have hg_eq : g t = E t * M (s t) -
        ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M (s t) / (s t - ρ))).sum := by
      dsimp [g]; rw [hld_eq, sub_mul]; congr 1
      rw [← list_map_mul_right_sum]
      congr 1; refine List.map_congr_left fun ρ _ ↦ ?_
      rw [div_eq_mul_inv, mul_comm]
    have hpart := list_filter_partition_map_sum_aux L
      (fun ρ ↦ decide (|ρ.im| ≤ T - 2)) (fun ρ ↦ decide (|ρ.im - t| ≤ 9 / 8))
      (fun ρ ↦ M (s t) / (s t - ρ))
    rw [← hL_bd_alt] at hpart
    have hdslope_split :
        ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M (s t) / (s t - ρ))).sum =
          ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M ρ / (s t - ρ))).sum +
            ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ dslope M ρ (s t))).sum := by
      have hterm : ∀ ρ ∈ L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8),
          M (s t) / (s t - ρ) = M ρ / (s t - ρ) + dslope M ρ (s t) := by
        intro ρ hρ
        have hρL : ρ ∈ L := (List.mem_filter.mp (List.mem_filter.mp hρ).1).1
        have hne := hs_sub_ne ρ hρL t
        have hsub := sub_smul_dslope M ρ (s t)
        rw [smul_eq_mul] at hsub
        calc M (s t) / (s t - ρ)
            = (M ρ + (s t - ρ) * dslope M ρ (s t)) / (s t - ρ) := by
                congr 1; linear_combination -hsub
          _ = M ρ / (s t - ρ) + dslope M ρ (s t) := by
                rw [add_div, mul_div_cancel_left₀ _ hne]
      have hmap_sum_add : ∀ (L' : List ℂ) (f₁ f₂ : ℂ → ℂ),
          (L'.map (fun ρ ↦ f₁ ρ + f₂ ρ)).sum = (L'.map f₁).sum + (L'.map f₂).sum := by
        intro L' f₁ f₂
        induction L' with
        | nil => simp
        | cons a L'' ih => simp [ih]; ring
      rw [← hmap_sum_add]
      congr 1
      exact List.map_congr_left hterm
    rw [hg_eq, hpart, hdslope_split]
    ring
  obtain ⟨hg_smooth_int1, hsmooth_int, hsmooth_le_raw⟩ :=
    smooth_piece_L2_bound hRH hX hη1 hη2 hC₀ hC₁ hL_mem hL_cnt hL_sum hDslope
  change MeasureTheory.Integrable g_smooth at hg_smooth_int1
  change MeasureTheory.IntegrableOn (fun v ↦ ‖Φ_smooth v‖ ^ 2)
    (Set.Icc (Real.log X) (Real.log X + 2)) at hsmooth_int
  have hsmooth_le :
      (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_smooth v‖ ^ 2) ≤
        K_sm * η ^ 3 * (Real.log X) ^ 2 := by
    have h1 : (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_smooth v‖ ^ 2) ≤
        (Real.exp 4 / (2 * Real.pi)) *
          ((2097152 + 12800000000) * (C₁ + 10 * C₀) ^ 2 * η ^ 3 * (Real.log X) ^ 2) :=
      hsmooth_le_raw
    exact h1.trans_eq (by dsimp [K_sm, C_sm]; ring)
  have hΦ_split : ∀ v : ℝ, Φ v = Φ_tail v + Φ_smooth v - Φ_pole v - Φ_bd v := by
    intro v
    have h_int_v : MeasureTheory.Integrable (fun t : ℝ ↦ g t * expV t v) := by
      refine hg1.norm.mono' (hg1.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, hexp_norm t v, mul_one]
    have h_split_compl := (MeasureTheory.integral_add_compl (s := Set.Icc (-T) T) measurableSet_Icc h_int_v).symm
    have h_smooth_eq : (∫ t : ℝ, g_smooth t * expV t v) =
        ∫ t : ℝ in Set.Icc (-T) T,
          (E t * M (s t) - ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ dslope M ρ (s t))).sum) * expV t v := by
      have hind_eq : (fun t : ℝ ↦ g_smooth t * expV t v) =
          (Set.Icc (-T) T).indicator (fun t : ℝ ↦
            (E t * M (s t) - ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
              (fun ρ ↦ dslope M ρ (s t))).sum) * expV t v) := by
        ext t; dsimp [g_smooth]; by_cases ht : t ∈ Set.Icc (-T) T <;> simp [ht]
      rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Icc]
    have h_int_smooth_v : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (E t * M (s t) - ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ dslope M ρ (s t))).sum) * expV t v) (Set.Icc (-T) T) := by
      have hg_sm_v : MeasureTheory.Integrable (fun t : ℝ ↦ g_smooth t * expV t v) := by
        refine hg_smooth_int1.norm.mono' (hg_smooth_int1.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable))
          (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [norm_mul, hexp_norm t v, mul_one]
      refine hg_sm_v.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      dsimp [g_smooth]; simp [ht]
    have h_int_pole_v : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v) (Set.Icc (-T) T) := by
      have hrew : (fun t : ℝ ↦ ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v) =
          fun t : ℝ ↦ (L_int.map (fun ρ ↦
            if |ρ.im - t| ≤ 9 / 8 then (M ρ / (s t - ρ)) * expV t v else 0)).sum := by
        ext t
        rw [list_filter_map_sum_aux, ← list_map_mul_right_sum]
        congr 1; refine List.map_congr_left fun ρ _ ↦ ?_
        simp only [decide_eq_true_eq]
        split_ifs <;> ring
      rw [hrew]
      refine integrableOn_list_map_sum L_int (Set.Icc (-T) T) _ fun ρ hρ ↦ ?_
      have hρ_mem : ρ ∈ L := (List.mem_filter.mp hρ).1
      rw [ite_abs_sub_le_eq_indicator]
      have hc : Continuous (fun t : ℝ ↦ (M ρ / (s t - ρ)) * expV t v) :=
        (continuous_const.div₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
          (hs_sub_ne ρ hρ_mem)).mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      exact (hc.integrableOn_Icc).indicator measurableSet_Icc
    have h_int_bd_v : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ M (s t) / (s t - ρ))).sum * expV t v) (Set.Icc (-T) T) := by
      have hrew : (fun t : ℝ ↦ ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
            (fun ρ ↦ M (s t) / (s t - ρ))).sum * expV t v) =
          fun t : ℝ ↦ (L_bd.map (fun ρ ↦
            if |ρ.im - t| ≤ 9 / 8 then (M (s t) / (s t - ρ)) * expV t v else 0)).sum := by
        ext t
        rw [list_filter_map_sum_aux, ← list_map_mul_right_sum]
        congr 1; refine List.map_congr_left fun ρ _ ↦ ?_
        simp only [decide_eq_true_eq]
        split_ifs <;> ring
      rw [hrew]
      refine integrableOn_list_map_sum L_bd (Set.Icc (-T) T) _ fun ρ hρ ↦ ?_
      have hρ_mem : ρ ∈ L := (List.mem_filter.mp hρ).1
      rw [ite_abs_sub_le_eq_indicator]
      have hM_cont : Continuous (fun t : ℝ ↦ M (s t)) :=
        (differentiableOn_symSecondDiffKernel hη_pos).continuousOn.comp_continuous
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          (fun t ↦ by simp [s]; linarith)
      have hc : Continuous (fun t : ℝ ↦ (M (s t) / (s t - ρ)) * expV t v) :=
        (hM_cont.div₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
          (hs_sub_ne ρ hρ_mem)).mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      exact (hc.integrableOn_Icc).indicator measurableSet_Icc
    have h_Icc_eq :
        (∫ t : ℝ in Set.Icc (-T) T, g t * expV t v) =
          (∫ t : ℝ, g_smooth t * expV t v) -
            (∫ t : ℝ in Set.Icc (-T) T,
              ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v) -
            (∫ t : ℝ in Set.Icc (-T) T,
              ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map (fun ρ ↦ M (s t) / (s t - ρ))).sum * expV t v) := by
      let f1 : ℝ → ℂ := fun t ↦ (E t * M (s t) - ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
        (fun ρ ↦ dslope M ρ (s t))).sum) * expV t v
      let f2 : ℝ → ℂ := fun t ↦ ((L_int.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
        (fun ρ ↦ M ρ / (s t - ρ))).sum * expV t v
      let f3 : ℝ → ℂ := fun t ↦ ((L_bd.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
        (fun ρ ↦ M (s t) / (s t - ρ))).sum * expV t v
      have hcongr_g :
          (∫ t : ℝ in Set.Icc (-T) T, g t * expV t v) =
            ∫ t : ℝ in Set.Icc (-T) T, (f1 t - f2 t) - f3 t := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        dsimp [f1, f2, f3]
        rw [hg_decomp_pt t ht]; ring
      have hsub1 : (∫ t : ℝ in Set.Icc (-T) T, (f1 t - f2 t) - f3 t) =
          (∫ t : ℝ in Set.Icc (-T) T, f1 t - f2 t) - ∫ t : ℝ in Set.Icc (-T) T, f3 t :=
        MeasureTheory.integral_sub (h_int_smooth_v.sub h_int_pole_v) h_int_bd_v
      have hsub2 : (∫ t : ℝ in Set.Icc (-T) T, f1 t - f2 t) =
          (∫ t : ℝ in Set.Icc (-T) T, f1 t) - ∫ t : ℝ in Set.Icc (-T) T, f2 t :=
        MeasureTheory.integral_sub h_int_smooth_v h_int_pole_v
      rw [hcongr_g, hsub1, hsub2, ← h_smooth_eq]
    dsimp [Φ, Φ_tail, Φ_smooth, Φ_pole, Φ_bd]
    rw [h_split_compl, h_Icc_eq]
    ring
  -- Bound the remaining 3 pieces
  obtain ⟨htail_int, htail_le⟩ := tail_piece_L2_bound hC hX hη1 hη2 hlogDeriv hg1
  change MeasureTheory.IntegrableOn (fun v ↦ ‖Φ_tail v‖ ^ 2)
    (Set.Icc (Real.log X) (Real.log X + 2)) at htail_int
  change (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_tail v‖ ^ 2) ≤
    K_tail * η ^ 3 * (Real.log X) ^ 2 at htail_le
  have hL_int_mem : ∀ ρ ∈ L_int, ρ.re = 1 / 2 ∧ |ρ.im| ≤ X ^ 3 - 2 := by
    intro ρ hρ
    rw [List.mem_filter] at hρ
    exact ⟨(hL_mem ρ hρ.1).1, of_decide_eq_true hρ.2⟩
  have hL_int_cnt : ∀ k : ℤ,
      ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|) := by
    intro k
    have hsub : (L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
        (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length :=
      List.Sublist.length_le (List.filter_sublist.filter _)
    exact (Nat.cast_le.mpr hsub).trans (hL_cnt k)
  obtain ⟨hpole_int, hpole_le⟩ := pole_piece_L2_bound hX hη1 hη2 hC₀ hL_int_mem hL_int_cnt hPole hBucket
  change MeasureTheory.IntegrableOn (fun v ↦ ‖Φ_pole v‖ ^ 2)
    (Set.Icc (Real.log X) (Real.log X + 2)) at hpole_int
  change (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_pole v‖ ^ 2) ≤
    K_pole * η ^ 3 * (Real.log X) ^ 2 at hpole_le
  obtain ⟨hbd_int, hbd_le⟩ :=
    bd_piece_L2_bound (L_bd := L_bd) hX hη1 hη2 hC₀ hL_mem hL_cnt (by dsimp [L_bd, T])
  change MeasureTheory.IntegrableOn (fun v ↦ ‖Φ_bd v‖ ^ 2)
    (Set.Icc (Real.log X) (Real.log X + 2)) at hbd_int
  change (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_bd v‖ ^ 2) ≤
    K_bd * η ^ 3 * (Real.log X) ^ 2 at hbd_le
  have hpw_sum : ∀ v ∈ Set.Icc (Real.log X) (Real.log X + 2),
      ‖Φ v‖ ^ 2 ≤ 4 * (‖Φ_tail v‖ ^ 2 + ‖Φ_smooth v‖ ^ 2 + ‖Φ_pole v‖ ^ 2 + ‖Φ_bd v‖ ^ 2) := by
    intro v _
    have htri : ‖Φ v‖ ≤ ‖Φ_tail v‖ + ‖Φ_smooth v‖ + ‖Φ_pole v‖ + ‖Φ_bd v‖ := by
      rw [hΦ_split v]
      calc ‖Φ_tail v + Φ_smooth v - Φ_pole v - Φ_bd v‖
          ≤ ‖Φ_tail v + Φ_smooth v - Φ_pole v‖ + ‖Φ_bd v‖ := norm_sub_le _ _
        _ ≤ (‖Φ_tail v + Φ_smooth v‖ + ‖Φ_pole v‖) + ‖Φ_bd v‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((‖Φ_tail v‖ + ‖Φ_smooth v‖) + ‖Φ_pole v‖) + ‖Φ_bd v‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    have hsq1 : ‖Φ v‖ ^ 2 ≤ (‖Φ_tail v‖ + ‖Φ_smooth v‖ + ‖Φ_pole v‖ + ‖Φ_bd v‖) ^ 2 := by gcongr
    exact hsq1.trans (add4_sq_le ‖Φ_tail v‖ ‖Φ_smooth v‖ ‖Φ_pole v‖ ‖Φ_bd v‖)
  have hΦ_win_int : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖Φ v‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) :=
    (hΦ_cont.norm.pow 2).integrableOn_Icc
  have hrhs_int : MeasureTheory.IntegrableOn
      (fun v : ℝ ↦ 4 * (‖Φ_tail v‖ ^ 2 + ‖Φ_smooth v‖ ^ 2 + ‖Φ_pole v‖ ^ 2 + ‖Φ_bd v‖ ^ 2))
      (Set.Icc (Real.log X) (Real.log X + 2)) :=
    (((htail_int.add hsmooth_int).add hpole_int).add hbd_int).const_mul 4
  have hΦ_win_le :
      (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2) ≤
        4 * (K_tail + K_sm + K_pole + K_bd) * η ^ 3 * (Real.log X) ^ 2 := by
    calc (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2)
        ≤ ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2),
            4 * (‖Φ_tail v‖ ^ 2 + ‖Φ_smooth v‖ ^ 2 + ‖Φ_pole v‖ ^ 2 + ‖Φ_bd v‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hΦ_win_int hrhs_int measurableSet_Icc hpw_sum
      _ = 4 * ((∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_tail v‖ ^ 2) +
            (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_smooth v‖ ^ 2) +
            (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_pole v‖ ^ 2) +
            (∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_bd v‖ ^ 2)) := by
          rw [MeasureTheory.integral_const_mul]
          congr 1
          have h1 := MeasureTheory.integral_add ((htail_int.add hsmooth_int).add hpole_int) hbd_int
          have h2 := MeasureTheory.integral_add (htail_int.add hsmooth_int) hpole_int
          have h3 := MeasureTheory.integral_add htail_int hsmooth_int
          dsimp only [Pi.add_apply] at h1 h2
          exact h1.trans (by rw [h2, h3])
      _ ≤ 4 * (K_tail * η ^ 3 * (Real.log X) ^ 2 + K_sm * η ^ 3 * (Real.log X) ^ 2 +
            K_pole * η ^ 3 * (Real.log X) ^ 2 + K_bd * η ^ 3 * (Real.log X) ^ 2) := by
          gcongr
      _ = 4 * (K_tail + K_sm + K_pole + K_bd) * η ^ 3 * (Real.log X) ^ 2 := by ring
  calc (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2)
      ≤ (243 * Real.exp 2 * X ^ 4) *
          ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ v‖ ^ 2 := h_to_win
    _ ≤ (243 * Real.exp 2 * X ^ 4) *
          (4 * (K_tail + K_sm + K_pole + K_bd) * η ^ 3 * (Real.log X) ^ 2) := by gcongr
    _ = K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by dsimp [K]; ring

/-- **T43B.3 (Unconditional RH Sharp `O(X^4 * η^3 * (log X)^2)` Second-Difference $L^2$ Moment)**:
Wires `norm_shifted_pole_fourier_le_twelve`, `integral_Icc_norm_sq_exp_sum_le_buckets`, and
`norm_dslope_symSecondDiffKernel_le_min` (`Andrica/DirichletPolyL2.lean`) directly into
`exists_sharp_symSecondDiff_L2_of_helpers`. -/
theorem exists_sharp_symSecondDiff_L2_of_rh (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, (2 : ℝ) ^ (48 : ℕ) ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 :=
  exists_sharp_symSecondDiff_L2_of_helpers hRH
    (fun hδ hv ↦ norm_shifted_pole_fourier_le_twelve hδ hv)
    integral_Icc_norm_sq_exp_sum_le_buckets
    (fun hη0 hη hρ hs1 hs2 him ↦ norm_dslope_symSecondDiffKernel_le_min hη0 hη hρ hs1 hs2 him)

end Andrica
