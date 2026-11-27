import Andrica.LFunctionGrowth
import Andrica.JensenZeroDecomp
import Andrica.RHZeroDecomp
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Order

/-!
# Task `T44B` — Quarter-Line (`Re s = 1/4`) `logDeriv` Bounds & Safe-Cutoff Factorization Under RH

Isolated Neon proof task (`Andrica/Tasks/T44B_QuarterLineExplicit.lean`).
Adapts `Andrica/RHZeroDecomp.lean` (`T39B`) from `r_BC = 3/2` (`1/2 < σ ≤ 2`) to `r_BC = 7/4, R_BC = 29/16`
(`1/4 ≤ σ ≤ 2`), proving:
1. Pointwise `O(log(5 + |t|))` bounds on `logDeriv (entireL 1)` along BOTH `Re s = 1/4` and `Re s = 2`,
2. Exact strip factorization `entireL 1 w = G w * (L.map (w - ·)).prod` on `[1/4, 2] × [-T', T']`
   at a pigeonhole-selected cutoff height `T' ∈ [T, T + 1]` avoiding all critical-line zeros so
   `‖logDeriv (entireL 1) (x ± T' * I)‖ ≤ C₁ * (log (6 + T))^2` across `x ∈ [1/4, 2]`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
Read `research/mathlib_kb/14_wave11_quarter_line_residue_selberg.md` and `Andrica/RHZeroDecomp.lean` first!
-/

namespace Andrica

set_option linter.concreteInstances false

section Helpers

open Filter Topology

private lemma analyticOrderAt_ne_top_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {z₀ : ℂ} (hz₀ : g z₀ ≠ 0) (z : ℂ) : analyticOrderAt g z ≠ ⊤ := by
  intro htop
  have hev : g =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have han : AnalyticOnNhd ℂ g Set.univ := fun w _ ↦ hg.analyticAt w
  have hzero : Set.EqOn g 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) hev
  exact hz₀ (hzero (Set.mem_univ z₀))

private lemma meromorphicOrderAt_ne_top_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {z₀ : ℂ} (hz₀ : g z₀ ≠ 0) (z : ℂ) : meromorphicOrderAt g z ≠ ⊤ := by
  rw [(hg.analyticAt z).meromorphicOrderAt_eq]
  simpa using analyticOrderAt_ne_top_of_entire hg hz₀ z

private lemma differentiable_list_prod (L : List ℂ) :
    Differentiable ℂ (fun w ↦ (L.map (fun ρ ↦ w - ρ)).prod) := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (differentiable_id.sub_const ρ).mul ih

private lemma analyticOrderAt_list_prod_ne_top {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {z₀ : ℂ} (hz₀ : G z₀ ≠ 0) (L : List ℂ) (z : ℂ) :
    analyticOrderAt (fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod) z ≠ ⊤ := by
  induction L with
  | nil => simpa using analyticOrderAt_ne_top_of_entire hG hz₀ z
  | cons ρ L ih =>
    have hfun : (fun w ↦ G w * ((ρ :: L).map (fun r ↦ w - r)).prod) =
        (fun w ↦ w - ρ) * (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) := by
      ext w
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply]
      ring
    rw [hfun, analyticOrderAt_mul (by fun_prop)]
    · refine WithTop.add_ne_top.mpr ⟨?_, ih⟩
      exact analyticOrderAt_ne_top_of_entire (g := fun w : ℂ ↦ w - ρ) (by fun_prop)
        (show (fun w : ℂ ↦ w - ρ) (ρ + 1) ≠ 0 by simp) z
    · exact (hG.fun_mul (differentiable_list_prod L)).analyticAt z

private lemma divisor_linear_factor_mem (ρ : ℂ) {CB : Set ℂ} (hρ : ρ ∈ CB) :
    ∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB u = 1 := by
  have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - ρ) Set.univ := fun w _ ↦ by fun_prop
  refine (finsum_eq_single _ ρ ?_).trans ?_
  · intro u hu
    by_cases huCB : u ∈ CB
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (han.mono (Set.subset_univ CB)) huCB]
      have hne : (fun w : ℂ ↦ w - ρ) u ≠ 0 := sub_ne_zero.mpr hu
      rw [(han u (Set.mem_univ u)).analyticOrderAt_eq_zero.mpr hne]
      simp
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huCB
  · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (han.mono (Set.subset_univ CB)) hρ]
    have h1 : analyticOrderAt (fun w : ℂ ↦ w - ρ) ρ = 1 :=
      (han ρ (Set.mem_univ ρ)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp) (by simp)
    rw [h1]
    simp

private lemma divisor_linear_factor_notMem (ρ : ℂ) {CB : Set ℂ} (hρ : ρ ∉ CB) :
    ∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB u = 0 := by
  have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - ρ) Set.univ := fun w _ ↦ by fun_prop
  have hzero : ∀ u, MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB u = 0 := by
    intro u
    by_cases huCB : u ∈ CB
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (han.mono (Set.subset_univ CB)) huCB]
      have hu : u ≠ ρ := fun h ↦ hρ (h ▸ huCB)
      rw [(han u (Set.mem_univ u)).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hu)]
      simp
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huCB
  simp [hzero]

private lemma sum_divisor_entireL_le
    (hUpper : ∀ s : ℂ, 1 / 16 ≤ s.re →
      ‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ 33 * (‖s‖ + 1) ^ 2)
    (hLower : ∀ t : ℝ,
      (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖)
    (t : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor (entireL (1 : DirichletCharacter ℂ 1))
        (Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (15 / 8)) u : ℤ) : ℝ) ≤
      (5 / Real.log (31 / 30)) * Real.log (5 + |t|) := by
  let f := entireL (1 : DirichletCharacter ℂ 1)
  let c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  let M : ℝ := 33 * (5 + |t|) ^ 2
  have h1f : AnalyticOnNhd ℂ f (Metric.closedBall c |(31 / 16 : ℝ)|) :=
    analyticOnNhd_entireL 1 _
  have hfc_low : (1 / 2 : ℝ) ≤ ‖f c‖ := hLower t
  have h2f : f c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hfc_low)
  have hM1 : 1 ≤ M := by
    have : (5 : ℝ) ≤ 5 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    dsimp [M]
    nlinarith
  have f_bound : ∀ z ∈ Metric.sphere c |(31 / 16 : ℝ)|, ‖f z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16), Metric.mem_sphere, dist_eq_norm] at hz
    have hre : 1 / 16 ≤ z.re := by
      have h1 : |z.re - 2| ≤ 31 / 16 := by
        have := Complex.abs_re_le_norm (z - c)
        simpa [c] using this.trans hz.le
      linarith [(abs_le.mp h1).1]
    have hnorm_c : ‖c‖ ≤ 2 + |t| := by
      calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 2 + |t| := by simp [Complex.norm_real]
    have hnorm_z : ‖z‖ + 1 ≤ 5 + |t| := by
      calc ‖z‖ + 1 = ‖(z - c) + c‖ + 1 := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ + 1 := by linarith [norm_add_le (z - c) c]
        _ ≤ 31 / 16 + (2 + |t|) + 1 := by linarith [hz.le, hnorm_c]
        _ ≤ 5 + |t| := by linarith
    have hz_nonneg : 0 ≤ ‖z‖ + 1 := by positivity
    calc ‖f z‖ ≤ 33 * (‖z‖ + 1) ^ 2 := hUpper z hre
      _ ≤ 33 * (5 + |t|) ^ 2 := by gcongr
  have hj := AnalyticOnNhd.sum_divisor_le
    (r := (15 / 8 : ℝ)) (R := (31 / 16 : ℝ)) (M := M) (c := c) (f := f)
    (by norm_num) (by norm_num) hM1 h1f h2f f_bound
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)] at hj
  have hlog_div : Real.log ((31 / 16 : ℝ) / (15 / 8)) = Real.log (31 / 30) := by norm_num
  have hlog_pos : 0 < Real.log (31 / 30) := Real.log_pos (by norm_num)
  have h5t_ge : (5 : ℝ) ≤ 5 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have h5t_pos : 0 < 5 + |t| := by linarith
  have hratio_le : M / ‖f c‖ ≤ (5 + |t|) ^ 5 := by
    have h1 : M / ‖f c‖ ≤ M / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hfc_low
    have h2 : M / (1 / 2) = 66 * (5 + |t|) ^ 2 := by dsimp [M]; ring
    have h3 : (66 : ℝ) ≤ (5 + |t|) ^ 3 := by nlinarith
    calc M / ‖f c‖ ≤ 66 * (5 + |t|) ^ 2 := h1.trans_eq h2
      _ ≤ (5 + |t|) ^ 3 * (5 + |t|) ^ 2 := by gcongr
      _ = (5 + |t|) ^ 5 := by ring
  have hlog_num : Real.log (M / ‖f c‖) ≤ 5 * Real.log (5 + |t|) := by
    have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr h2f
    have hratio_pos : 0 < M / ‖f c‖ := div_pos (by positivity) hfc_pos
    calc Real.log (M / ‖f c‖) ≤ Real.log ((5 + |t|) ^ 5) := Real.log_le_log hratio_pos hratio_le
      _ = 5 * Real.log (5 + |t|) := by rw [Real.log_pow]; ring
  rw [hlog_div] at hj
  calc ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c (15 / 8)) u : ℤ) : ℝ)
      ≤ Real.log (M / ‖f c‖) / Real.log (31 / 30) := hj
    _ ≤ (5 * Real.log (5 + |t|)) / Real.log (31 / 30) :=
        div_le_div_of_nonneg_right hlog_num hlog_pos.le
    _ = (5 / Real.log (31 / 30)) * Real.log (5 + |t|) := by ring

private lemma extract_zeros_aux :
    ∀ (N : ℕ) (g : ℂ → ℂ), Differentiable ℂ g → g 2 ≠ 0 →
      ∀ (R₀ : ℝ) (S : Set ℂ), S ⊆ Metric.closedBall (0 : ℂ) R₀ →
        (∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀) u) ≤ (N : ℤ) →
        ∃ (L : List ℂ) (G : ℂ → ℂ),
          Differentiable ℂ G ∧
          (∀ ρ ∈ L, ρ ∈ S) ∧
          (∀ w ∈ S, G w ≠ 0) ∧
          (∀ w : ℂ, g w = G w * (L.map (fun ρ ↦ w - ρ)).prod) := by
  intro N
  induction N with
  | zero =>
    intro g hg hg2 R₀ S hS hsum
    refine ⟨[], g, hg, by simp, ?_, by simp⟩
    intro w hw hgw
    have hwB : w ∈ Metric.closedBall (0 : ℂ) R₀ := hS hw
    have han : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) R₀) :=
      fun z _ ↦ hg.analyticAt z
    have hne_top : analyticOrderAt g w ≠ ⊤ := analyticOrderAt_ne_top_of_entire hg hg2 w
    have hne_zero : analyticOrderAt g w ≠ 0 :=
      (hg.analyticAt w).analyticOrderAt_ne_zero.mpr hgw
    have hdiv_ge : 1 ≤ MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀) w := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hwB]
      lift analyticOrderAt g w to ℕ using hne_top with n hn
      have hn0 : n ≠ 0 := by
        intro h0
        exact hne_zero (by simp [h0])
      simpa using Nat.one_le_iff_ne_zero.mpr hn0
    have hfin : Function.HasFiniteSupport (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀)) :=
      (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀)).finiteSupport
        (isCompact_closedBall 0 R₀)
    have hle := single_le_finsum w hfin (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han)
    omega
  | succ N ih =>
    intro g hg hg2 R₀ S hS hsum
    by_cases hno : ∀ w ∈ S, g w ≠ 0
    · exact ⟨[], g, hg, by simp, hno, by simp⟩
    · push Not at hno
      obtain ⟨ρ₀, hρ₀S, hρ₀_zero⟩ := hno
      let g₁ : ℂ → ℂ := dslope g ρ₀
      have hg₁ : Differentiable ℂ g₁ := by
        rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope (c := ρ₀) (s := Set.univ) Filter.univ_mem).mpr
          hg.differentiableOn
      have hfac : ∀ w : ℂ, g w = (w - ρ₀) * g₁ w := by
        intro w
        have := sub_smul_dslope_of_zero hρ₀_zero w
        rw [smul_eq_mul] at this
        exact this.symm
      have hg₁2 : g₁ 2 ≠ 0 := by
        intro h0
        apply hg2
        rw [hfac 2, h0, mul_zero]
      let B₀ := Metric.closedBall (0 : ℂ) R₀
      have hdiv_eq : MeromorphicOn.divisor g B₀ =
          MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀ + MeromorphicOn.divisor g₁ B₀ := by
        have hfun : g = fun w ↦ (w - ρ₀) * g₁ w := funext hfac
        rw [hfun]
        refine MeromorphicOn.divisor_fun_mul
          (fun z _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
          (fun z _ ↦ (hg₁.analyticAt z).meromorphicAt)
          (fun z _ ↦ meromorphicOrderAt_ne_top_of_entire (g := fun w : ℂ ↦ w - ρ₀)
            (by fun_prop) (show (fun w : ℂ ↦ w - ρ₀) (ρ₀ + 1) ≠ 0 by simp) z)
          (fun z _ ↦ meromorphicOrderAt_ne_top_of_entire hg₁ hg₁2 z)
      have hfin1 : Function.HasFiniteSupport (MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀) :=
        (MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀).finiteSupport (isCompact_closedBall 0 R₀)
      have hfin2 : Function.HasFiniteSupport (MeromorphicOn.divisor g₁ B₀) :=
        (MeromorphicOn.divisor g₁ B₀).finiteSupport (isCompact_closedBall 0 R₀)
      have hsum_eq : ∑ᶠ u, MeromorphicOn.divisor g B₀ u =
          1 + ∑ᶠ u, MeromorphicOn.divisor g₁ B₀ u := by
        rw [hdiv_eq]
        change ∑ᶠ u, (MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀ u + MeromorphicOn.divisor g₁ B₀ u) = _
        rw [finsum_add_distrib hfin1 hfin2, divisor_linear_factor_mem ρ₀ (hS hρ₀S)]
      have hsum₁ : ∑ᶠ u, MeromorphicOn.divisor g₁ B₀ u ≤ (N : ℤ) := by
        have hsum' : ∑ᶠ u, MeromorphicOn.divisor g B₀ u ≤ (N : ℤ) + 1 := by
          simpa [Nat.cast_succ] using hsum
        linarith
      obtain ⟨L₁, G, hG, hL₁S, hG_ne, hprod⟩ := ih g₁ hg₁ hg₁2 R₀ S hS hsum₁
      refine ⟨ρ₀ :: L₁, G, hG, ?_, hG_ne, ?_⟩
      · intro ρ hρ
        rcases List.mem_cons.mp hρ with rfl | hρ'
        · exact hρ₀S
        · exact hL₁S ρ hρ'
      · intro w
        rw [hfac w, hprod w, List.map_cons, List.prod_cons]
        ring

private lemma list_filter_length_le_sum_divisor (L : List ℂ)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) {z₀ : ℂ} (hz₀ : G z₀ ≠ 0)
    (CB : Set ℂ) (hCB : IsCompact CB) [DecidablePred (· ∈ CB)] :
    ((L.filter (fun ρ ↦ decide (ρ ∈ CB))).length : ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod) CB u := by
  have hsum_eq :
      ∑ᶠ u, MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod) CB u =
        ((L.filter (fun ρ ↦ decide (ρ ∈ CB))).length : ℤ) + ∑ᶠ u, MeromorphicOn.divisor G CB u := by
    induction L with
    | nil => simp
    | cons ρ L ih =>
      have hfun : (fun w ↦ G w * ((ρ :: L).map (fun r ↦ w - r)).prod) =
          fun w ↦ (w - ρ) * (G w * (L.map (fun r ↦ w - r)).prod) := by
        ext w
        simp only [List.map_cons, List.prod_cons]
        ring
      have hdiv : MeromorphicOn.divisor (fun w ↦ G w * ((ρ :: L).map (fun r ↦ w - r)).prod) CB =
          MeromorphicOn.divisor (fun w ↦ w - ρ) CB +
            MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB := by
        rw [hfun]
        refine MeromorphicOn.divisor_fun_mul
          (fun z _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
          (fun z _ ↦ ((hG.fun_mul (differentiable_list_prod L)).analyticAt z).meromorphicAt)
          (fun z _ ↦ meromorphicOrderAt_ne_top_of_entire (g := fun w : ℂ ↦ w - ρ)
            (by fun_prop) (show (fun w : ℂ ↦ w - ρ) (ρ + 1) ≠ 0 by simp) z)
          (fun z _ ↦ by
            rw [((hG.fun_mul (differentiable_list_prod L)).analyticAt z).meromorphicOrderAt_eq]
            simpa using analyticOrderAt_list_prod_ne_top hG hz₀ L z)
      have hfin1 : Function.HasFiniteSupport (MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB) :=
        (MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB).finiteSupport hCB
      have hfin2 : Function.HasFiniteSupport
          (MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB) :=
        (MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB).finiteSupport hCB
      rw [hdiv]
      change ∑ᶠ u, (MeromorphicOn.divisor (fun w ↦ w - ρ) CB u +
          MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB u) = _
      rw [finsum_add_distrib hfin1 hfin2, ih]
      by_cases hρ : ρ ∈ CB
      · rw [divisor_linear_factor_mem ρ hρ]
        simp [hρ]
        ring
      · rw [divisor_linear_factor_notMem ρ hρ]
        simp [hρ]
  have hanG : AnalyticOnNhd ℂ G CB := fun z _ ↦ hG.analyticAt z
  have hG_nonneg : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor G CB u :=
    finsum_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hanG)
  linarith

private lemma list_filter_length_mono {α : Type*} (L : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun x hx ↦ hpq x (List.mem_cons_of_mem a hx))
    by_cases hp : p a = true
    · have hq : q a = true := hpq a (List.mem_cons_self) hp
      simp [hp, hq]
      omega
    · have hp_false : p a = false := Bool.eq_false_iff.mpr hp
      cases hq : q a
      · simp [hp_false, hq, ih']
      · simp [hp_false, hq]
        omega

private lemma list_prod_filter_partition (L : List ℂ) (p : ℂ → Bool) (φ : ℂ → ℂ) :
    (L.map φ).prod = ((L.filter p).map φ).prod * ((L.filter (fun x ↦ !p x)).map φ).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hpa : p a
    · simp [hpa, ih]
      ring
    · simp [hpa, ih]
      ring

private lemma list_prod_ne_zero {L : List ℂ} (hL : ∀ x ∈ L, x ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hL a List.mem_cons_self)
      (ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)))

private lemma logDeriv_list_prod (L : List ℂ) (s : ℂ) (hs : ∀ ρ ∈ L, s - ρ ≠ 0) :
    logDeriv (fun w ↦ (L.map (fun ρ ↦ w - ρ)).prod) s = (L.map (fun ρ ↦ (s - ρ)⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hρ : s - ρ ≠ 0 := hs ρ (List.mem_cons_self)
    have hsL : ∀ r ∈ L, s - r ≠ 0 := fun r hr ↦ hs r (List.mem_cons_of_mem ρ hr)
    have hprod_ne : (L.map (fun r ↦ s - r)).prod ≠ 0 := by
      refine list_prod_ne_zero ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact hsL r hr
    have hfun : (fun w ↦ ((ρ :: L).map (fun r ↦ w - r)).prod) =
        (fun w ↦ w - ρ) * (fun w ↦ (L.map (fun r ↦ w - r)).prod) := by
      ext w
      simp [List.map_cons, List.prod_cons]
    rw [hfun, logDeriv_mul s hρ hprod_ne (by fun_prop) ((differentiable_list_prod L).differentiableAt)]
    rw [ih hsL, List.map_cons, List.sum_cons]
    congr 1
    rw [logDeriv_apply]
    have hd : deriv (fun w : ℂ ↦ w - ρ) s = 1 := by simp
    rw [hd, one_div]

private lemma norm_list_prod_ge (L : List ℂ) (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ L, r ≤ ‖f x‖) :
    r ^ L.length ≤ ‖(L.map f).prod‖ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    have ha : r ≤ ‖f a‖ := h a (List.mem_cons_self)
    have hL : r ^ L.length ≤ ‖(L.map f).prod‖ := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    exact mul_le_mul ha hL (pow_nonneg hr L.length) (norm_nonneg _)

private lemma norm_list_prod_le (L : List ℂ) (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ L, ‖f x‖ ≤ r) :
    ‖(L.map f).prod‖ ≤ r ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    have ha : ‖f a‖ ≤ r := h a (List.mem_cons_self)
    have hL : ‖(L.map f).prod‖ ≤ r ^ L.length := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    exact mul_le_mul ha hL (norm_nonneg _) hr

private lemma norm_list_map_sum_le (L : List ℂ) (f : ℂ → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (h : ∀ x ∈ L, ‖f x‖ ≤ M) :
    ‖(L.map f).sum‖ ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : ‖f a‖ ≤ M := h a List.mem_cons_self
    have hL : ‖(L.map f).sum‖ ≤ (L.length : ℝ) * M :=
      ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    calc ‖f a + (L.map f).sum‖ ≤ ‖f a‖ + ‖(L.map f).sum‖ := norm_add_le _ _
      _ ≤ M + (L.length : ℝ) * M := add_le_add ha hL
      _ = ((L.length : ℝ) + 1) * M := by ring

private lemma list_filter_or_length_le {α : Type*} (L : List α) (p q : α → Bool) :
    (L.filter (fun x ↦ p x || q x)).length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hpa : p a <;> cases hqa : q a <;> simp [hpa, hqa] <;> omega

private lemma exists_safe_cutoff_in_unit_interval (S : List ℝ) (T : ℝ) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      ∀ a ∈ S, 1 / (2 * ((S.length : ℝ) + 1)) ≤ |a - T'| := by
  classical
  let M : ℕ := S.length
  let δ : ℝ := 1 / ((M : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let T_j : ℕ → ℝ := fun j ↦ T + ((j : ℝ) + 1 / 2) * δ
  let bad_of : ℝ → Finset ℕ := fun a ↦
    (Finset.range (M + 1)).filter (fun j ↦ |a - T_j j| < δ / 2)
  have hbad_le_one : ∀ a : ℝ, (bad_of a).card ≤ 1 := by
    intro a
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    by_contra hne
    have hdiff_abs : δ ≤ |T_j j₁ - T_j j₂| := by
      have h1 : T_j j₁ - T_j j₂ = ((j₁ : ℝ) - (j₂ : ℝ)) * δ := by
        dsimp [T_j]
        ring
      have hge1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hcast : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hcast : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      rw [h1, abs_mul, abs_of_pos hδ_pos]
      calc δ = 1 * δ := (one_mul δ).symm
        _ ≤ |(j₁ : ℝ) - (j₂ : ℝ)| * δ := mul_le_mul_of_nonneg_right hge1 hδ_pos.le
    have htri : |T_j j₁ - T_j j₂| ≤ |a - T_j j₁| + |a - T_j j₂| := by
      calc |T_j j₁ - T_j j₂| = |-(a - T_j j₁) + (a - T_j j₂)| := by ring_nf
        _ ≤ |-(a - T_j j₁)| + |a - T_j j₂| := abs_add_le _ _
        _ = |a - T_j j₁| + |a - T_j j₂| := by rw [abs_neg]
    linarith [hj₁.2, hj₂.2]
  let bad : Finset ℕ := S.toFinset.biUnion bad_of
  have hbad_card : bad.card ≤ M := by
    have h1 : bad.card ≤ S.toFinset.card * 1 :=
      Finset.card_biUnion_le_card_mul S.toFinset bad_of 1 (fun a _ ↦ hbad_le_one a)
    have h2 : S.toFinset.card ≤ S.length := List.toFinset_card_le S
    dsimp [M]
    omega
  have hex : ∃ j ∈ Finset.range (M + 1), j ∉ bad := by
    by_contra hno
    push Not at hno
    have hsub : Finset.range (M + 1) ⊆ bad := hno
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  obtain ⟨j, hj_range, hj_not_bad⟩ := hex
  rw [Finset.mem_range] at hj_range
  refine ⟨T_j j, ?_, ?_, ?_⟩
  · dsimp [T_j]
    have : 0 ≤ ((j : ℝ) + 1 / 2) * δ := by positivity
    linarith
  · dsimp [T_j]
    have hj_le : (j : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp hj_range
    have hle1 : ((j : ℝ) + 1 / 2) * δ ≤ 1 := by
      calc ((j : ℝ) + 1 / 2) * δ
          ≤ ((M : ℝ) + 1) * δ := by gcongr; linarith
        _ = 1 := by dsimp [δ]; field_simp
    linarith
  · intro a ha
    have hnot : j ∉ bad_of a := by
      intro hmem
      exact hj_not_bad (Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha, hmem⟩)
    have hge : δ / 2 ≤ |a - T_j j| := by
      by_contra hlt
      push Not at hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_range, hlt⟩)
    have heq : δ / 2 = 1 / (2 * ((S.length : ℝ) + 1)) := by
      dsimp [δ, M]
      field_simp
    exact heq ▸ hge

private lemma exists_quarterLine_local_decomp_of_rh (hRH : RiemannHypothesis) :
    let C₀ : ℝ := 5 / Real.log (31 / 30)
    let R_BC : ℝ := 29 / 16
    let r_BC : ℝ := 7 / 4
    let K_BC : ℝ := 4 * (R_BC + r_BC) / (R_BC - r_BC) ^ 2
    let C₁' : ℝ := K_BC * (5 + C₀ * Real.log 64)
    ∀ T : ℝ, 2 ≤ T →
      ∃ (L : List ℂ) (G : ℂ → ℂ),
        Differentiable ℂ G ∧
        (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 3) ∧
        (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -(T + 1) ≤ w.im → w.im ≤ T + 1 → G w ≠ 0) ∧
        (∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w = G w * (L.map (fun ρ ↦ w - ρ)).prod) ∧
        (∀ k : ℤ,
          ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
            C₀ * Real.log (5 + |(k : ℝ)|)) ∧
        (∀ t : ℝ,
          ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).length : ℝ) ≤
            C₀ * Real.log (5 + |t|)) ∧
        (∀ σ t : ℝ, 1 / 4 ≤ σ → σ ≤ 2 → -(T + 1) ≤ t → t ≤ T + 1 →
          (∀ ρ ∈ L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8),
            ((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0) →
          ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I) +
              ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
                (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum‖ ≤
            C₁' * Real.log (5 + |t|)) := by
  classical
  intro C₀ R_BC r_BC K_BC C₁' T hT
  have hUpper : ∀ s : ℂ, 1 / 16 ≤ s.re →
      ‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ 33 * (‖s‖ + 1) ^ 2 :=
    fun _ hs ↦ norm_entireL_one_le_of_re_ge hs
  have hLower : ∀ t : ℝ,
      (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
    half_le_norm_entireL_one_vertical_two
  have hK_BC : 0 < K_BC := by dsimp [K_BC, R_BC, r_BC]; positivity
  let f := entireL (1 : DirichletCharacter ℂ 1)
  have hf_diff : Differentiable ℂ f := differentiable_entireL 1
  have hf2 : f 2 ≠ 0 := by
    have hlow := hLower 0
    have h2 : (2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 2 := by simp
    rw [h2] at hlow
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlow)
  let K_T1 : Set ℂ := {w : ℂ | w.re = 1 / 2 ∧ |w.im| ≤ T + 3}
  let B₀ : Set ℂ := Metric.closedBall (0 : ℂ) (T + 4)
  have hKT_sub : K_T1 ⊆ B₀ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre_im : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [← hre_im]
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |w.re| + |w.im| := by simp [Complex.norm_real]
      _ ≤ 1 / 2 + (T + 3) := by
          rw [hw.1]
          have : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
          linarith [hw.2]
      _ ≤ T + 4 := by linarith
  let N : ℕ := (∑ᶠ u, MeromorphicOn.divisor f B₀ u).toNat
  have hN : ∑ᶠ u, MeromorphicOn.divisor f B₀ u ≤ (N : ℤ) := Int.self_le_toNat _
  obtain ⟨L, G, hG_diff, hL_KT, hG_ne_KT, hf_eq⟩ :=
    extract_zeros_aux N f hf_diff hf2 (T + 4) K_T1 hKT_sub hN
  have hG2 : G 2 ≠ 0 := by
    intro h0
    apply hf2
    rw [hf_eq 2, h0, zero_mul]
  have h_f_zero_re_ge : ∀ w : ℂ, 1 / 8 ≤ w.re → f w = 0 → w.re = 1 / 2 := by
    intro w hre_ge hfw
    by_contra hne_half
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · have hw1 : w ≠ 1 := by
        intro h1
        rw [h1, Complex.one_re] at hlt
        linarith
      have hL_zero : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) w = 0 := by
        have hdef : f w = (w - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) w := by
          dsimp [f, entireL]
          simp only [↓reduceIte]
          dsimp [DirichletCharacter.LFunctionTrivChar₁]
          rw [Function.update_of_ne hw1]
        rw [hdef, mul_eq_zero] at hfw
        exact hfw.resolve_left (sub_ne_zero.mpr hw1)
      have hz : riemannZeta w = 0 := by
        simpa [DirichletCharacter.LFunction_modOne_eq] using hL_zero
      have htriv : ¬∃ n : ℕ, w = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, rfl⟩
        have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact hne_half (hRH w hz htriv hw1)
    · exact entireL_one_ne_zero_of_rh hRH hgt hfw
  refine ⟨L, G, hG_diff, hL_KT, ?_, hf_eq, ?_, ?_, ?_⟩
  · -- G is non-vanishing on [1/4, 2] × [-(T+1), T+1]
    intro w hw_re_lo _ hw_im_lo hw_im_hi hGw
    have hfw : f w = 0 := by rw [hf_eq w, hGw, zero_mul]
    have hw_re : w.re = 1 / 2 := h_f_zero_re_ge w (by linarith) hfw
    have hw_im : |w.im| ≤ T + 3 := by
      have : |w.im| ≤ T + 1 := abs_le.mpr ⟨hw_im_lo, hw_im_hi⟩
      linarith
    exact hG_ne_KT w ⟨hw_re, hw_im⟩ hGw
  · -- Unit vertical bucket bound
    intro k
    let c_k : ℂ := (2 : ℂ) + (k : ℂ) * Complex.I
    let CB_k : Set ℂ := Metric.closedBall c_k (15 / 8)
    have h_sub_bucket : ∀ ρ ∈ L,
        decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) = true →
        decide (ρ ∈ CB_k) = true := by
      intro ρ hρL hρk
      rw [decide_eq_true_eq] at hρk ⊢
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hre : ρ.re = 1 / 2 := (hL_KT ρ hρL).1
      have hsq : ‖ρ - c_k‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_diff : (ρ - c_k).re = -3 / 2 := by simp [c_k, hre]; ring
        have him_diff : (ρ - c_k).im = ρ.im - (k : ℝ) := by simp [c_k]
        rw [hre_diff, him_diff]
        have h0 : 0 ≤ ρ.im - (k : ℝ) := sub_nonneg.mpr hρk.1
        have h1 : ρ.im - (k : ℝ) < 1 := sub_lt_iff_lt_add'.mpr hρk.2
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have hlen1 : (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
        (L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length :=
      list_filter_length_mono L _ _ h_sub_bucket
    have hlen2 : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length : ℤ) ≤
        ∑ᶠ u, MeromorphicOn.divisor f CB_k u := by
      have hfun : f = fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod := funext hf_eq
      rw [hfun]
      exact list_filter_length_le_sum_divisor L hG_diff hG2 CB_k (isCompact_closedBall c_k (15 / 8))
    have hlen3 := sum_divisor_entireL_le hUpper hLower (k : ℝ)
    have hlen1' : ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        ((L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length : ℝ) := by exact_mod_cast hlen1
    have hlen2' : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length : ℝ) ≤
        ((∑ᶠ u, MeromorphicOn.divisor f CB_k u : ℤ) : ℝ) := by exact_mod_cast hlen2
    exact hlen1'.trans (hlen2'.trans (by simpa [c_k, CB_k, C₀] using hlen3))
  · -- Near-pole length bound for all t
    intro t
    let c_t : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    let CB_t : Set ℂ := Metric.closedBall c_t (15 / 8)
    let p_near : ℂ → Bool := fun ρ ↦ decide (|ρ.im - t| ≤ 9 / 8)
    have h_sub : ∀ ρ ∈ L, p_near ρ = true → decide (ρ ∈ CB_t) = true := by
      intro ρ hρL hpn
      rw [decide_eq_true_eq] at hpn ⊢
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hre : ρ.re = 1 / 2 := (hL_KT ρ hρL).1
      have hsq : ‖ρ - c_t‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_diff : (ρ - c_t).re = -3 / 2 := by simp [c_t, hre]; ring
        have him_diff : (ρ - c_t).im = ρ.im - t := by simp [c_t]
        rw [hre_diff, him_diff]
        have him_sq : (ρ.im - t) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs (ρ.im - t)]
          nlinarith [abs_nonneg (ρ.im - t)]
        linarith
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have h1 : (L.filter p_near).length ≤ (L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length :=
      list_filter_length_mono L p_near _ h_sub
    have h2 : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℤ) ≤
        ∑ᶠ u, MeromorphicOn.divisor f CB_t u := by
      have hfun : f = fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod := funext hf_eq
      rw [hfun]
      exact list_filter_length_le_sum_divisor L hG_diff hG2 CB_t (isCompact_closedBall c_t (15 / 8))
    have h3 := sum_divisor_entireL_le hUpper hLower t
    have h1' : ((L.filter p_near).length : ℝ) ≤
        ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℝ) := by exact_mod_cast h1
    have h2' : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℝ) ≤
        ((∑ᶠ u, MeromorphicOn.divisor f CB_t u : ℤ) : ℝ) := by exact_mod_cast h2
    exact h1'.trans (h2'.trans (by simpa [c_t, CB_t, C₀] using h3))
  · -- Local pole-subtracted Borel–Carathéodory bound for 1/4 ≤ σ ≤ 2, -(T+1) ≤ t ≤ T+1
    intro σ t hσ_lo hσ_hi ht_lo ht_hi hs_ne_ρ
    let c_t : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let p_near : ℂ → Bool := fun ρ ↦ decide (|ρ.im - t| ≤ 9 / 8)
    let L_near := L.filter p_near
    let L_far := L.filter (fun ρ ↦ !p_near ρ)
    let H_t : ℂ → ℂ := fun w ↦ G w * (L_far.map (fun ρ ↦ w - ρ)).prod
    have hH_diff : Differentiable ℂ H_t := hG_diff.mul (differentiable_list_prod L_far)
    have hf_H : ∀ w : ℂ, f w = H_t w * (L_near.map (fun ρ ↦ w - ρ)).prod := by
      intro w
      rw [hf_eq w, list_prod_filter_partition L p_near (fun ρ ↦ w - ρ)]
      dsimp [H_t, L_near, L_far]
      ring
    have h_f_zero_re : ∀ w ∈ Metric.closedBall c_t (15 / 8), f w = 0 → w.re = 1 / 2 := by
      intro w hw hfw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hre_ge : 1 / 8 ≤ w.re := by
        have h1 : |w.re - 2| ≤ 15 / 8 := by
          have := Complex.abs_re_le_norm (w - c_t)
          simpa [c_t] using this.trans hw
        linarith [(abs_le.mp h1).1]
      exact h_f_zero_re_ge w hre_ge hfw
    have hH_ne : ∀ w ∈ Metric.closedBall c_t (15 / 8), H_t w ≠ 0 := by
      intro w hw hHw
      have hfw : f w = 0 := by rw [hf_H w, hHw, zero_mul]
      have hw_re : w.re = 1 / 2 := h_f_zero_re w hw hfw
      have hw_im : |w.im| ≤ T + 3 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have h1 : |w.im - t| ≤ 15 / 8 := by
          have := Complex.abs_im_le_norm (w - c_t)
          simpa [c_t] using this.trans hw
        have ht_abs : |t| ≤ T + 1 := abs_le.mpr ⟨ht_lo, ht_hi⟩
        calc |w.im| = |(w.im - t) + t| := by ring_nf
          _ ≤ |w.im - t| + |t| := abs_add_le _ _
          _ ≤ 15 / 8 + (T + 1) := add_le_add h1 ht_abs
          _ ≤ T + 3 := by linarith
      have hw_KT : w ∈ K_T1 := ⟨hw_re, hw_im⟩
      have hGw_ne : G w ≠ 0 := hG_ne_KT w hw_KT
      have hfar_zero : (L_far.map (fun ρ ↦ w - ρ)).prod = 0 := by
        dsimp [H_t] at hHw
        rw [mul_eq_zero] at hHw
        exact hHw.resolve_left hGw_ne
      rw [List.prod_eq_zero_iff, List.mem_map] at hfar_zero
      obtain ⟨ρ, hρ_far, hρ_eq⟩ := hfar_zero
      have hw_eq_ρ : w = ρ := sub_eq_zero.mp hρ_eq
      rw [← hw_eq_ρ] at hρ_far
      have hρ_not_near : ¬(|w.im - t| ≤ 9 / 8) := by
        have := (List.mem_filter.mp hρ_far).2
        simpa [p_near] using this
      have him_gt : 9 / 8 < |w.im - t| := lt_of_not_ge hρ_not_near
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hsq : (15 / 8 : ℝ) ^ 2 < ‖w - c_t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_diff : (w - c_t).re = -3 / 2 := by simp [c_t, hw_re]; ring
        have him_diff : (w - c_t).im = w.im - t := by simp [c_t]
        rw [hre_diff, him_diff]
        have him_sq : (9 / 8 : ℝ) ^ 2 < (w.im - t) ^ 2 := by
          rw [← sq_abs (w.im - t)]
          nlinarith
        linarith
      have hsq_le : ‖w - c_t‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by nlinarith [norm_nonneg (w - c_t)]
      linarith
    have hL_near_ball : ∀ ρ ∈ L_near, ρ ∈ Metric.closedBall c_t (15 / 8) := by
      intro ρ hρ
      have hρL : ρ ∈ L := (List.mem_filter.mp hρ).1
      have hρ_near : |ρ.im - t| ≤ 9 / 8 := by
        simpa [p_near] using (List.mem_filter.mp hρ).2
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hre : ρ.re = 1 / 2 := (hL_KT ρ hρL).1
      have hsq : ‖ρ - c_t‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_diff : (ρ - c_t).re = -3 / 2 := by simp [c_t, hre]; ring
        have him_diff : (ρ - c_t).im = ρ.im - t := by simp [c_t]
        rw [hre_diff, him_diff]
        have him_sq : (ρ.im - t) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs (ρ.im - t)]
          nlinarith [abs_nonneg (ρ.im - t)]
        linarith
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have h_near_len : (L_near.length : ℝ) ≤ C₀ * Real.log (5 + |t|) := by
      let CB_t := Metric.closedBall c_t (15 / 8)
      have h_sub : ∀ ρ ∈ L, p_near ρ = true → decide (ρ ∈ CB_t) = true := by
        intro ρ hρL hpn
        rw [decide_eq_true_eq]
        exact hL_near_ball ρ (List.mem_filter.mpr ⟨hρL, hpn⟩)
      have h1 : L_near.length ≤ (L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length :=
        list_filter_length_mono L p_near _ h_sub
      have h2 : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℤ) ≤
          ∑ᶠ u, MeromorphicOn.divisor f CB_t u := by
        have hfun : f = fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod := funext hf_eq
        rw [hfun]
        exact list_filter_length_le_sum_divisor L hG_diff hG2 CB_t (isCompact_closedBall c_t (15 / 8))
      have h3 := sum_divisor_entireL_le hUpper hLower t
      have h1' : (L_near.length : ℝ) ≤ ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℝ) := by
        exact_mod_cast h1
      have h2' : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℝ) ≤
          ((∑ᶠ u, MeromorphicOn.divisor f CB_t u : ℤ) : ℝ) := by
        exact_mod_cast h2
      exact h1'.trans (h2'.trans (by simpa [c_t, CB_t, C₀] using h3))
    let M_H : ℝ := 33 * (5 + |t|) ^ 2 * 32 ^ L_near.length
    have hH_upper : ∀ w ∈ Metric.ball c_t R_BC, ‖H_t w‖ ≤ M_H := by
      have hsphere : ∀ w ∈ Metric.sphere c_t (61 / 32), ‖H_t w‖ ≤ M_H := by
        intro w hw
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        have hre : 1 / 16 ≤ w.re := by
          have h1 : |w.re - 2| ≤ 61 / 32 := by
            have := Complex.abs_re_le_norm (w - c_t)
            simpa [c_t] using this.trans hw.le
          linarith [(abs_le.mp h1).1]
        have hnorm_c : ‖c_t‖ ≤ 2 + |t| := by
          calc ‖c_t‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = 2 + |t| := by simp [Complex.norm_real]
        have hnorm_w : ‖w‖ + 1 ≤ 5 + |t| := by
          calc ‖w‖ + 1 = ‖(w - c_t) + c_t‖ + 1 := by ring_nf
            _ ≤ ‖w - c_t‖ + ‖c_t‖ + 1 := by linarith [norm_add_le (w - c_t) c_t]
            _ ≤ 61 / 32 + (2 + |t|) + 1 := by linarith [hw.le, hnorm_c]
            _ ≤ 5 + |t| := by linarith
        have hf_w : ‖f w‖ ≤ 33 * (5 + |t|) ^ 2 := by
          have hz_nonneg : 0 ≤ ‖w‖ + 1 := by positivity
          calc ‖f w‖ ≤ 33 * (‖w‖ + 1) ^ 2 := hUpper w hre
            _ ≤ 33 * (5 + |t|) ^ 2 := by gcongr
        have hprod_ge : (1 / 32 : ℝ) ^ L_near.length ≤ ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ := by
          refine norm_list_prod_ge L_near (fun ρ ↦ w - ρ) (by norm_num) ?_
          intro ρ hρ
          have hρ_ball := hL_near_ball ρ hρ
          rw [Metric.mem_closedBall, dist_eq_norm] at hρ_ball
          have htri : ‖w - c_t‖ ≤ ‖w - ρ‖ + ‖ρ - c_t‖ := by
            calc ‖w - c_t‖ = ‖(w - ρ) + (ρ - c_t)‖ := by ring_nf
              _ ≤ ‖w - ρ‖ + ‖ρ - c_t‖ := norm_add_le _ _
          linarith
        have hprod_pos : 0 < ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ :=
          lt_of_lt_of_le (by positivity) hprod_ge
        calc ‖H_t w‖ = ‖H_t w‖ * ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ /
                ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ :=
              (mul_div_cancel_right₀ _ hprod_pos.ne').symm
          _ = ‖f w‖ / ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ := by
              rw [← norm_mul, ← hf_H w]
          _ ≤ (33 * (5 + |t|) ^ 2) / (1 / 32 : ℝ) ^ L_near.length :=
              div_le_div₀ (by positivity) hf_w (by positivity) hprod_ge
          _ = M_H := by
              dsimp [M_H]
              rw [one_div, inv_pow, div_inv_eq_mul]
      intro w hw
      have hw_cl : w ∈ closure (Metric.ball c_t (61 / 32)) := by
        rw [closure_ball c_t (by norm_num : (61 / 32 : ℝ) ≠ 0)]
        rw [Metric.mem_ball] at hw
        rw [Metric.mem_closedBall]
        exact hw.le.trans (by dsimp [R_BC]; norm_num)
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hH_diff.diffContOnCl ?_ hw_cl
      rw [frontier_ball c_t (by norm_num : (61 / 32 : ℝ) ≠ 0)]
      exact hsphere
    let m_H : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L_near.length
    have hH_lower : m_H ≤ ‖H_t c_t‖ := by
      have hprod_le : ‖(L_near.map (fun ρ ↦ c_t - ρ)).prod‖ ≤ (2 : ℝ) ^ L_near.length := by
        refine norm_list_prod_le L_near (fun ρ ↦ c_t - ρ) (by norm_num) ?_
        intro ρ hρ
        have hρ_ball := hL_near_ball ρ hρ
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hρ_ball
        exact hρ_ball.trans (by norm_num)
      have hfc : (1 / 2 : ℝ) ≤ ‖f c_t‖ := hLower t
      rw [hf_H c_t, norm_mul] at hfc
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ L_near.length := by positivity
      calc m_H = (1 / 2 : ℝ) / (2 : ℝ) ^ L_near.length := by
            dsimp [m_H]; rw [one_div, inv_pow, div_eq_mul_inv]
        _ ≤ (‖H_t c_t‖ * ‖(L_near.map (fun ρ ↦ c_t - ρ)).prod‖) / (2 : ℝ) ^ L_near.length :=
            div_le_div_of_nonneg_right hfc h2pow_pos.le
        _ ≤ (‖H_t c_t‖ * (2 : ℝ) ^ L_near.length) / (2 : ℝ) ^ L_near.length := by
            gcongr
        _ = ‖H_t c_t‖ := mul_div_cancel_right₀ _ h2pow_pos.ne'
    have hR_BC_pos : 0 < R_BC := by dsimp [R_BC]; norm_num
    have hH_ne_ball : ∀ w ∈ Metric.ball c_t R_BC, H_t w ≠ 0 := by
      intro w hw
      apply hH_ne w
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall]
      exact hw.le.trans (by dsimp [R_BC]; norm_num)
    obtain ⟨g, hg_diff, hgc, hg_exp, hg_deriv⟩ :=
      exists_holomorphic_log_on_ball hR_BC_pos hH_diff.differentiableOn hH_ne_ball
    let A : ℝ := 5 * Real.log (5 + |t|) + (L_near.length : ℝ) * Real.log 64
    have h5t_ge : (5 : ℝ) ≤ 5 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    have hlog5t_pos : 0 < Real.log (5 + |t|) := Real.log_pos (by linarith)
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      positivity
    have hg_re : ∀ w ∈ Metric.ball c_t R_BC, (g w - g c_t).re ≤ A := by
      intro w hw
      rw [hgc, sub_zero]
      have h5t_pos : 0 < 5 + |t| := by linarith
      have hm_pos : 0 < m_H := by dsimp [m_H]; positivity
      have hH_c_pos : 0 < ‖H_t c_t‖ := lt_of_lt_of_le hm_pos hH_lower
      have hratio_le : ‖H_t w‖ / ‖H_t c_t‖ ≤ (5 + |t|) ^ 5 * (64 : ℝ) ^ L_near.length := by
        have h1 : ‖H_t w‖ / ‖H_t c_t‖ ≤ M_H / m_H :=
          div_le_div₀ (by positivity) (hH_upper w hw) hm_pos hH_lower
        have h2 : M_H / m_H = 66 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := by
          dsimp [M_H, m_H]
          have hdiv_pow : (32 : ℝ) ^ L_near.length / (1 / 2 : ℝ) ^ L_near.length =
              (64 : ℝ) ^ L_near.length := by
            rw [← div_pow]
            norm_num
          calc (33 * (5 + |t|) ^ 2 * (32 : ℝ) ^ L_near.length) / ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L_near.length)
              = (33 / (1 / 2)) * (5 + |t|) ^ 2 * ((32 : ℝ) ^ L_near.length / (1 / 2 : ℝ) ^ L_near.length) := by ring
            _ = 66 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := by rw [hdiv_pow]; ring
        have h3 : (66 : ℝ) ≤ (5 + |t|) ^ 3 := by nlinarith
        calc ‖H_t w‖ / ‖H_t c_t‖ ≤ 66 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := h1.trans_eq h2
          _ ≤ (5 + |t|) ^ 3 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := by gcongr
          _ = (5 + |t|) ^ 5 * (64 : ℝ) ^ L_near.length := by ring
      have h_exp_eq : Real.exp (g w).re = ‖H_t w‖ / ‖H_t c_t‖ := by
        rw [← Complex.norm_exp, hg_exp w hw, norm_div]
      have h_exp_A : Real.exp A = (5 + |t|) ^ 5 * (64 : ℝ) ^ L_near.length := by
        dsimp [A]
        rw [show (5 : ℝ) * Real.log (5 + |t|) = ((5 : ℕ) : ℝ) * Real.log (5 + |t|) by norm_num,
          Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log h5t_pos, Real.exp_log (by norm_num)]
      rw [← Real.exp_le_exp, h_exp_eq, h_exp_A]
      exact hratio_le
    have hs_in_rBC : s ∈ Metric.closedBall c_t r_BC := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - c_t = ((σ - 2 : ℝ) : ℂ) := by
        dsimp [s, c_t]
        push_cast
        ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      dsimp [r_BC]
      linarith
    have hs_in_RBC : s ∈ Metric.ball c_t R_BC :=
      Metric.closedBall_subset_ball (by dsimp [r_BC, R_BC]; norm_num) hs_in_rBC
    have hBC := norm_deriv_le_borelCaratheodory
      (by dsimp [r_BC]; norm_num) (by dsimp [r_BC, R_BC]; norm_num)
      hA_nonneg hg_diff hg_re hs_in_rBC
    rw [hg_deriv s hs_in_RBC] at hBC
    have hH_bound : ‖logDeriv H_t s‖ ≤ C₁' * Real.log (5 + |t|) := by
      have hA_bound : A ≤ (5 + C₀ * Real.log 64) * Real.log (5 + |t|) := by
        dsimp [A]
        calc 5 * Real.log (5 + |t|) + (L_near.length : ℝ) * Real.log 64
            ≤ 5 * Real.log (5 + |t|) + (C₀ * Real.log (5 + |t|)) * Real.log 64 := by gcongr
          _ = (5 + C₀ * Real.log 64) * Real.log (5 + |t|) := by ring
      calc ‖logDeriv H_t s‖ ≤ 4 * A * (R_BC + r_BC) / (R_BC - r_BC) ^ 2 := hBC
        _ = K_BC * A := by dsimp [K_BC]; ring
        _ ≤ K_BC * ((5 + C₀ * Real.log 64) * Real.log (5 + |t|)) :=
            mul_le_mul_of_nonneg_left hA_bound hK_BC.le
        _ = C₁' * Real.log (5 + |t|) := by dsimp [C₁']; ring
    have hprod_ne : (L_near.map (fun ρ ↦ s - ρ)).prod ≠ 0 := by
      refine list_prod_ne_zero ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      exact hs_ne_ρ ρ hρ
    have hH_s_ne : H_t s ≠ 0 := hH_ne_ball s hs_in_RBC
    have hlog_eq : logDeriv f s =
        logDeriv H_t s + (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum := by
      have hf_fun : f = H_t * (fun w ↦ (L_near.map (fun ρ ↦ w - ρ)).prod) := funext hf_H
      rw [hf_fun, logDeriv_mul s hH_s_ne hprod_ne hH_diff.differentiableAt
        (differentiable_list_prod L_near).differentiableAt,
        logDeriv_list_prod L_near s hs_ne_ρ]
    have hsum_eq : -logDeriv f s +
        ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum = -logDeriv H_t s := by
      change -logDeriv f s + (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum = -logDeriv H_t s
      rw [hlog_eq]
      ring
    rw [hsum_eq, norm_neg]
    exact hH_bound

end Helpers

/-- **T44B.1**: Under `RiemannHypothesis` alone, `entireL (1 : DirichletCharacter ℂ 1)` admits:
- global `O(log(5 + |t|))` `logDeriv` bounds on both vertical lines `Re s = 1/4` and `Re s = 2`, and
- for every `T ≥ 2`, a finite critical-line zero list `L`, entire non-vanishing factor `G` on
  `[1/4, 2] × [-(T + 1), T + 1]`, and safe horizontal cutoff `T' ∈ [T, T + 1]` with `O((log(6 + T))^2)`
  horizontal `logDeriv` bounds! -/
theorem exists_quarterLine_zero_factorization_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      (∀ t : ℝ,
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C₁ * Real.log (5 + |t|) ∧
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C₁ * Real.log (5 + |t|)) ∧
      (∀ T : ℝ, 2 ≤ T →
        ∃ (L : List ℂ) (T' : ℝ) (G : ℂ → ℂ),
          T ≤ T' ∧ T' ≤ T + 1 ∧
          Differentiable ℂ G ∧
          (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -(T + 1) ≤ w.im → w.im ≤ T + 1 → G w ≠ 0) ∧
          (∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w = G w * (L.map (fun ρ ↦ w - ρ)).prod) ∧
          (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 3 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T') ∧
          (∀ k : ℤ,
            ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          (∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 →
            ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
              C₁ * (Real.log (6 + T)) ^ 2 ∧
            ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
              C₁ * (Real.log (6 + T)) ^ 2)) := by
  classical
  let C₀ : ℝ := 5 / Real.log (31 / 30)
  let R_BC : ℝ := 29 / 16
  let r_BC : ℝ := 7 / 4
  let K_BC : ℝ := 4 * (R_BC + r_BC) / (R_BC - r_BC) ^ 2
  let C₁' : ℝ := K_BC * (5 + C₀ * Real.log 64)
  let C₁ : ℝ := C₁' + 4 * C₀ + 4 * C₀ ^ 2
  have hC₀ : 0 < C₀ := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hK_BC : 0 < K_BC := by dsimp [K_BC, R_BC, r_BC]; positivity
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hC₁' : 0 < C₁' := by dsimp [C₁']; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hloc := exists_quarterLine_local_decomp_of_rh hRH
  dsimp only at hloc
  refine ⟨C₀, C₁, hC₀, hC₁, ?_, ?_⟩
  · -- Part 1: vertical bounds at Re s = 1/4 and Re s = 2
    intro t
    let T₀ : ℝ := max 2 (|t| + 1)
    have hT₀ : 2 ≤ T₀ := le_max_left _ _
    have ht_abs : |t| ≤ T₀ + 1 := by
      have : |t| + 1 ≤ T₀ := le_max_right _ _
      linarith
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht_abs
    obtain ⟨L, _, _, hL_re, _, _, _, hL_near, hBC⟩ := hloc T₀ hT₀
    have h_vert : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 → 1 / 4 ≤ |x - 1 / 2| →
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C₁ * Real.log (5 + |t|) := by
      intro x hx_lo hx_hi hx_gap
      let s : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
      let L_near := L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
      have hs_ne : ∀ ρ ∈ L_near, s - ρ ≠ 0 := by
        intro ρ hρ h0
        have hρ_re : ρ.re = 1 / 2 := (hL_re ρ (List.mem_filter.mp hρ).1).1
        have hre0 : (s - ρ).re = 0 := by rw [h0, Complex.zero_re]
        have hsre : (s - ρ).re = x - 1 / 2 := by simp [s, hρ_re]
        rw [hsre] at hre0
        rw [hre0, abs_zero] at hx_gap
        linarith
      have hbc := hBC x t hx_lo hx_hi ht_lo ht_hi hs_ne
      have hinv_le : ∀ ρ ∈ L_near, ‖(s - ρ)⁻¹‖ ≤ 4 := by
        intro ρ hρ
        have hρ_re : ρ.re = 1 / 2 := (hL_re ρ (List.mem_filter.mp hρ).1).1
        have hnorm_ge : (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
          have h1 : |x - 1 / 2| = |(s - ρ).re| := by simp [s, hρ_re]
          exact hx_gap.trans (h1 ▸ Complex.abs_re_le_norm (s - ρ))
        rw [norm_inv]
        calc ‖s - ρ‖⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hnorm_ge
          _ = 4 := by norm_num
      have hsum_le : ‖(L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ ≤ 4 * C₀ * Real.log (5 + |t|) := by
        have h1 := norm_list_map_sum_le L_near (fun ρ ↦ (s - ρ)⁻¹) (by norm_num) hinv_le
        have h2 : (L_near.length : ℝ) ≤ C₀ * Real.log (5 + |t|) := hL_near t
        calc ‖(L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖
            ≤ (L_near.length : ℝ) * 4 := h1
          _ ≤ (C₀ * Real.log (5 + |t|)) * 4 := by gcongr
          _ = 4 * C₀ * Real.log (5 + |t|) := by ring
      have hlog5t_nn : 0 ≤ Real.log (5 + |t|) :=
        (Real.log_pos (by linarith [abs_nonneg t])).le
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖
          = ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ := (norm_neg _).symm
        _ = ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s +
                (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum) -
              (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ := by ring_nf
        _ ≤ ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s +
                (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ +
              ‖(L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ := norm_sub_le _ _
        _ ≤ C₁' * Real.log (5 + |t|) + 4 * C₀ * Real.log (5 + |t|) := add_le_add hbc hsum_le
        _ = (C₁' + 4 * C₀) * Real.log (5 + |t|) := by ring
        _ ≤ C₁ * Real.log (5 + |t|) := by
            have hC_le : C₁' + 4 * C₀ ≤ C₁ := by
              dsimp [C₁]
              linarith [sq_nonneg C₀]
            exact mul_le_mul_of_nonneg_right hC_le hlog5t_nn
    refine ⟨?_, ?_⟩
    · simpa using h_vert (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    · simpa using h_vert 2 (by norm_num) (by norm_num) (by norm_num)
  · -- Part 2: safe cutoff T' ∈ [T, T + 1] and horizontal bounds
    intro T hT
    obtain ⟨L, G, hG_diff, hL_KT, hG_ne, hf_eq, hL_bucket, hL_near, hBC⟩ := hloc T hT
    let p_pos : ℂ → Bool := fun ρ ↦ decide (|ρ.im - (T + 1 / 2)| ≤ 9 / 8)
    let p_neg : ℂ → Bool := fun ρ ↦ decide (|ρ.im - (-(T + 1 / 2))| ≤ 9 / 8)
    let p_band : ℂ → Bool := fun ρ ↦ p_pos ρ || p_neg ρ
    let L_band := L.filter p_band
    let S_im := L_band.map (fun ρ ↦ |ρ.im|)
    obtain ⟨T', hT'_lo, hT'_hi, hT'_safe⟩ := exists_safe_cutoff_in_unit_interval S_im T
    have hS_len : S_im.length = L_band.length := List.length_map _
    have hT'_pos : 0 < T' := by linarith
    have h_safe_all : ∀ ρ ∈ L, 1 / (2 * ((L_band.length : ℝ) + 1)) ≤ abs (|ρ.im| - T') := by
      intro ρ hρL
      by_cases hband : p_band ρ = true
      · have hρ_band : ρ ∈ L_band := List.mem_filter.mpr ⟨hρL, hband⟩
        have ha : |ρ.im| ∈ S_im := List.mem_map.mpr ⟨ρ, hρ_band, rfl⟩
        simpa [hS_len] using hT'_safe |ρ.im| ha
      · have hnot_pos : ¬(|ρ.im - (T + 1 / 2)| ≤ 9 / 8) := by
          intro h
          have : p_band ρ = true := by
            simp only [p_band, p_pos, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inl h
          exact hband this
        have hnot_neg : ¬(|ρ.im - (-(T + 1 / 2))| ≤ 9 / 8) := by
          intro h
          have : p_band ρ = true := by
            simp only [p_band, p_neg, Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr h
          exact hband this
        have hgt_pos : 9 / 8 < |ρ.im - (T + 1 / 2)| := lt_of_not_ge hnot_pos
        have hgt_neg : 9 / 8 < |ρ.im + (T + 1 / 2)| := by
          have h1 := lt_of_not_ge hnot_neg
          rwa [sub_neg_eq_add] at h1
        have hgt_abs : 9 / 8 < abs (|ρ.im| - (T + 1 / 2)) := by
          rcases le_total 0 ρ.im with h0 | h0
          · rwa [abs_of_nonneg h0]
          · rw [abs_of_nonpos h0]
            have heq : |-ρ.im - (T + 1 / 2)| = |ρ.im + (T + 1 / 2)| := by
              rw [← abs_neg]
              ring_nf
            rwa [heq]
        have hT'_half : |T' - (T + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h58 : 5 / 8 ≤ abs (|ρ.im| - T') := by
          have htri : abs (|ρ.im| - (T + 1 / 2)) ≤ abs (|ρ.im| - T') + |T' - (T + 1 / 2)| := by
            calc abs (|ρ.im| - (T + 1 / 2))
                = abs ((|ρ.im| - T') + (T' - (T + 1 / 2))) := by ring_nf
              _ ≤ abs (|ρ.im| - T') + |T' - (T + 1 / 2)| := abs_add_le _ _
          linarith
        have h12 : 1 / (2 * ((L_band.length : ℝ) + 1)) ≤ 5 / 8 := by
          have hden : (2 : ℝ) ≤ 2 * ((L_band.length : ℝ) + 1) := by
            have : (0 : ℝ) ≤ L_band.length := Nat.cast_nonneg _
            linarith
          have : 1 / (2 * ((L_band.length : ℝ) + 1)) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hden
          linarith
        exact h12.trans h58
    have hL_im_ne : ∀ ρ ∈ L, ρ.im ≠ T' ∧ ρ.im ≠ -T' := by
      intro ρ hρL
      have hgap := h_safe_all ρ hρL
      have hpos : 0 < 1 / (2 * ((L_band.length : ℝ) + 1)) := by positivity
      have hne_abs : |ρ.im| ≠ T' := by
        intro heq
        rw [heq, sub_self, abs_zero] at hgap
        linarith
      refine ⟨?_, ?_⟩
      · intro h
        apply hne_abs
        rw [h, abs_of_pos hT'_pos]
      · intro h
        apply hne_abs
        rw [h, abs_neg, abs_of_pos hT'_pos]
    have hband_len : (L_band.length : ℝ) ≤ 2 * C₀ * Real.log (6 + T) := by
      have h1 : L_band.length ≤ (L.filter p_pos).length + (L.filter p_neg).length :=
        list_filter_or_length_le L p_pos p_neg
      have h1' : (L_band.length : ℝ) ≤
          ((L.filter p_pos).length : ℝ) + ((L.filter p_neg).length : ℝ) := by
        exact_mod_cast h1
      have hpos_len : ((L.filter p_pos).length : ℝ) ≤ C₀ * Real.log (5 + |T + 1 / 2|) :=
        hL_near (T + 1 / 2)
      have hneg_len : ((L.filter p_neg).length : ℝ) ≤ C₀ * Real.log (5 + |-(T + 1 / 2)|) :=
        hL_near (-(T + 1 / 2))
      have habs_le : 5 + |T + 1 / 2| ≤ 6 + T := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hlog_le : Real.log (5 + |T + 1 / 2|) ≤ Real.log (6 + T) :=
        Real.log_le_log (by positivity) habs_le
      have hlog_neg_le : Real.log (5 + |-(T + 1 / 2)|) ≤ Real.log (6 + T) := by
        rw [abs_neg]
        exact hlog_le
      calc (L_band.length : ℝ)
          ≤ ((L.filter p_pos).length : ℝ) + ((L.filter p_neg).length : ℝ) := h1'
        _ ≤ C₀ * Real.log (5 + |T + 1 / 2|) + C₀ * Real.log (5 + |-(T + 1 / 2)|) :=
            add_le_add hpos_len hneg_len
        _ ≤ C₀ * Real.log (6 + T) + C₀ * Real.log (6 + T) := by gcongr
        _ = 2 * C₀ * Real.log (6 + T) := by ring
    have hlog6T_ge_one : 1 ≤ Real.log (6 + T) := by
      have hexp : Real.exp 1 ≤ 6 + T := by
        have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (6 + T) := Real.log_le_log (Real.exp_pos 1) hexp
    have hlog_sq : Real.log (6 + T) ≤ (Real.log (6 + T)) ^ 2 := by
      nlinarith
    have h_horiz : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 → ∀ t : ℝ, (t = T' ∨ t = -T') →
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C₁ * (Real.log (6 + T)) ^ 2 := by
      intro x hx_lo hx_hi t ht
      have ht_abs_eq : |t| = T' := by
        rcases ht with rfl | rfl
        · exact abs_of_pos hT'_pos
        · rw [abs_neg, abs_of_pos hT'_pos]
      have ht_lo : -(T + 1) ≤ t := by
        have : |t| ≤ T + 1 := by linarith
        exact (abs_le.mp this).1
      have ht_hi : t ≤ T + 1 := by
        have : |t| ≤ T + 1 := by linarith
        exact (abs_le.mp this).2
      let s : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
      let L_near := L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
      have hs_gap : ∀ ρ ∈ L_near, 1 / (2 * ((L_band.length : ℝ) + 1)) ≤ ‖s - ρ‖ := by
        intro ρ hρ
        have hρL : ρ ∈ L := (List.mem_filter.mp hρ).1
        have hsafe := h_safe_all ρ hρL
        have him_abs : abs (|ρ.im| - T') ≤ |t - ρ.im| := by
          rw [← ht_abs_eq]
          calc abs (|ρ.im| - |t|) = abs (|t| - |ρ.im|) := abs_sub_comm _ _
            _ ≤ |t - ρ.im| := abs_abs_sub_abs_le_abs_sub t ρ.im
        have him_norm : |t - ρ.im| ≤ ‖s - ρ‖ := by
          have h1 : (s - ρ).im = t - ρ.im := by simp [s]
          exact h1 ▸ Complex.abs_im_le_norm (s - ρ)
        exact hsafe.trans (him_abs.trans him_norm)
      have hs_ne : ∀ ρ ∈ L_near, s - ρ ≠ 0 := by
        intro ρ hρ h0
        have hgap := hs_gap ρ hρ
        rw [h0, norm_zero] at hgap
        have hpos : 0 < 1 / (2 * ((L_band.length : ℝ) + 1)) := by positivity
        linarith
      have hbc := hBC x t hx_lo hx_hi ht_lo ht_hi hs_ne
      have hinv_le : ∀ ρ ∈ L_near, ‖(s - ρ)⁻¹‖ ≤ 2 * ((L_band.length : ℝ) + 1) := by
        intro ρ hρ
        have hgap := hs_gap ρ hρ
        have hpos : 0 < 1 / (2 * ((L_band.length : ℝ) + 1)) := by positivity
        rw [norm_inv]
        calc ‖s - ρ‖⁻¹ ≤ (1 / (2 * ((L_band.length : ℝ) + 1)))⁻¹ := inv_anti₀ hpos hgap
          _ = 2 * ((L_band.length : ℝ) + 1) := by simp
      have hlog_t_le : Real.log (5 + |t|) ≤ Real.log (6 + T) :=
        Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
      have hnear_le : (L_near.length : ℝ) ≤ C₀ * Real.log (6 + T) := by
        calc (L_near.length : ℝ) ≤ C₀ * Real.log (5 + |t|) := hL_near t
          _ ≤ C₀ * Real.log (6 + T) := mul_le_mul_of_nonneg_left hlog_t_le hC₀.le
      have hinv_bound : 2 * ((L_band.length : ℝ) + 1) ≤ 4 * C₀ * Real.log (6 + T) + 2 := by
        linarith
      have hsum_le : ‖(L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ ≤
          (4 * C₀ ^ 2 + 4 * C₀) * (Real.log (6 + T)) ^ 2 := by
        have h1 := norm_list_map_sum_le L_near (fun ρ ↦ (s - ρ)⁻¹) (by positivity) hinv_le
        calc ‖(L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖
            ≤ (L_near.length : ℝ) * (2 * ((L_band.length : ℝ) + 1)) := h1
          _ ≤ (C₀ * Real.log (6 + T)) * (4 * C₀ * Real.log (6 + T) + 2) :=
              mul_le_mul hnear_le hinv_bound (by positivity) (by positivity)
          _ = 4 * C₀ ^ 2 * (Real.log (6 + T)) ^ 2 + 2 * C₀ * Real.log (6 + T) := by ring
          _ ≤ 4 * C₀ ^ 2 * (Real.log (6 + T)) ^ 2 + 4 * C₀ * (Real.log (6 + T)) ^ 2 := by
              have : 2 * C₀ * Real.log (6 + T) ≤ 4 * C₀ * (Real.log (6 + T)) ^ 2 := by
                nlinarith [hC₀.le, hlog_sq]
              linarith
          _ = (4 * C₀ ^ 2 + 4 * C₀) * (Real.log (6 + T)) ^ 2 := by ring
      have hbc_sq : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s +
            (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ ≤ C₁' * (Real.log (6 + T)) ^ 2 :=
        hbc.trans (mul_le_mul_of_nonneg_left (hlog_t_le.trans hlog_sq) hC₁'.le)
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖
          = ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ := (norm_neg _).symm
        _ = ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s +
                (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum) -
              (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ := by ring_nf
        _ ≤ ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s +
                (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ +
              ‖(L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum‖ := norm_sub_le _ _
        _ ≤ C₁' * (Real.log (6 + T)) ^ 2 + (4 * C₀ ^ 2 + 4 * C₀) * (Real.log (6 + T)) ^ 2 :=
            add_le_add hbc_sq hsum_le
        _ = C₁ * (Real.log (6 + T)) ^ 2 := by dsimp [C₁]; ring
    refine ⟨L, T', G, hT'_lo, hT'_hi, hG_diff, hG_ne, hf_eq, ?_, hL_bucket, ?_⟩
    · intro ρ hρ
      exact ⟨(hL_KT ρ hρ).1, (hL_KT ρ hρ).2, (hL_im_ne ρ hρ).1, (hL_im_ne ρ hρ).2⟩
    · intro x hx_lo hx_hi
      exact ⟨h_horiz x hx_lo hx_hi T' (Or.inl rfl), h_horiz x hx_lo hx_hi (-T') (Or.inr rfl)⟩

end Andrica
