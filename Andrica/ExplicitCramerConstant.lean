import Andrica.QuarterLineResidue
import Andrica.QuarterLineExplicit
import Andrica.SecondDiffKernel
import Andrica.ExplicitBridges
import Andrica.Asymptotic
import Andrica.Verified
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Task `T51` — Explicit-Constant (`10 ^ 12`, Zero `∃ C`) All-`n` `O(log p_n)` Andrica Bound

Isolated Neon proof task (`Andrica/Tasks/T51_ExplicitCramerConstant.lean`).
Read `research/mathlib_kb/16_wave13_zero_sum_explicit_smooth.md`, `Andrica/QuarterLineExplicit.lean`,
and `Andrica/CharSecondDiffBounds.lean` first!

Upgrades our concrete explicit-constant all-`n` GRH Andrica bound from `8016 * (log p_n)^4`
(`Andrica/ZeroBridgePhaseTransition.lean`) all the way to **`O(log p_n)` with explicit concrete numerical
constant `(10 : ℝ) ^ (12 : ℕ)` and ZERO existential `∃ C`**!

Key trick avoiding `q4 = p_n^(1/4)` squaring of `K`:
At `p = nthPrime n ≥ 1,000,000` and `h = K * √p * log p` (`K = 6 * 10^10 + 37`):
- If `h ≤ p / 4`: second-difference unsmoothing gives `primeGap n ≤ 2 * h ≤ 4 * K * √p * log p`.
- If `p / 4 < h`: Bertrand's postulate (`primeGap n ≤ nthPrime n`) immediately gives
  `primeGap n ≤ p < 4 * h = 4 * K * √p * log p ≤ 10^12 * √p * log p`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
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
  · intro w hw_re_lo _ hw_im_lo hw_im_hi hGw
    have hfw : f w = 0 := by rw [hf_eq w, hGw, zero_mul]
    have hw_re : w.re = 1 / 2 := h_f_zero_re_ge w (by linarith) hfw
    have hw_im : |w.im| ≤ T + 3 := by
      have : |w.im| ≤ T + 1 := abs_le.mpr ⟨hw_im_lo, hw_im_hi⟩
      linarith
    exact hG_ne_KT w ⟨hw_re, hw_im⟩ hGw
  · intro k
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
  · intro t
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
  · intro σ t hσ_lo hσ_hi ht_lo ht_hi hs_ne_ρ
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

/-- **T51.1 (Explicit Concrete Constants `C₀ = 155, C₁ = 2500000` in Quarter-Line Zero Factorization)**:
Instantiates the exact Borel–Carathéodory & Jensen constants of `Andrica/QuarterLineExplicit.lean`
using `1 / 31 ≤ Real.log (31 / 30)` and `Real.log 64 < 4.2`. -/
theorem quarterLine_explicit_constants_of_rh (hRH : RiemannHypothesis) :
    (∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2500000 * Real.log (5 + |t|) ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2500000 * Real.log (5 + |t|)) ∧
    (∀ T : ℝ, 2 ≤ T →
      ∃ (L : List ℂ) (T' : ℝ) (G : ℂ → ℂ),
        T ≤ T' ∧ T' ≤ T + 1 ∧
        Differentiable ℂ G ∧
        (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -(T + 1) ≤ w.im → w.im ≤ T + 1 → G w ≠ 0) ∧
        (∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w = G w * (L.map (fun ρ ↦ w - ρ)).prod) ∧
        (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 3 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T') ∧
        (∀ k : ℤ,
          ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
            155 * Real.log (5 + |(k : ℝ)|)) ∧
        (∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 →
          ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
            2500000 * (Real.log (6 + T)) ^ 2 ∧
          ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
            2500000 * (Real.log (6 + T)) ^ 2)) := by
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
  have hC₀_le : C₀ ≤ 155 := by
    have hlog_inv : Real.log (30 / 31 : ℝ) ≤ -1 / 31 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30 / 31)
      linarith
    have hlog_neg : Real.log (30 / 31 : ℝ) = -Real.log (31 / 30 : ℝ) := by
      rw [show (30 / 31 : ℝ) = (31 / 30 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog_ge : (1 / 31 : ℝ) ≤ Real.log (31 / 30 : ℝ) := by linarith
    dsimp [C₀]
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have hlog64_lt : Real.log 64 < 4.2 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]
    have h2 := Real.log_two_lt_d9
    norm_num
    linarith
  have hK_BC_eq : K_BC = 3648 := by
    dsimp [K_BC, R_BC, r_BC]
    norm_num
  have hC₁'_le : C₁' ≤ 2393088 := by
    dsimp [C₁']
    rw [hK_BC_eq]
    have hmul : C₀ * Real.log 64 ≤ 155 * 4.2 :=
      mul_le_mul hC₀_le hlog64_lt.le hlog64.le (by norm_num)
    linarith
  have hC₁_le : C₁ ≤ 2500000 := by
    dsimp [C₁]
    have hsq : C₀ ^ 2 ≤ 155 ^ 2 := by nlinarith [hC₀.le, hC₀_le]
    linarith
  have hloc := exists_quarterLine_local_decomp_of_rh hRH
  dsimp only at hloc
  refine ⟨?_, ?_⟩
  · intro t
    let T₀ : ℝ := max 2 (|t| + 1)
    have hT₀ : 2 ≤ T₀ := le_max_left _ _
    have ht_abs : |t| ≤ T₀ + 1 := by
      have : |t| + 1 ≤ T₀ := le_max_right _ _
      linarith
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht_abs
    obtain ⟨L, _, _, hL_re, _, _, _, hL_near, hBC⟩ := hloc T₀ hT₀
    have h_vert : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 → 1 / 4 ≤ |x - 1 / 2| →
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          2500000 * Real.log (5 + |t|) := by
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
        _ ≤ 2500000 * Real.log (5 + |t|) :=
            mul_le_mul_of_nonneg_right hC₁_le hlog5t_nn
    refine ⟨?_, ?_⟩
    · simpa using h_vert (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    · simpa using h_vert 2 (by norm_num) (by norm_num) (by norm_num)
  · intro T hT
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
          2500000 * (Real.log (6 + T)) ^ 2 := by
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
        _ ≤ 2500000 * (Real.log (6 + T)) ^ 2 :=
            mul_le_mul_of_nonneg_right hC₁_le (sq_nonneg _)
    refine ⟨L, T', G, hT'_lo, hT'_hi, hG_diff, hG_ne, hf_eq, ?_, ?_, ?_⟩
    · intro ρ hρ
      exact ⟨(hL_KT ρ hρ).1, (hL_KT ρ hρ).2, (hL_im_ne ρ hρ).1, (hL_im_ne ρ hρ).2⟩
    · intro k
      have hlog_nn : 0 ≤ Real.log (5 + |(k : ℝ)|) :=
        (Real.log_pos (by linarith [abs_nonneg (k : ℝ)])).le
      exact (hL_bucket k).trans (mul_le_mul_of_nonneg_right hC₀_le hlog_nn)
    · intro x hx_lo hx_hi
      exact ⟨h_horiz x hx_lo hx_hi T' (Or.inl rfl), h_horiz x hx_lo hx_hi (-T') (Or.inr rfl)⟩

section SecondDiffHelpers

private lemma real_log_add_five_le_eight_rpow (r : ℝ) (hr : 0 ≤ r) :
    Real.log (5 + r) ≤ 8 * (1 + r) ^ (1 / 4 : ℝ) := by
  have h5r : 0 < 5 + r := by linarith
  have h1 : Real.log (5 + r) = 4 * Real.log ((5 + r) ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow h5r]; ring
  have h2 : Real.log ((5 + r) ^ (1 / 4 : ℝ)) ≤ (5 + r) ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h5r _)
  have h3 : (5 + r) ^ (1 / 4 : ℝ) ≤ (16 * (1 + r)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow h5r.le (by linarith) (by norm_num)
  have h4 : (16 * (1 + r)) ^ (1 / 4 : ℝ) = 2 * (1 + r) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith),
      show (16 : ℝ) ^ (1 / 4 : ℝ) = 2 by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num]
  linarith

private lemma integral_Ioi_one_add_rpow_neg_seven_fourths {T' : ℝ} (hT' : 0 ≤ T') :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(7 / 4 : ℝ))) (Set.Ioi T') ∧
      (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) = (4 / 3 : ℝ) * (1 + T') ^ (-(3 / 4 : ℝ)) := by
  let F : ℝ → ℝ := fun t ↦ -(4 / 3 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ))
  have hderiv : ∀ t ∈ Set.Ici T', HasDerivAt F ((1 + t) ^ (-(7 / 4 : ℝ))) t := by
    intro t ht
    have h1t_pos : 0 < 1 + t := by linarith [show T' ≤ t from ht]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-(3 / 4 : ℝ)))
        (1 * (-(3 / 4 : ℝ)) * (1 + t) ^ (-(3 / 4 : ℝ) - 1)) t :=
      HasDerivAt.rpow_const hlin (Or.inl h1t_pos.ne')
    refine (hrpow.const_mul (-(4 / 3 : ℝ))).congr_deriv ?_
    rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]
    ring
  have hnonneg : ∀ t ∈ Set.Ioi T', 0 ≤ (1 + t) ^ (-(7 / 4 : ℝ)) := fun t ht ↦
    Real.rpow_nonneg (by linarith [show T' < t from ht]) _
  have htendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -(4 / 3 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ)))
        Filter.atTop (nhds (-(4 / 3 : ℝ) * 0)) :=
      tendsto_const_nhds.mul h0
    simpa [F, mul_zero] using h1
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  dsimp [F]
  ring

private lemma intervalIntegral_rpow_neg_seven_fourths_le {M T' : ℝ} (hM : 0 < M) (hMT : M ≤ T') :
    (∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ)) := by
  let F : ℝ → ℝ := fun y ↦ -(4 / 3 : ℝ) * y ^ (-(3 / 4 : ℝ))
  have hderiv : ∀ y ∈ Set.uIcc M T', HasDerivAt F (y ^ (-(7 / 4 : ℝ))) y := by
    intro y hy
    rw [Set.uIcc_of_le hMT] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hM hy.1
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (-(3 / 4 : ℝ)))
        (1 * (-(3 / 4 : ℝ)) * y ^ (-(3 / 4 : ℝ) - 1)) y :=
      (hasDerivAt_id y).rpow_const (Or.inl hy_pos.ne')
    refine (hrpow.const_mul (-(4 / 3 : ℝ))).congr_deriv ?_
    rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(7 / 4 : ℝ))) MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl ?_
    rw [Set.uIcc_of_le hMT] at hy
    exact (lt_of_lt_of_le hM hy.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hT_nonneg : 0 ≤ (4 / 3 : ℝ) * T' ^ (-(3 / 4 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  linarith

private lemma norm_secondDiffKernel_strip_le {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
    {s : ℂ} (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖secondDiffKernel x h s‖ ≤ 1024 * x ^ 3 / (1 + |s.im|) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs1; linarith
  have h2x_ge1 : 1 ≤ 2 * x := by linarith
  have hx2h_le : x + 2 * h ≤ 2 * x := by linarith
  have hnum : ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
      (x : ℂ) ^ (s + 1)‖ ≤ 32 * x ^ 3 := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    have hpow : (x + 2 * h) ^ (s.re + 1) ≤ 8 * x ^ 3 := by
      calc (x + 2 * h) ^ (s.re + 1)
          ≤ (2 * x) ^ (s.re + 1) := Real.rpow_le_rpow (by linarith) hx2h_le (by linarith)
        _ ≤ (2 * x) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2x_ge1 (by linarith)
        _ = (2 * x) ^ 3 := by norm_cast
        _ = 8 * x ^ 3 := by ring
    calc ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖
        ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(x : ℂ) ^ (s + 1)‖ := norm_add_le _ _
      _ ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1)‖ + ‖2 * ((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(x : ℂ) ^ (s + 1)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = (x + 2 * h) ^ (s.re + 1) + 2 * (x + h) ^ (s.re + 1) + x ^ (s.re + 1) := by
          rw [norm_mul, h2, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.add_re, Complex.one_re]
      _ ≤ (x + 2 * h) ^ (s.re + 1) + 2 * (x + 2 * h) ^ (s.re + 1) + (x + 2 * h) ^ (s.re + 1) := by
          have h1 : (x + h) ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have h3 : x ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
            Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith)
          linarith
      _ = 4 * (x + 2 * h) ^ (s.re + 1) := by ring
      _ ≤ 4 * (8 * x ^ 3) := by linarith
      _ = 32 * x ^ 3 := by ring
  have hden_ge : ‖s‖ ^ 2 ≤ ‖s * (s + 1)‖ := by
    have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left hs_le_s1 (norm_nonneg s)
  have him_sq : (1 + |s.im|) ^ 2 ≤ 32 * ‖s‖ ^ 2 := by
    have hnorm_sq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : 1 ≤ 16 * s.re ^ 2 := by nlinarith
    have h2 : 2 * |s.im| ≤ 1 + s.im ^ 2 := by
      have hsq : |s.im| ^ 2 = s.im ^ 2 := sq_abs s.im
      nlinarith [sq_nonneg (|s.im| - 1)]
    have h3 : (1 + |s.im|) ^ 2 = 1 + 2 * |s.im| + |s.im| ^ 2 := by ring
    rw [sq_abs] at h3
    rw [hnorm_sq]
    nlinarith
  have hs_norm_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  have h1s_pos : 0 < (1 + |s.im|) ^ 2 := by positivity
  dsimp [secondDiffKernel]
  rw [norm_div]
  calc ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖ /
        ‖s * (s + 1)‖
      ≤ (32 * x ^ 3) / ‖s * (s + 1)‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ (32 * x ^ 3) / ‖s‖ ^ 2 := div_le_div_of_nonneg_left (by positivity) hs_norm_pos hden_ge
    _ ≤ (32 * x ^ 3) * (32 / (1 + |s.im|) ^ 2) := by
        have hinv : 1 / ‖s‖ ^ 2 ≤ 32 / (1 + |s.im|) ^ 2 := by
          rw [div_le_div_iff₀ hs_norm_pos h1s_pos]
          linarith
        calc (32 * x ^ 3) / ‖s‖ ^ 2 = (32 * x ^ 3) * (1 / ‖s‖ ^ 2) := by ring
          _ ≤ (32 * x ^ 3) * (32 / (1 + |s.im|) ^ 2) := by gcongr
    _ = 1024 * x ^ 3 / (1 + |s.im|) ^ 2 := by ring

private lemma norm_secondDiffKernel_quarter_high {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
    {y : ℝ} (hy : y ≠ 0) :
    ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 12 * x ^ (5 / 4 : ℝ) / y ^ 2 := by
  let s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * Complex.I
  have hs_re : s.re = 1 / 4 := by simp [s]
  have hmin := (norm_secondDiffKernel_le_min (x := x) (h := h) (s := s)
    (by linarith) hh (by linarith) (by linarith)).trans (min_le_right _ _)
  rw [hs_re] at hmin
  have h2_rpow : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 3 := by
    have hpow : ((2 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ 3 ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
  have hx2h : (x + 2 * h) ^ (1 / 4 + 1 : ℝ) ≤ 3 * x ^ (5 / 4 : ℝ) := by
    rw [show (1 / 4 + 1 : ℝ) = 5 / 4 by norm_num]
    calc (x + 2 * h) ^ (5 / 4 : ℝ)
        ≤ (2 * x) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * x ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_rpow (by positivity)
  have hden : y ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have hs_le : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [s]
      norm_num
    have hy_sq : y ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s]
      nlinarith
    calc y ^ 2 ≤ ‖s‖ ^ 2 := hy_sq
      _ = ‖s‖ * ‖s‖ := sq ‖s‖
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs_le (norm_nonneg s)
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  calc ‖secondDiffKernel x h s‖
      ≤ 4 * (x + 2 * h) ^ (1 / 4 + 1 : ℝ) / (‖s‖ * ‖s + 1‖) := hmin
    _ ≤ 4 * (3 * x ^ (5 / 4 : ℝ)) / (‖s‖ * ‖s + 1‖) := by gcongr
    _ ≤ 4 * (3 * x ^ (5 / 4 : ℝ)) / y ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hy2_pos hden
    _ = 12 * x ^ (5 / 4 : ℝ) / y ^ 2 := by ring

private lemma norm_secondDiffKernel_half_high {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
    {s : ℂ} (hs : s.re = 1 / 2) (him : s.im ≠ 0) :
    ‖secondDiffKernel x h s‖ ≤ 12 * x ^ (3 / 2 : ℝ) / s.im ^ 2 := by
  have hmin := (norm_secondDiffKernel_le_min (x := x) (h := h) (s := s)
    (by linarith) hh (by linarith) (by linarith)).trans (min_le_right _ _)
  rw [hs] at hmin
  have h2_rpow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have hpow : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp hpow
  have hx2h : (x + 2 * h) ^ (1 / 2 + 1 : ℝ) ≤ 3 * x ^ (3 / 2 : ℝ) := by
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num]
    calc (x + 2 * h) ^ (3 / 2 : ℝ)
        ≤ (2 * x) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * x ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2_rpow (by positivity)
  have hden : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have hs_le : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hs]
      norm_num
    have hy_sq : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    calc s.im ^ 2 ≤ ‖s‖ ^ 2 := hy_sq
      _ = ‖s‖ * ‖s‖ := sq ‖s‖
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs_le (norm_nonneg s)
  have him2_pos : 0 < s.im ^ 2 := sq_pos_of_ne_zero him
  calc ‖secondDiffKernel x h s‖
      ≤ 4 * (x + 2 * h) ^ (1 / 2 + 1 : ℝ) / (‖s‖ * ‖s + 1‖) := hmin
    _ ≤ 4 * (3 * x ^ (3 / 2 : ℝ)) / (‖s‖ * ‖s + 1‖) := by gcongr
    _ ≤ 4 * (3 * x ^ (3 / 2 : ℝ)) / s.im ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) him2_pos hden
    _ = 12 * x ^ (3 / 2 : ℝ) / s.im ^ 2 := by ring

private lemma sum_Icc_inv_sq_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Icc a b, (1 / ((n : ℝ) ^ 2)) ≤ 1 / ((a : ℝ) - 1) := by
  have htelescope :
      ∑ n ∈ Finset.Icc a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
        if a ≤ b then 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) else 0 := by
    induction b with
    | zero =>
        have hnot : ¬ a ≤ 0 := by omega
        have hIcc : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hnot, hIcc]
    | succ b ih =>
        by_cases h1 : b + 1 < a
        · have hnot : ¬ a ≤ b + 1 := by omega
          have hIcc : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          simp [hnot, hIcc]
        · by_cases h2 : b + 1 = a
          · subst h2
            simp
          · have hab : a ≤ b := by omega
            have hab1 : a ≤ b + 1 := by omega
            rw [Finset.sum_Icc_succ_top hab1, ih]
            simp only [hab, hab1, ↓reduceIte]
            have hcast : ((b + 1 : ℕ) : ℝ) - 1 = (b : ℝ) := by push_cast; ring
            rw [hcast]
            ring
  have hmono :
      ∑ n ∈ Finset.Icc a b, (1 / ((n : ℝ) ^ 2)) ≤
        ∑ n ∈ Finset.Icc a b, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans ha (Finset.mem_Icc.mp hn).1
    have hn_pos : 0 < (n : ℝ) := by linarith
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hmul : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : 1 / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hn_pos hn1_pos) hmul
    have h2 : 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    linarith
  refine hmono.trans (htelescope ▸ ?_)
  split_ifs
  · have hb_nn : 0 ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have ha1_pos : 0 < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    positivity

private lemma list_sum_map_norm_le_list_sum (L : List ℂ) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le a L.sum).trans (add_le_add le_rfl ih)

private lemma list_sum_map_le_length_mul {α : Type*} (L : List α) (w : α → ℝ) (C : ℝ)
    (hC : ∀ a ∈ L, w a ≤ C) :
    (L.map w).sum ≤ (L.length : ℝ) * C := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      have ha : w a ≤ C := hC a (List.mem_cons_self ..)
      have hL : (L.map w).sum ≤ (L.length : ℝ) * C :=
        ih fun z hz ↦ hC z (List.mem_cons_of_mem a hz)
      linarith

private lemma list_sum_map_le_sum_finset_filter {α ι : Type*} [DecidableEq ι]
    (L : List α) (B : Finset ι) (w : α → ℝ) (hw : ∀ a ∈ L, 0 ≤ w a)
    (P : ι → α → Prop) [∀ k, DecidablePred (P k)]
    (hcover : ∀ a ∈ L, ∃ k ∈ B, P k a) :
    (L.map w).sum ≤ ∑ k ∈ B, ((L.filter (P k)).map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have hsub := ih (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hcover x (List.mem_cons_of_mem a hx))
      have ha_nn : 0 ≤ w a := hw a (List.mem_cons_self ..)
      have hgrow : ∀ k : ι,
          ((L.filter (P k)).map w).sum ≤ (((a :: L).filter (P k)).map w).sum := by
        intro k
        by_cases hPk : P k a <;> simp [hPk, ha_nn]
      obtain ⟨k₀, hk₀, hPk₀⟩ := hcover a (List.mem_cons_self ..)
      have hsplit1 :
          ∑ k ∈ B, ((L.filter (P k)).map w).sum =
            ((L.filter (P k₀)).map w).sum +
              ∑ k ∈ B.erase k₀, ((L.filter (P k)).map w).sum :=
        (Finset.add_sum_erase B (fun k ↦ ((L.filter (P k)).map w).sum) hk₀).symm
      have hsplit2 :
          ∑ k ∈ B, (((a :: L).filter (P k)).map w).sum =
            (((a :: L).filter (P k₀)).map w).sum +
              ∑ k ∈ B.erase k₀, (((a :: L).filter (P k)).map w).sum :=
        (Finset.add_sum_erase B (fun k ↦ (((a :: L).filter (P k)).map w).sum) hk₀).symm
      have htail :
          ∑ k ∈ B.erase k₀, ((L.filter (P k)).map w).sum ≤
            ∑ k ∈ B.erase k₀, (((a :: L).filter (P k)).map w).sum :=
        Finset.sum_le_sum fun k _ ↦ hgrow k
      have hhead : (((a :: L).filter (P k₀)).map w).sum =
          w a + ((L.filter (P k₀)).map w).sum := by
        simp [hPk₀]
      simp only [List.map_cons, List.sum_cons]
      linarith

private lemma list_prod_sub_ne_zero (L : List ℂ) (w : ℂ) (hw : ∀ ρ ∈ L, w - ρ ≠ 0) :
    (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hw ρ (List.mem_cons_self ..))
        (ih fun r hr ↦ hw r (List.mem_cons_of_mem ρ hr))

private lemma pieceA_char_critical_line_bound {C₀ x h T' : ℝ}
    (hC₀ : 0 < C₀) (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4)
    (hT' : T' ≤ x ^ 4 + 1) (L : List ℂ)
    (hL_re : ∀ ρ ∈ L, ρ.re = 1 / 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    ‖-((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum‖ ≤
      140 * C₀ * h * Real.sqrt x * Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let L' : List ℂ := L.filter (fun ρ ↦ |ρ.im| < T')
  let K₀ : ℕ := Nat.ceil (x / h) + 1
  let K₂ : ℕ := Nat.ceil (x ^ 4 + 2)
  have h4_xh : 4 ≤ x / h := by
    rw [le_div_iff₀ hh_pos]
    linarith
  have hK₀_ge5 : 5 ≤ K₀ := by
    have h4c : (4 : ℝ) ≤ (Nat.ceil (x / h) : ℝ) := le_trans h4_xh (Nat.le_ceil _)
    have h4c' : 4 ≤ Nat.ceil (x / h) := by exact_mod_cast h4c
    omega
  have hK₂_ge : x ^ 4 + 2 ≤ (K₂ : ℝ) := Nat.le_ceil _
  have hK₂_lt : (K₂ : ℝ) < x ^ 4 + 3 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ x ^ 4 + 2)
    change (K₂ : ℝ) < x ^ 4 + 2 + 1 at hlt
    linarith
  have hcover : ∀ ρ ∈ L', ∃ k ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
      (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 := by
    intro ρ hρ
    have him : |ρ.im| < T' := of_decide_eq_true (List.mem_filter.mp hρ).2
    refine ⟨⌊ρ.im⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
    · exact Int.le_floor.mpr (by push_cast; linarith [neg_abs_le ρ.im])
    · have h2 : ρ.im < ((K₂ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [le_abs_self ρ.im]
      have hlt := Int.floor_lt.mpr h2
      omega
  have htri :
      ‖-(L'.map (secondDiffKernel x h)).sum‖ ≤
        ∑ k ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map
            (fun ρ ↦ ‖secondDiffKernel x h ρ‖)).sum := by
    rw [norm_neg]
    refine (list_sum_map_norm_le_list_sum _).trans ?_
    rw [List.map_map]
    exact list_sum_map_le_sum_finset_filter L' (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ))
      (fun ρ ↦ ‖secondDiffKernel x h ρ‖) (fun _ _ ↦ norm_nonneg _)
      (fun k ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) hcover
  have hcnt_k : ∀ k ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
      ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        5 * C₀ * Real.log x := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_abs : |(k : ℝ)| ≤ (K₂ : ℝ) := by
      rw [abs_le]
      constructor
      · exact_mod_cast hk.1
      · exact_mod_cast hk.2
    have hlog_k : Real.log (5 + |(k : ℝ)|) ≤ 5 * Real.log x := by
      have h5k : 5 + |(k : ℝ)| ≤ x ^ 5 := by
        have hx2 : 100 ≤ x ^ 2 := by nlinarith
        have hx4 : 10000 ≤ x ^ 4 := by nlinarith
        have h8x : 8 ≤ x ^ 4 * (x - 1) := by nlinarith
        linarith
      calc Real.log (5 + |(k : ℝ)|)
          ≤ Real.log (x ^ 5) := Real.log_le_log (by linarith [abs_nonneg (k : ℝ)]) h5k
        _ = 5 * Real.log x := by rw [Real.log_pow]; norm_cast
    have hlen_le :
        (L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
          (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length := by
      have hgen : ∀ (L₀ : List ℂ) (p q : ℂ → Bool),
          (L₀.filter (fun ρ ↦ q ρ && p ρ)).length ≤ (L₀.filter q).length := by
        intro L₀ p q
        induction L₀ with
        | nil => simp
        | cons ρ L₀ ih =>
            simp only [List.filter_cons]
            cases p ρ <;> cases q ρ <;> simp <;> omega
      dsimp [L']
      rw [List.filter_filter]
      exact hgen L (fun ρ ↦ decide (|ρ.im| < T')) (fun ρ ↦ decide (k ≤ ρ.im ∧ ρ.im < k + 1))
    calc ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ)
        ≤ ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) := by
            exact_mod_cast hlen_le
      _ ≤ C₀ * Real.log (5 + |(k : ℝ)|) := hL_cnt k
      _ ≤ C₀ * (5 * Real.log x) := mul_le_mul_of_nonneg_left hlog_k hC₀.le
      _ = 5 * C₀ * Real.log x := by ring
  let w : ℤ → ℝ := fun k ↦
    ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map
      (fun ρ ↦ ‖secondDiffKernel x h ρ‖)).sum
  have hw_nn : ∀ k : ℤ, 0 ≤ w k := by
    intro k
    dsimp [w]
    clear htri hcnt_k
    induction L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) with
    | nil => simp
    | cons a L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (norm_nonneg _) ih
  have hsplit_B :
      ∑ k ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ), w k =
        (∑ k ∈ (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ k.natAbs ≤ K₀), w k) +
          ∑ k ∈ (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ K₀ < k.natAbs), w k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ))
      (fun k ↦ k.natAbs ≤ K₀)]
    congr 1
    refine Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
  have hlow :
      (∑ k ∈ (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ k.natAbs ≤ K₀), w k) ≤
        20 * C₀ * h * Real.sqrt x * Real.log x := by
    have hpt_low : ∀ ρ ∈ L', ‖secondDiffKernel x h ρ‖ ≤ h ^ 2 / Real.sqrt x := by
      intro ρ hρ
      have hρL : ρ ∈ L := (List.mem_filter.mp hρ).1
      have hre := hL_re ρ hρL
      have hmin := (norm_secondDiffKernel_le_min hx_pos hh_pos.le (by linarith) (by linarith)).trans
        (min_le_left _ _)
      rw [hre, show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
        ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hmin
      exact hmin
    have hw_low : ∀ k ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
        w k ≤ 5 * C₀ * Real.log x * (h ^ 2 / Real.sqrt x) := by
      intro k hk
      dsimp [w]
      have hlen := list_sum_map_le_length_mul
        (L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))
        (fun ρ ↦ ‖secondDiffKernel x h ρ‖) (h ^ 2 / Real.sqrt x)
        fun ρ hρ ↦ hpt_low ρ (List.mem_filter.mp hρ).1
      exact hlen.trans (mul_le_mul_of_nonneg_right (hcnt_k k hk) (by positivity))
    have hsub : (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ k.natAbs ≤ K₀) ⊆
        Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      omega
    have hcard : ((Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)).card : ℝ) ≤ 4 * (x / h) := by
      have hc : (Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)).card = 2 * K₀ + 1 := by
        rw [Int.card_Icc]
        omega
      rw [hc]
      have hceil_lt : (Nat.ceil (x / h) : ℝ) < x / h + 1 := Nat.ceil_lt_add_one (by positivity)
      have hcast : ((2 * K₀ + 1 : ℕ) : ℝ) = 2 * (Nat.ceil (x / h) : ℝ) + 3 := by
        dsimp [K₀]; push_cast; ring
      rw [hcast]
      linarith
    have hx_sqrt : x / h * (h ^ 2 / Real.sqrt x) = h * Real.sqrt x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      field_simp [hh_pos.ne', hsq_ne]
      nlinarith [hsq]
    calc (∑ k ∈ (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ k.natAbs ≤ K₀), w k)
        ≤ ∑ k ∈ (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ k.natAbs ≤ K₀),
            5 * C₀ * Real.log x * (h ^ 2 / Real.sqrt x) := by
          refine Finset.sum_le_sum fun k hk ↦ hw_low k (Finset.mem_filter.mp hk).1
      _ ≤ ∑ _k ∈ Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ),
            5 * C₀ * Real.log x * (h ^ 2 / Real.sqrt x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ((Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)).card : ℝ) *
            (5 * C₀ * Real.log x * (h ^ 2 / Real.sqrt x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (x / h)) * (5 * C₀ * Real.log x * (h ^ 2 / Real.sqrt x)) := by gcongr
      _ = 20 * C₀ * (x / h * (h ^ 2 / Real.sqrt x)) * Real.log x := by ring
      _ = 20 * C₀ * h * Real.sqrt x * Real.log x := by rw [hx_sqrt]; ring
  have hhigh :
      (∑ k ∈ (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ K₀ < k.natAbs), w k) ≤
        120 * C₀ * h * Real.sqrt x * Real.log x := by
    let posMap : ℕ → ℤ := fun n ↦ ((n + 1 : ℕ) : ℤ)
    let negMap : ℕ → ℤ := fun n ↦ -(((n + 1 : ℕ) : ℤ))
    have hsub :
        (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ K₀ < k.natAbs) ⊆
          (Finset.Icc K₀ (K₂ - 1)).image posMap ∪ (Finset.Icc K₀ (K₂ - 1)).image negMap := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      let n : ℕ := k.natAbs - 1
      have hn_mem : n ∈ Finset.Icc K₀ (K₂ - 1) := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases Int.natAbs_eq k with hpos | hneg
      · left
        refine ⟨n, hn_mem, ?_⟩
        dsimp [posMap, n]
        omega
      · right
        refine ⟨n, hn_mem, ?_⟩
        dsimp [negMap, n]
        omega
    have hbucket_n : ∀ n ∈ Finset.Icc K₀ (K₂ - 1),
        w (posMap n) + w (negMap n) ≤
          120 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by
      intro n hn
      have hn_ge : K₀ ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_le : n ≤ K₂ - 1 := (Finset.mem_Icc.mp hn).2
      have hK₂_pos : 1 ≤ K₂ := by
        have hx2 : 4 ≤ x ^ 2 := by nlinarith
        have hx4 : 16 ≤ x ^ 4 := by nlinarith
        have h5K : (5 : ℝ) ≤ K₂ := by linarith
        exact_mod_cast (by linarith : (1 : ℝ) ≤ K₂)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 5 ≤ n := le_trans hK₀_ge5 hn_ge
        exact_mod_cast (by omega : 0 < n)
      have hpos_mem : posMap n ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ) := by
        rw [Finset.mem_Icc]; dsimp [posMap]; omega
      have hneg_mem : negMap n ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ) := by
        rw [Finset.mem_Icc]; dsimp [negMap]; omega
      have h_bound_sign : ∀ k : ℤ, k ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ) →
          (∀ ρ : ℂ, (k : ℝ) ≤ ρ.im → ρ.im < (k : ℝ) + 1 → (n : ℝ) ≤ |ρ.im|) →
          w k ≤ 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by
        intro k hk him_ge
        dsimp [w]
        have hpt : ∀ ρ ∈ L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1),
            ‖secondDiffKernel x h ρ‖ ≤ 12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2 := by
          intro ρ hρ
          have hρL : ρ ∈ L := (List.mem_filter.mp (List.mem_filter.mp hρ).1).1
          have hρ_im := of_decide_eq_true (List.mem_filter.mp hρ).2
          have hge := him_ge ρ hρ_im.1 hρ_im.2
          have him_ne : ρ.im ≠ 0 := by
            intro h0
            rw [h0, abs_zero] at hge
            linarith
          have him_sq : (n : ℝ) ^ 2 ≤ ρ.im ^ 2 := by
            rw [← sq_abs ρ.im]
            gcongr
          calc ‖secondDiffKernel x h ρ‖
              ≤ 12 * x ^ (3 / 2 : ℝ) / ρ.im ^ 2 :=
                norm_secondDiffKernel_half_high (by linarith) hh_pos.le hh2 (hL_re ρ hρL) him_ne
            _ ≤ 12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) him_sq
        have hlen := list_sum_map_le_length_mul
          (L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))
          (fun ρ ↦ ‖secondDiffKernel x h ρ‖) (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) hpt
        calc ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map
                (fun ρ ↦ ‖secondDiffKernel x h ρ‖)).sum
            ≤ ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) *
                (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) := hlen
          _ ≤ (5 * C₀ * Real.log x) * (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) := by
              gcongr; exact hcnt_k k hk
          _ = 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by ring
      have hw_pos : w (posMap n) ≤ 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by
        refine h_bound_sign (posMap n) hpos_mem fun ρ h1 _ ↦ ?_
        have hcast : ((posMap n : ℤ) : ℝ) = (n : ℝ) + 1 := by dsimp [posMap]; push_cast; ring
        rw [hcast] at h1
        exact le_trans (by linarith) (le_abs_self ρ.im)
      have hw_neg : w (negMap n) ≤ 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by
        refine h_bound_sign (negMap n) hneg_mem fun ρ _ h2 ↦ ?_
        have hcast : ((negMap n : ℤ) : ℝ) = -((n : ℝ) + 1) := by dsimp [negMap]; push_cast; ring
        rw [hcast] at h2
        have hlt : ρ.im < -(n : ℝ) := by linarith
        exact le_trans (by linarith) (neg_le_abs ρ.im)
      linarith
    have hinv_K₀ : 1 / ((K₀ : ℝ) - 1) ≤ h / x := by
      have hceil_ge : x / h ≤ (Nat.ceil (x / h) : ℝ) := Nat.le_ceil _
      have hK_eq : (K₀ : ℝ) - 1 = (Nat.ceil (x / h) : ℝ) := by dsimp [K₀]; push_cast; ring
      rw [hK_eq]
      calc 1 / (Nat.ceil (x / h) : ℝ)
          ≤ 1 / (x / h) := div_le_div_of_nonneg_left zero_le_one (div_pos hx_pos hh_pos) hceil_ge
        _ = h / x := by rw [one_div_div]
    have hx_32_div : x ^ (3 / 2 : ℝ) * (h / x) = h * Real.sqrt x := by
      have h32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      rw [h32]
      field_simp [hx_pos.ne']
    calc (∑ k ∈ (Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)).filter (fun k ↦ K₀ < k.natAbs), w k)
        ≤ ∑ k ∈ (Finset.Icc K₀ (K₂ - 1)).image posMap ∪ (Finset.Icc K₀ (K₂ - 1)).image negMap, w k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hw_nn _
      _ ≤ (∑ k ∈ (Finset.Icc K₀ (K₂ - 1)).image posMap, w k) +
            ∑ k ∈ (Finset.Icc K₀ (K₂ - 1)).image negMap, w k := by
          have hui := Finset.sum_union_inter (s₁ := (Finset.Icc K₀ (K₂ - 1)).image posMap)
            (s₂ := (Finset.Icc K₀ (K₂ - 1)).image negMap) (f := w)
          have hinter : 0 ≤ ∑ k ∈ (Finset.Icc K₀ (K₂ - 1)).image posMap ∩
              (Finset.Icc K₀ (K₂ - 1)).image negMap, w k :=
            Finset.sum_nonneg fun _ _ ↦ hw_nn _
          linarith
      _ = (∑ n ∈ Finset.Icc K₀ (K₂ - 1), w (posMap n)) +
            ∑ n ∈ Finset.Icc K₀ (K₂ - 1), w (negMap n) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ by dsimp [posMap] at h; omega),
            Finset.sum_image (fun a _ b _ h ↦ by dsimp [negMap] at h; omega)]
      _ = ∑ n ∈ Finset.Icc K₀ (K₂ - 1), (w (posMap n) + w (negMap n)) :=
          Finset.sum_add_distrib.symm
      _ ≤ ∑ n ∈ Finset.Icc K₀ (K₂ - 1),
            120 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) :=
          Finset.sum_le_sum hbucket_n
      _ = 120 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x *
            ∑ n ∈ Finset.Icc K₀ (K₂ - 1), (1 / ((n : ℝ) ^ 2)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 120 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((K₀ : ℝ) - 1)) := by
          gcongr
          exact sum_Icc_inv_sq_le K₀ (K₂ - 1) (by omega)
      _ ≤ 120 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (h / x) := by gcongr
      _ = 120 * C₀ * (x ^ (3 / 2 : ℝ) * (h / x)) * Real.log x := by ring
      _ = 120 * C₀ * h * Real.sqrt x * Real.log x := by rw [hx_32_div]; ring
  linarith [htri, hsplit_B, hlow, hhigh]

private lemma pieceB_char_quarter_line_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {C₁ x h T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4)
    (hT' : x ^ 4 ≤ T')
    (hVert14 : ∀ t : ℝ,
      ‖logDeriv (entireL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * Real.log (5 + |t|))
    (hlog_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv (entireL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-T') T')) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
        (-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      90 * C₁ * h * Real.sqrt x * Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hlogx_ge2 : 2 < Real.log x := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ x := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  let M : ℝ := x / h
  have hM_ge4 : 4 ≤ M := by dsimp [M]; rw [le_div_iff₀ hh_pos]; linarith
  have hM_pos : 0 < M := by linarith
  have hM_le_x : M ≤ x := div_le_self hx_pos.le hh1
  have hM_le_T' : M ≤ T' := by
    have hx4 : x ≤ x ^ 4 := by
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
      nlinarith
    linarith
  let g : ℝ → ℂ := fun y ↦
    (-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
      secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hker_cont : Continuous (fun y : ℝ ↦
        secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      (differentiableOn_secondDiffKernel hx_pos hh_pos.le).continuousOn.comp_continuous
        hs_cont fun y ↦ by simp
    exact hlog_cont.mul hker_cont.continuousOn
  have hg_int_sub : ∀ a b : ℝ, -T' ≤ a → b ≤ T' → a ≤ b →
      IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b ha hb hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact hg_cont.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsplit1 : (∫ y : ℝ in (-T')..T', g y) =
      (∫ y : ℝ in (-T')..(-M), g y) + (∫ y : ℝ in (-M)..T', g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub (-T') (-M) le_rfl (by linarith) (by linarith))
      (hg_int_sub (-M) T' (by linarith) le_rfl (by linarith))).symm
  have hsplit2 : (∫ y : ℝ in (-M)..T', g y) =
      (∫ y : ℝ in (-M)..M, g y) + (∫ y : ℝ in M..T', g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub (-M) M (by linarith) (by linarith) (by linarith))
      (hg_int_sub M T' (by linarith) le_rfl hM_le_T')).symm
  have hlow : ‖∫ y : ℝ in (-M)..M, g y‖ ≤ 4 * C₁ * h * Real.sqrt x * Real.log x := by
    have hpt : ∀ y ∈ Set.uIoc (-M) M,
        ‖g y‖ ≤ 2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy_abs : |y| ≤ M := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have h5y : 5 + |y| ≤ 2 * x := by linarith
      have hlog_y : Real.log (5 + |y|) ≤ 2 * Real.log x := by
        have hlog2 : Real.log 2 ≤ Real.log x :=
          Real.log_le_log (by norm_num) (by linarith)
        calc Real.log (5 + |y|)
            ≤ Real.log (2 * x) := Real.log_le_log (by linarith [abs_nonneg y]) h5y
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have hld : ‖-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          2 * C₁ * Real.log x := by
        rw [norm_neg]
        calc ‖logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ ≤ C₁ * (2 * Real.log x) := by gcongr
          _ = 2 * C₁ * Real.log x := by ring
      have hker : ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          h ^ 2 * x ^ (-(3 / 4 : ℝ)) := by
        have hmin := (norm_secondDiffKernel_le_min (x := x) (h := h)
          (s := (1 / 4 : ℂ) + (y : ℂ) * Complex.I)
          hx_pos hh_pos.le (by simp) (by simp; norm_num)).trans (min_le_left _ _)
        rw [show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).re - 1 = -(3 / 4 : ℝ) by simp; norm_num]
          at hmin
        exact hmin
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (2 * C₁ * Real.log x) * (h ^ 2 * x ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |M - (-M)| = 2 * (x / h) := by
      dsimp [M]; rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    have hx_14 : x * x ^ (-(3 / 4 : ℝ)) ≤ Real.sqrt x := by
      have h14 : x * x ^ (-(3 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
        calc x * x ^ (-(3 / 4 : ℝ))
            = x ^ (1 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hx_pos 1 (-(3 / 4 : ℝ))).symm
          _ = x ^ (1 / 4 : ℝ) := by norm_num
      rw [h14, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc ‖∫ y : ℝ in (-M)..M, g y‖
        ≤ (2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x) * |M - (-M)| := hle
      _ = 4 * C₁ * h * (x * x ^ (-(3 / 4 : ℝ))) * Real.log x := by
          rw [hlen]; field_simp [hh_pos.ne']; ring
      _ ≤ 4 * C₁ * h * Real.sqrt x * Real.log x := by gcongr
  have hhigh_pos : ∀ {y : ℝ}, M ≤ y →
      ‖g y‖ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
    intro y hy
    have hy4 : 4 ≤ y := hM_ge4.trans hy
    have hy_pos : 0 < y := by linarith
    have hlog_y : Real.log (5 + |y|) ≤ 16 * y ^ (1 / 4 : ℝ) := by
      rw [abs_of_pos hy_pos]
      have h1 := real_log_add_five_le_eight_rpow y hy_pos.le
      have h2 : (1 + y) ^ (1 / 4 : ℝ) ≤ 2 * y ^ (1 / 4 : ℝ) := by
        have h1y : 1 + y ≤ 2 * y := by linarith
        have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
        calc (1 + y) ^ (1 / 4 : ℝ)
            ≤ (2 * y) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) h1y (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hy_pos.le
          _ ≤ 2 * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
      linarith
    have hld : ‖-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        16 * C₁ * y ^ (1 / 4 : ℝ) := by
      rw [norm_neg]
      calc ‖logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ C₁ * Real.log (5 + |y|) := hVert14 y
        _ ≤ C₁ * (16 * y ^ (1 / 4 : ℝ)) := by gcongr
        _ = 16 * C₁ * y ^ (1 / 4 : ℝ) := by ring
    have hker : ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
      have hy2 : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le]
        norm_num
      calc ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ 12 * x ^ (5 / 4 : ℝ) / y ^ 2 :=
            norm_secondDiffKernel_quarter_high (by linarith) hh_pos.le hh2 hy_pos.ne'
        _ = 12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv (12 * x ^ (5 / 4 : ℝ)) (y ^ 2), hy2]
    dsimp [g]
    rw [norm_mul]
    calc ‖-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (16 * C₁ * y ^ (1 / 4 : ℝ)) * (12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ)) :=
          mul_le_mul hld hker (norm_nonneg _) (by positivity)
      _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (-2 : ℝ)) := by ring
      _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_add hy_pos]; norm_num
  have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)))
      MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl ?_) _
    rw [Set.uIcc_of_le hM_le_T'] at hy
    have : 0 < y := lt_of_lt_of_le hM_pos hy.1
    exact this.ne'
  have hx_M_eval : x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ)) ≤ h * Real.sqrt x * Real.log x := by
    have hM_rpow : M ^ (-(3 / 4 : ℝ)) = h ^ (3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by
      dsimp [M]
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.mpr hh_pos.le),
        Real.inv_rpow hh_pos.le, Real.rpow_neg hh_pos.le, inv_inv]
      ring
    have hx_54 : x ^ (5 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) = Real.sqrt x := by
      rw [← Real.rpow_add hx_pos, show (5 / 4 : ℝ) + -(3 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    have hh_34 : h ^ (3 / 4 : ℝ) ≤ h := by
      calc h ^ (3 / 4 : ℝ) ≤ h ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
        _ = h := Real.rpow_one h
    have h1_log : 1 ≤ Real.log x := by linarith
    rw [hM_rpow]
    calc x ^ (5 / 4 : ℝ) * (h ^ (3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)))
        = h ^ (3 / 4 : ℝ) * (x ^ (5 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ))) := by ring
      _ = h ^ (3 / 4 : ℝ) * Real.sqrt x := by rw [hx_54]
      _ ≤ h * Real.sqrt x := by gcongr
      _ = h * Real.sqrt x * 1 := by ring
      _ ≤ h * Real.sqrt x * Real.log x := by gcongr
  have hright : ‖∫ y : ℝ in M..T', g y‖ ≤ 256 * C₁ * h * Real.sqrt x * Real.log x := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := g) hM_le_T'
    have h2 : (∫ y : ℝ in M..T', ‖g y‖) ≤
        ∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hM_le_T'
        (hg_int_sub M T' (by linarith) le_rfl hM_le_T').norm hint_rpow fun y hy ↦ ?_
      exact hhigh_pos hy.1
    have h3 : (∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ))) =
        (192 * C₁ * x ^ (5 / 4 : ℝ)) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_rpow_neg_seven_fourths_le hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g y‖
        ≤ ∫ y : ℝ in M..T', ‖g y‖ := h1
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) := h2.trans_eq h3
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ((4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = 256 * C₁ * (x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by ring
      _ ≤ 256 * C₁ * (h * Real.sqrt x * Real.log x) := by gcongr
      _ = 256 * C₁ * h * Real.sqrt x * Real.log x := by ring
  have hleft : ‖∫ y : ℝ in (-T')..(-M), g y‖ ≤ 256 * C₁ * h * Real.sqrt x * Real.log x := by
    have hcomp : (∫ y : ℝ in (-T')..(-M), g y) = ∫ y : ℝ in M..T', g (-y) := by
      have h := intervalIntegral.integral_comp_neg (f := g) (a := M) (b := T')
      exact h.symm
    rw [hcomp]
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) (f := fun y : ℝ ↦ g (-y)) hM_le_T'
    have hg_neg_int : IntervalIntegrable (fun y : ℝ ↦ ‖g (-y)‖) MeasureTheory.volume M T' := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM_le_T']
      exact (hg_cont.comp continuous_neg.continuousOn fun y hy ↦
        ⟨by linarith [hy.2], by linarith [hy.1]⟩).norm
    have h2 : (∫ y : ℝ in M..T', ‖g (-y)‖) ≤
        ∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hM_le_T' hg_neg_int hint_rpow fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have h_abs : |-y| = y := by rw [abs_neg, abs_of_pos hy_pos]
      have h_sq : (-y) ^ 2 = y ^ 2 := neg_sq y
      have hy4 : 4 ≤ y := hM_ge4.trans hy.1
      have hlog_y : Real.log (5 + |-y|) ≤ 16 * y ^ (1 / 4 : ℝ) := by
        rw [h_abs]
        have h1 := real_log_add_five_le_eight_rpow y hy_pos.le
        have h2' : (1 + y) ^ (1 / 4 : ℝ) ≤ 2 * y ^ (1 / 4 : ℝ) := by
          have h1y : 1 + y ≤ 2 * y := by linarith
          have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
            have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
          calc (1 + y) ^ (1 / 4 : ℝ)
              ≤ (2 * y) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) h1y (by norm_num)
            _ = (2 : ℝ) ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hy_pos.le
            _ ≤ 2 * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
        linarith
      have hld : ‖-logDeriv (entireL χ) ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
          16 * C₁ * y ^ (1 / 4 : ℝ) := by
        rw [norm_neg]
        calc ‖logDeriv (entireL χ) ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |-y|) := hVert14 (-y)
          _ ≤ C₁ * (16 * y ^ (1 / 4 : ℝ)) := by gcongr
          _ = 16 * C₁ * y ^ (1 / 4 : ℝ) := by ring
      have hker : ‖secondDiffKernel x h ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
          12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
        have hy2 : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le]
          norm_num
        calc ‖secondDiffKernel x h ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ 12 * x ^ (5 / 4 : ℝ) / (-y) ^ 2 :=
              norm_secondDiffKernel_quarter_high (by linarith) hh_pos.le hh2 (neg_ne_zero.mpr hy_pos.ne')
          _ = 12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
              rw [h_sq, div_eq_mul_inv (12 * x ^ (5 / 4 : ℝ)) (y ^ 2), hy2]
      dsimp [g]
      rw [Complex.ofReal_neg, norm_mul]
      calc ‖-logDeriv (entireL χ) ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖ *
            ‖secondDiffKernel x h ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖
          ≤ (16 * C₁ * y ^ (1 / 4 : ℝ)) * (12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ)) :=
            mul_le_mul (by simpa using hld) (by simpa using hker) (norm_nonneg _) (by positivity)
        _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (-2 : ℝ)) := by ring
        _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add hy_pos]; norm_num
    have h3 : (∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ))) =
        (192 * C₁ * x ^ (5 / 4 : ℝ)) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_rpow_neg_seven_fourths_le hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g (-y)‖
        ≤ ∫ y : ℝ in M..T', ‖g (-y)‖ := h1
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) := h2.trans_eq h3
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ((4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = 256 * C₁ * (x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by ring
      _ ≤ 256 * C₁ * (h * Real.sqrt x * Real.log x) := by gcongr
      _ = 256 * C₁ * h * Real.sqrt x * Real.log x := by ring
  have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have htot : ‖∫ y : ℝ in (-T')..T', g y‖ ≤ 516 * C₁ * h * Real.sqrt x * Real.log x := by
    rw [hsplit1, hsplit2]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
    linarith
  rw [norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-T')..T', g y‖
      ≤ (1 / 6) * (516 * C₁ * h * Real.sqrt x * Real.log x) :=
        mul_le_mul hdiv_pi htot (norm_nonneg _) (by positivity)
    _ ≤ 90 * C₁ * h * Real.sqrt x * Real.log x := by
        have : 0 ≤ C₁ * h * Real.sqrt x * Real.log x := by positivity
        linarith

private lemma pieceC_char_horiz_tail_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {C₁ x h T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4) (hT' : x ^ 4 ≤ T')
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * Real.log (5 + |t|))
    (hHoriz : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
      ‖logDeriv (entireL χ) ((u : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ 4)) ^ 2 ∧
      ‖logDeriv (entireL χ) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ 4)) ^ 2)
    (hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL χ) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL χ) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      20000 * C₁ := by
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity : (0 : ℝ) < x ^ 4) hT'
  have hlog6T_sq : (Real.log (6 + x ^ 4)) ^ 2 ≤ 28 * x ^ 4 := by
    have h6T_pos : 0 < 6 + x ^ 4 := by positivity
    have h1 : Real.log (6 + x ^ 4) ≤ 2 * Real.sqrt (6 + x ^ 4) := by
      have hl : Real.log (6 + x ^ 4) = 2 * Real.log (Real.sqrt (6 + x ^ 4)) := by
        rw [Real.log_sqrt h6T_pos.le]; ring
      have h2 : Real.log (Real.sqrt (6 + x ^ 4)) ≤ Real.sqrt (6 + x ^ 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h6T_pos)
      linarith
    have hX4 : 6 ≤ x ^ 4 := by
      have h2 : 2 ≤ x := by linarith
      have hsq : 4 ≤ x ^ 2 := by nlinarith only [h2]
      nlinarith only [hsq]
    have hlog_nn : 0 ≤ Real.log (6 + x ^ 4) := Real.log_nonneg (by linarith)
    calc (Real.log (6 + x ^ 4)) ^ 2 ≤ (2 * Real.sqrt (6 + x ^ 4)) ^ 2 := by gcongr
      _ = 4 * (Real.sqrt (6 + x ^ 4)) ^ 2 := by ring
      _ = 4 * (6 + x ^ 4) := by rw [Real.sq_sqrt h6T_pos.le]
      _ ≤ 4 * (7 * x ^ 4) := by linarith
      _ = 28 * x ^ 4 := by ring
  have h_edge : ∀ s_im : ℝ, |s_im| = T' →
      (∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
        ‖logDeriv (entireL χ) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          C₁ * (Real.log (6 + x ^ 4)) ^ 2) →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL χ) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    intro s_im hs_im hld
    have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int_bnd :
        ‖∫ u : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv (entireL χ) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
              secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          (7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) fun u hu ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hu
        have hu1 : 1 / 4 ≤ u := hu.1.le
        have hu2 : u ≤ 2 := hu.2
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv (entireL χ) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            C₁ * (28 * x ^ 4) :=
          (hld u hu1 hu2).trans (mul_le_mul_of_nonneg_left hlog6T_sq hC₁.le)
        have hker := norm_secondDiffKernel_strip_le (x := x) (h := h)
          (s := (u : ℂ) + (s_im : ℂ) * Complex.I)
          (by linarith) hh_pos.le hh2 (by simp; linarith) (by simp; exact hu2)
        have him : ((u : ℂ) + (s_im : ℂ) * Complex.I).im = s_im := by simp
        rw [him, hs_im] at hker
        have hker' : ‖secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            1024 * x ^ 3 / x ^ 8 := by
          refine hker.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
          have hT'x4 : x ^ 4 ≤ 1 + T' := by linarith
          calc x ^ 8 = (x ^ 4) ^ 2 := by ring
            _ ≤ (1 + T') ^ 2 := by gcongr
        calc ‖logDeriv (entireL χ) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ *
              ‖secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖
            ≤ (C₁ * (28 * x ^ 4)) * (1024 * x ^ 3 / x ^ 8) :=
              mul_le_mul h1 hker' (norm_nonneg _) (by positivity)
          _ = C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8) := by ring
      · rw [show |(2 : ℝ) - 1 / 4| = 7 / 4 by norm_num]; ring
    rw [norm_mul, hnorm_pre]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have h28x : (28 : ℝ) * x ^ 4 * (1024 * x ^ 3 / x ^ 8) ≤ 1024 := by
      have h28 : 28 ≤ x := by linarith
      calc (28 : ℝ) * x ^ 4 * (1024 * x ^ 3 / x ^ 8)
          = 1024 * (28 / x) := by field_simp [hx_pos.ne']
        _ ≤ 1024 * 1 := by gcongr; rw [div_le_one hx_pos]; exact h28
        _ = 1024 := by ring
    calc (1 / (2 * Real.pi)) * ‖∫ u : ℝ in (1 / 4 : ℝ)..2, _‖
        ≤ (1 / 6) * ((7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8))) :=
          mul_le_mul hdiv_pi h_int_bnd (norm_nonneg _) (by positivity)
      _ = C₁ * (7 / 24 * (28 * x ^ 4 * (1024 * x ^ 3 / x ^ 8))) := by ring
      _ ≤ C₁ * (7 / 24 * 1024) := by gcongr
      _ ≤ 5000 * C₁ := by linarith
  have h_top := h_edge T' (abs_of_pos hT'_pos) fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).1
  have h_bot := h_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos])
    fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).2
  have h_tail :
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h_integrand_bnd : ∀ t : ℝ,
        ‖(-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (8192 * C₁ * x ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
      intro t
      have h1t_pos : 0 < 1 + |t| := by positivity
      rw [norm_mul, norm_neg]
      have hld := (hVert2 t).trans
        (mul_le_mul_of_nonneg_left (real_log_add_five_le_eight_rpow |t| (abs_nonneg t)) hC₁.le)
      have hker := norm_secondDiffKernel_strip_le (x := x) (h := h)
        (s := (2 : ℂ) + (t : ℂ) * Complex.I)
        (by linarith) hh_pos.le hh2 (by simp; norm_num) (by simp)
      have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him] at hker
      have hker' : ‖secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
        rwa [Real.rpow_neg h1t_pos.le, Real.rpow_two, ← div_eq_mul_inv]
      calc ‖logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
            mul_le_mul hld hker' (norm_nonneg _) (by positivity)
        _ = (8192 * C₁ * x ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
        _ = (8192 * C₁ * x ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add h1t_pos]; norm_num
    obtain ⟨hIoi74_int, hIoi74_val⟩ := integral_Ioi_one_add_rpow_neg_seven_fourths hT'_pos.le
    have hIoi_rpow_le : (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * x ^ (-3 : ℝ) := by
      rw [hIoi74_val]
      have h1T' : x ^ 4 ≤ 1 + T' := by linarith
      have hpow_le : (1 + T') ^ (-(3 / 4 : ℝ)) ≤ (x ^ 4) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1T' (by norm_num)
      have hx_pow : (x ^ 4) ^ (-(3 / 4 : ℝ)) = x ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat]
        congr 1; norm_num
      rw [hx_pow] at hpow_le
      gcongr
    have hcompl_eq : (Set.Icc (-T') T')ᶜ = Set.Iio (-T') ∪ Set.Ioi T' := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro h; by_cases ht : -T' ≤ t; exact Or.inr (h ht); exact Or.inl (not_le.mp ht)
      · rintro (h | h) ht; linarith; exact h
    have hdisj : Disjoint (Set.Iio (-T')) (Set.Ioi T') := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rw [Set.mem_Iio] at ht1; rw [Set.mem_Ioi] at ht2; linarith
    have hxx : x ^ 3 * x ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_natCast x 3, Nat.cast_ofNat, ← Real.rpow_add hx_pos]; norm_num
    have h_Ioi_tail :
        ‖∫ t : ℝ in Set.Ioi T',
            (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := hT'_pos.trans ht
        simpa [abs_of_pos ht_pos] using h_integrand_bnd t
      calc ‖∫ t : ℝ in Set.Ioi T', _‖
          ≤ ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hxx, mul_one]
    have h_Iio_tail :
        ‖∫ t : ℝ in Set.Iio (-T'),
            (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have himg_neg : Neg.neg '' Set.Ioi T' = Set.Iio (-T') := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨v, hv, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖) =
            ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL χ) ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL χ) ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (hT'_pos.trans ht)]
        simpa [ht_abs] using h_integrand_bnd (-t)
      calc ‖∫ t : ℝ in Set.Iio (-T'), _‖
          ≤ ∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ in Set.Ioi T', _ := hcov_neg
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.comp_neg.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hxx, mul_one]
    have h_total_tail :
        ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 22000 * C₁ := by
      rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hF₂_int.integrableOn hF₂_int.integrableOn]
      exact (norm_add_le _ _).trans (by linarith)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    rw [norm_mul, hnorm_pre]
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ, _‖
        ≤ (1 / 6) * (22000 * C₁) := mul_le_mul hdiv_pi h_total_tail (norm_nonneg _) (by positivity)
      _ ≤ 5000 * C₁ := by linarith
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  linarith [h_top, h_bot, h_tail]

end SecondDiffHelpers

/-- **T51.2 (Explicit-Constant `6 * 10^{10}` Second-Difference `psiOne` Bound Under `RiemannHypothesis`)**:
For all `x ≥ 100,000` and `1 ≤ h ≤ x / 4`,
`|secondDiffPsiOne x h - h ^ 2| ≤ (6 * (10 : ℝ) ^ (10 : ℕ)) * h * Real.sqrt x * Real.log x`. -/
theorem secondDiffPsiOne_sub_sq_le_explicit_of_rh (hRH : RiemannHypothesis)
    {x h : ℝ} (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4) :
    |secondDiffPsiOne x h - h ^ 2| ≤
      (6 * (10 : ℝ) ^ (10 : ℕ)) * h * Real.sqrt x * Real.log x := by
  obtain ⟨hVert, hDecomp⟩ := quarterLine_explicit_constants_of_rh hRH
  let C₀ : ℝ := 155
  let C₁ : ℝ := 2500000
  have hC₀ : 0 < C₀ := by norm_num
  have hC₁ : 0 < C₁ := by norm_num
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hlogx_ge2 : 2 < Real.log x := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ x := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlog_re2_cont :
      Continuous (fun t : ℝ ↦
        -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s; exact logDeriv_apply _ s
    have hnum : Continuous (fun t : ℝ ↦
        deriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL (1 : DirichletCharacter ℂ 1) _).deriv.differentiableOn.continuousOn.comp_continuous
        hs_cont fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL (1 : DirichletCharacter ℂ 1)).continuous.comp hs_cont
    rw [hld_eq]
    refine (hnum.div hden fun t ↦ ?_).neg
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 1 ≤ s.re := by simp [s]
    have hs1 : s ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this
    unfold entireL
    simp only [↓reduceIte]
    dsimp [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero_of_ne hs1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hs1) hs_re)
  have hint_rpow74 : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (7 / 4 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  have hsp_re2_int : ∀ y : ℝ, 1 ≤ y →
      MeasureTheory.Integrable (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro y hy
    have hy_pos : 0 < y := by linarith
    have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hs_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
      have := congr_arg Complex.re h0; simp at this
    have hs1_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := fun t h0 ↦ by
      have := congr_arg Complex.re h0; simp at this; norm_num at this
    have hpow_cont : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      Continuous.const_cpow (hs_cont.add continuous_const)
        (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
    have hden_cont : Continuous (fun t : ℝ ↦
        ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      hs_cont.mul (hs_cont.add continuous_const)
    have hcont : Continuous (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      hlog_re2_cont.mul (hpow_cont.div₀ hden_cont fun t ↦ mul_ne_zero (hs_ne t) (hs1_ne t))
    refine (hint_rpow74.const_mul (16 * C₁ * y ^ 3)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [smoothedPerronIntegrand]
    rw [norm_mul, norm_neg, norm_div]
    have hld : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|) := (hVert t).2
    have hlog_bnd : Real.log (5 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 4 : ℝ) :=
      real_log_add_five_le_eight_rpow |t| (abs_nonneg t)
    have hnum_norm : ‖(y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ = y ^ 3 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hre : (((2 : ℂ) + (t : ℂ) * Complex.I) + 1).re = 3 := by simp; norm_num
      rw [hre]; norm_cast
    have hden_ge : (1 + |t|) ^ 2 ≤ 2 * ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ := by
      have hs_sq : (1 + |t|) ^ 2 ≤ 2 * ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        have hnorm_sq : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = 4 + t ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
          have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
          nlinarith [sq_nonneg (|t| - 1)]
        have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
        rw [sq_abs] at h3
        rw [hnorm_sq]
        linarith
      have hs_le_s1 : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ≤
          ‖((2 : ℂ) + (t : ℂ) * Complex.I) + 1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; norm_num
      rw [norm_mul]
      nlinarith [norm_nonneg ((2 : ℂ) + (t : ℂ) * Complex.I)]
    have h1t_pos : 0 < 1 + |t| := by positivity
    have hden_pos : 0 < ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ :=
      norm_pos_iff.mpr (mul_ne_zero (hs_ne t) (hs1_ne t))
    have hinv_le : y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤ 2 * y ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg h1t_pos.le, Real.rpow_two]
      have h1 : 1 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤ 2 * ((1 + |t|) ^ 2)⁻¹ := by
        rw [one_div, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hden_pos]
        have : 1 ≤ 2 * ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ / (1 + |t|) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        calc (1 : ℝ) ≤ _ := this
          _ = _ := by ring
      calc y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖
          = y ^ 3 * (1 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖) := by ring
        _ ≤ y ^ 3 * (2 * ((1 + |t|) ^ 2)⁻¹) := by gcongr
        _ = 2 * y ^ 3 * ((1 + |t|) ^ 2)⁻¹ := by ring
    rw [hnum_norm]
    calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          (y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖)
        ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (2 * y ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
          mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_bnd hC₁.le)) hinv_le
            (by positivity) (by positivity)
      _ = (16 * C₁ * y ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
      _ = (16 * C₁ * y ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_add h1t_pos]; norm_num
  have hPerron_one : ∀ {y : ℝ}, 1 ≤ y →
      ((psiOne y - (y - 1) ^ 2 / 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro y hy
    have h := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two hy
    have hcast : ((psiOne y - (y - 1) ^ 2 / 2 : ℝ) : ℂ) =
        ((psiOne y - y ^ 2 / 2 : ℝ) : ℂ) + (y : ℂ) - (1 / 2 : ℂ) := by
      push_cast
      ring
    rw [hcast, h]
    ring
  have hcomb :
      ((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hdiff_eq : secondDiffPsiOne x h - h ^ 2 =
        (psiOne (x + 2 * h) - (x + 2 * h - 1) ^ 2 / 2) -
          2 * (psiOne (x + h) - (x + h - 1) ^ 2 / 2) +
          (psiOne x - (x - 1) ^ 2 / 2) := by
      unfold secondDiffPsiOne
      have hm := secondDiffPsiOne_mainTerm_eq x h
      linarith
    have hi0 := hsp_re2_int x (by linarith)
    have hi1 := hsp_re2_int (x + h) (by linarith)
    have hi2 := hsp_re2_int (x + 2 * h) (by linarith)
    have hcast_diff :
        ((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ) =
          ((psiOne (x + 2 * h) - (x + 2 * h - 1) ^ 2 / 2 : ℝ) : ℂ) -
            2 * ((psiOne (x + h) - (x + h - 1) ^ 2 / 2 : ℝ) : ℂ) +
            ((psiOne x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
      rw [hdiff_eq]
      push_cast
      ring
    rw [hcast_diff, hPerron_one (by linarith : 1 ≤ x + 2 * h),
      hPerron_one (by linarith : 1 ≤ x + h),
      hPerron_one (by linarith : 1 ≤ x)]
    have hfactor :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
              ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          2 * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
              ((2 : ℂ) + (t : ℂ) * Complex.I))) +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          (1 / (2 * Real.pi) : ℂ) *
            ((∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
              ((2 : ℂ) + (t : ℂ) * Complex.I)) -
              2 * (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                ((2 : ℂ) + (t : ℂ) * Complex.I)) +
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
    rw [hfactor]
    congr 1
    rw [← MeasureTheory.integral_const_mul (2 : ℂ),
      ← MeasureTheory.integral_sub hi2 (hi1.const_mul 2)]
    have hadd_eq :
        (∫ a : ℝ,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                ((2 : ℂ) + (a : ℂ) * Complex.I) -
              2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                ((2 : ℂ) + (a : ℂ) * Complex.I)) +
          ∫ a : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((2 : ℂ) + (a : ℂ) * Complex.I) =
        ∫ a : ℝ,
          (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
              ((2 : ℂ) + (a : ℂ) * Complex.I) -
            2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
              ((2 : ℂ) + (a : ℂ) * Complex.I)) +
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((2 : ℂ) + (a : ℂ) * Complex.I) :=
      (MeasureTheory.integral_add (hi2.sub (hi1.const_mul 2)) hi0).symm
    rw [hadd_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [smoothedPerronIntegrand, secondDiffKernel]
    ring
  have hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hi0 := hsp_re2_int x (by linarith)
    have hi1 := hsp_re2_int (x + h) (by linarith)
    have hi2 := hsp_re2_int (x + 2 * h) (by linarith)
    have heq : (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
              ((2 : ℂ) + (t : ℂ) * Complex.I) -
            2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
              ((2 : ℂ) + (t : ℂ) * Complex.I)) +
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      ext t; dsimp [smoothedPerronIntegrand, secondDiffKernel]; ring
    rw [heq]
    exact (hi2.sub (hi1.const_mul 2)).add hi0
  let T : ℝ := x ^ 4
  have hT_ge2 : 2 ≤ T := by
    dsimp [T]
    have h2x : 2 ≤ x := by linarith
    have h4x2 : 4 ≤ x ^ 2 := by nlinarith
    nlinarith
  obtain ⟨L, T', G, hT_le, hT'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp T hT_ge2
  have hT'_pos : 0 < T' := by
    have : 2 ≤ T' := hT_ge2.trans hT_le
    linarith
  have hG_nz' : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0 :=
    fun w hw1 hw2 hw3 hw4 ↦ hG_nz w hw1 hw2 (by linarith) (by linarith)
  have hL_mem' : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T' :=
    fun ρ hρ ↦ ⟨(hL_mem ρ hρ).1, (hL_mem ρ hρ).2.2.1, (hL_mem ρ hρ).2.2.2⟩
  have hK_diff : DifferentiableOn ℂ (secondDiffKernel x h)
      (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
    refine (differentiableOn_secondDiffKernel hx_pos hh_pos.le).mono fun s hs ↦ ?_
    have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at hre
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
  have hsplit :
      (∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T')..T',
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hF₂_int]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  have hsh := rect_shift_logDeriv_quarter_of_factorization
    (f := entireL (1 : DirichletCharacter ℂ 1)) (G := G) (K := secondDiffKernel x h)
    (L := L) (T' := T') hT'_pos hG_diff hG_nz' hProd hL_mem' hK_diff
  have hlog_re14_cont :
      ContinuousOn (fun t : ℝ ↦
        -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
        (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun t : ℝ ↦ (1 / 4 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s; exact logDeriv_apply _ s
    rw [hld_eq]
    have hnum : Continuous (fun t : ℝ ↦
        deriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL (1 : DirichletCharacter ℂ 1) _).deriv.differentiableOn.continuousOn.comp_continuous
        hs_cont fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL (1 : DirichletCharacter ℂ 1) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL (1 : DirichletCharacter ℂ 1)).continuous.comp hs_cont
    refine (hnum.continuousOn.div hden.continuousOn fun t ht ↦ ?_).neg
    let w : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I
    change entireL (1 : DirichletCharacter ℂ 1) w ≠ 0
    rw [hProd w]
    refine mul_ne_zero (hG_nz' w (by simp [w]) (by simp [w]; norm_num) (by simp [w]; linarith [ht.1])
      (by simp [w]; linarith [ht.2])) (list_prod_sub_ne_zero L w fun ρ hρ h0 ↦ ?_)
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  have hA := pieceA_char_critical_line_bound hC₀ hx hh1 hh2 hT'_le L
    (fun ρ hρ ↦ (hL_mem ρ hρ).1) hL_cnt
  have hB := pieceB_char_quarter_line_bound (1 : DirichletCharacter ℂ 1) hC₁ hx hh1 hh2 hT_le
    (fun t ↦ (hVert t).1) hlog_re14_cont
  have hC := pieceC_char_horiz_tail_bound (1 : DirichletCharacter ℂ 1) hC₁ hx hh1 hh2 hT_le
    (fun t ↦ (hVert t).2) hHoriz hF₂_int
  have h1_le_hrl : 1 ≤ h * Real.sqrt x * Real.log x := by
    have hsq1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog1 : 1 ≤ Real.log x := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ h * Real.sqrt x * Real.log x := by gcongr
  have hC' : 20000 * C₁ ≤ 20000 * C₁ * h * Real.sqrt x * Real.log x := by
    calc 20000 * C₁ = 20000 * C₁ * 1 := by ring
      _ ≤ 20000 * C₁ * (h * Real.sqrt x * Real.log x) := by gcongr
      _ = 20000 * C₁ * h * Real.sqrt x * Real.log x := by ring
  have hnorm_eq : |secondDiffPsiOne x h - h ^ 2| = ‖((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hcomb, hsplit, mul_add, hsh]
  have hrearr :
      -((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ y : ℝ in (-T')..T',
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        -((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ y : ℝ in (-T')..T',
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
  rw [hrearr]
  have hB_num : 140 * C₀ + 20090 * C₁ ≤ 6 * (10 : ℝ) ^ (10 : ℕ) := by
    dsimp [C₀, C₁]
    norm_num
  have hsum_le :
      ‖-((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ y : ℝ in (-T')..T',
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
        (140 * C₀ + 20090 * C₁) * h * Real.sqrt x * Real.log x := by
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith [hA, hB, hC, hC']
  exact hsum_le.trans (by gcongr)

/-- **T51.3 (Explicit-Constant Cramér Prime-Gap Bound Above `1,000,000` Under `RiemannHypothesis`)**:
For every `n : ℕ` with `1,000,000 ≤ nthPrime n`,
`(primeGap n : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)`. -/
theorem primeGap_le_explicit_sqrt_mul_log_of_rh (hRH : RiemannHypothesis)
    {n : ℕ} (hn : 1000000 ≤ nthPrime n) :
    (primeGap n : ℝ) ≤
      (10 : ℝ) ^ (12 : ℕ) * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ) := by
  let p : ℝ := (nthPrime n : ℝ)
  have hp_1m : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_ge1 : 1 ≤ Real.log p := by
    have hexp : Real.exp 1 ≤ p := (Real.exp_one_lt_d9.le).trans (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log p := Real.log_le_log (Real.exp_pos 1) hexp
  let B : ℝ := 6 * (10 : ℝ) ^ (10 : ℕ)
  let K : ℝ := B + 37
  let h : ℝ := K * Real.sqrt p * Real.log p
  have hh_ge1 : 1 ≤ h := by
    dsimp [h]
    have hK_ge1 : 1 ≤ K := by dsimp [K, B]; norm_num
    nlinarith
  have hh_pos : 0 < h := by linarith
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - p := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  rcases le_or_gt h (p / 4) with hh_le | hh_gt
  · have h2nd := secondDiffPsiOne_sub_sq_le_explicit_of_rh hRH (by linarith : 100000 ≤ p) hh_ge1 hh_le
    have h2nd_lower : h ^ 2 - B * h * Real.sqrt p * Real.log p ≤ secondDiffPsiOne p h := by
      linarith [(abs_le.mp h2nd).1]
    have hunsmooth := secondDiffPsiOne_le_mul_psi_sub p hh_pos
    have hid : h ^ 2 - B * h * Real.sqrt p * Real.log p =
        h * (37 * Real.sqrt p * Real.log p) := by
      dsimp [h, K]
      ring
    have hmul_le : h * (37 * Real.sqrt p * Real.log p) ≤
        h * (Chebyshev.psi (p + 2 * h) - Chebyshev.psi p) := by
      linarith
    have hpsi_diff : 37 * Real.sqrt p * Real.log p ≤ Chebyshev.psi (p + 2 * h) - Chebyshev.psi p :=
      le_of_mul_le_mul_left hmul_le hh_pos
    have htheta_le : Chebyshev.theta p ≤ Chebyshev.psi p := Chebyshev.theta_le_psi p
    have hpsi_sub_theta : Chebyshev.psi (p + 2 * h) - Chebyshev.theta (p + 2 * h) ≤
        3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) :=
      psi_sub_theta_le_explicit (p + 2 * h)
    have h3log4 : 3 * (Real.log 4 + 4) ≤ 18 := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4, Real.log_pow]
        norm_num
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsqrt_p2h : Real.sqrt (p + 2 * h) ≤ 2 * Real.sqrt p := by
      have hle4p : p + 2 * h ≤ 2 ^ 2 * p := by linarith
      have hsq4p : Real.sqrt (2 ^ 2 * p) = 2 * Real.sqrt p := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_le_sqrt hle4p).trans_eq hsq4p
    have hcost_lt : 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) <
        37 * Real.sqrt p * Real.log p := by
      have h1 : 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) ≤
          18 * Real.sqrt (p + 2 * h) :=
        mul_le_mul_of_nonneg_right h3log4 (Real.sqrt_nonneg _)
      have h2 : 18 * Real.sqrt (p + 2 * h) ≤ 36 * Real.sqrt p := by linarith
      have h3 : 36 * Real.sqrt p < 37 * Real.sqrt p * Real.log p := by nlinarith
      linarith
    have htheta : Chebyshev.theta p < Chebyshev.theta (p + 2 * h) := by linarith
    obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
    have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
    have hsucc_le : nthPrime (n + 1) ≤ q :=
      (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
    have hsucc_le_p2h : (nthPrime (n + 1) : ℝ) ≤ p + 2 * h :=
      (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
    have h2K : 2 * K ≤ (10 : ℝ) ^ (12 : ℕ) := by dsimp [K, B]; norm_num
    calc (primeGap n : ℝ) ≤ 2 * h := by linarith
      _ = (2 * K) * Real.sqrt p * Real.log p := by dsimp [h]; ring
      _ ≤ (10 : ℝ) ^ (12 : ℕ) * Real.sqrt p * Real.log p := by
          have hnn : 0 ≤ Real.sqrt p * Real.log p := mul_nonneg hsqrt_pos.le (by linarith)
          nlinarith
  · have hne0 : nthPrime n ≠ 0 := by omega
    obtain ⟨q, hq_prime, hq_lt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) hne0
    have hsucc_le : nthPrime (n + 1) ≤ q :=
      (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_lt
    have hsucc_le_2p : (nthPrime (n + 1) : ℝ) ≤ 2 * p := by
      dsimp [p]
      exact_mod_cast hsucc_le.trans hq_le
    have hgap_le_p : (primeGap n : ℝ) ≤ p := by linarith
    have h4K : 4 * K ≤ (10 : ℝ) ^ (12 : ℕ) := by dsimp [K, B]; norm_num
    calc (primeGap n : ℝ) ≤ p := hgap_le_p
      _ ≤ 4 * h := by linarith
      _ = (4 * K) * Real.sqrt p * Real.log p := by dsimp [h]; ring
      _ ≤ (10 : ℝ) ^ (12 : ℕ) * Real.sqrt p * Real.log p := by
          have hnn : 0 ≤ Real.sqrt p * Real.log p := mul_nonneg hsqrt_pos.le (by linarith)
          nlinarith

/-- **T51.4 (Explicit-Constant All-`n` `O(log p_n)` Andrica Bound Under `RiemannHypothesis`)**:
For **every** `n : ℕ` (`n = 0, 1, 2, ...`, zero cutoff, zero `∃ C`),
`andricaDiff n ≤ max 1 ((10 : ℝ) ^ (12 : ℕ) * Real.log (nthPrime n : ℝ))`. -/
theorem andricaDiff_le_explicit_log_of_rh (hRH : RiemannHypothesis) (n : ℕ) :
    andricaDiff n ≤ max 1 ((10 : ℝ) ^ (12 : ℕ) * Real.log (nthPrime n : ℝ)) := by
  rcases lt_or_ge (nthPrime n) 1000000 with hp_lt | hp_ge
  · exact (andricaAt_of_nthPrime_lt_1000000 hp_lt).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    let p : ℝ := (nthPrime n : ℝ)
    have hp_pos : 0 < p := by
      have : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp_ge
      linarith
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by
      have : (1 : ℝ) ≤ p := by
        have : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp_ge
        linarith
      exact this)
    have hlt := andricaDiff_lt_primeGap_div_two_sqrt n
    have hgap := primeGap_le_explicit_sqrt_mul_log_of_rh hRH hp_ge
    have hdiv : (primeGap n : ℝ) / (2 * Real.sqrt p) ≤
        ((10 : ℝ) ^ (12 : ℕ) / 2) * Real.log p := by
      have h1 : (primeGap n : ℝ) / (2 * Real.sqrt p) ≤
          ((10 : ℝ) ^ (12 : ℕ) * Real.sqrt p * Real.log p) / (2 * Real.sqrt p) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      have h2 : ((10 : ℝ) ^ (12 : ℕ) * Real.sqrt p * Real.log p) / (2 * Real.sqrt p) =
          ((10 : ℝ) ^ (12 : ℕ) / 2) * Real.log p := by
        field_simp [hsqrt_pos.ne']
      linarith
    have hhalf : ((10 : ℝ) ^ (12 : ℕ) / 2) * Real.log p ≤ (10 : ℝ) ^ (12 : ℕ) * Real.log p := by
      have : (10 : ℝ) ^ (12 : ℕ) / 2 ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hlog_nn
    exact hlt.le.trans (hdiv.trans hhalf)

/-- **T51.5 (Explicit-Constant All-`n` `O(log p_n)` Andrica Bound Under Solved GRH)**:
Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`, improving the explicit all-`n`
bound `max 1 (8016 * (log p_n)^4)` (`Andrica/ZeroBridgePhaseTransition.lean`) by three full powers of `log p_n`! -/
theorem andricaDiff_le_explicit_log_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] (n : ℕ) :
    andricaDiff n ≤ max 1 ((10 : ℝ) ^ (12 : ℕ) * Real.log (nthPrime n : ℝ)) :=
  andricaDiff_le_explicit_log_of_rh riemannHypothesis n

end Andrica
