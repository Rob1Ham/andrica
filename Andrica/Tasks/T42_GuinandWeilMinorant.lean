import Andrica.LFunctionGrowth
import Andrica.ShortIntervalKernel
import Andrica.PhaseTransition
import Andrica.ZeroCancellation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Task T42 — Arithmetic Fejér Tent Minorant & Exact `L¹` Spectral Gateway (`Prong 1`)

Isolated Neon proof task for `Andrica/GuinandWeil.lean` (Stage II, Wave 10 — Prong 1).
Keep all public `def` and `theorem` names and signatures below byte-for-byte unchanged.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Continuous non-negative Fejér tent weight `max (h - |m - (a + h)|) 0` supported strictly inside
`(a, a + 2 * h)`. -/
noncomputable def fejerTentWeight (a h : ℝ) (m : ℕ) : ℝ :=
  max (h - |(m : ℝ) - (a + h)|) 0

/-- Exact Cesàro–Fejér second-difference Mellin kernel
`((a + 2 * h)^(s + 1) - 2 * (a + h)^(s + 1) + a^(s + 1)) / (s * (s + 1))`. -/
noncomputable def fejerTentKernel (a h : ℝ) (s : ℂ) : ℂ :=
  (((a + 2 * h : ℝ) : ℂ) ^ (s + 1) -
      2 * ((a + h : ℝ) : ℂ) ^ (s + 1) +
      (a : ℂ) ^ (s + 1)) /
    (s * (s + 1))

private lemma psiOne_eq_sum_max {x B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    psiOne x =
      ∑ m ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt m * max (x - (m : ℝ)) 0 := by
  unfold psiOne
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊B⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxB)
  have hcongr :
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m * (x - (m : ℝ)) =
        ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt m * max (x - (m : ℝ)) 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : (m : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2) (Nat.floor_le hx0)
    rw [max_eq_left (sub_nonneg.mpr hm_le)]
  rw [hcongr]
  refine Finset.sum_subset hsub fun m hmB hmx ↦ ?_
  have hm_gt : ⌊x⌋₊ < m := by
    simp only [Finset.mem_Ioc, not_and, not_le] at hmB hmx
    exact hmx hmB.1
  have hx_lt : x < (m : ℝ) := (Nat.floor_lt hx0).mp hm_gt
  rw [max_eq_right (sub_nonpos.mpr hx_lt.le), mul_zero]

private lemma fejerTentWeight_eq_max_diff {a h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    max (a + 2 * h - (m : ℝ)) 0 - 2 * max (a + h - (m : ℝ)) 0 + max (a - (m : ℝ)) 0 =
      fejerTentWeight a h m := by
  unfold fejerTentWeight
  rcases le_or_gt (m : ℝ) (a + h) with hm1 | hm1
  · rw [abs_of_nonpos (sub_nonpos.mpr hm1)]
    rcases le_or_gt (m : ℝ) a with hm0 | hm0
    · rw [max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · have hmax1 : max (a + h - (m : ℝ)) 0 = 0 := max_eq_right (by linarith)
    have hmax2 : max (a - (m : ℝ)) 0 = 0 := max_eq_right (by linarith)
    rw [abs_of_pos (sub_pos.mpr hm1), hmax1, hmax2]
    rcases le_or_gt (m : ℝ) (a + 2 * h) with hm2 | hm2
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring

/-- **T42a (Exact Arithmetic Fejér Tent Identity for `psiOne`)**:
For any `0 ≤ a` and `0 < h`, the second difference `psiOne (a + 2 * h) - 2 * psiOne (a + h) + psiOne a`
cancels all integers `m ≤ ⌊a⌋₊` identically and equals the non-negative tent-weighted prime-power sum
on `Finset.Ioc ⌊a⌋₊ ⌊a + 2 * h⌋₊`. -/
theorem psiOne_second_diff_eq_sum_fejerTent {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    psiOne (a + 2 * h) - 2 * psiOne (a + h) + psiOne a =
      ∑ m ∈ Finset.Ioc ⌊a⌋₊ ⌊a + 2 * h⌋₊,
        ArithmeticFunction.vonMangoldt m * fejerTentWeight a h m := by
  have h1 := psiOne_eq_sum_max (by linarith : 0 ≤ a + 2 * h) le_rfl
  have h2 := psiOne_eq_sum_max (by linarith : 0 ≤ a + h) (by linarith : a + h ≤ a + 2 * h)
  have h3 := psiOne_eq_sum_max ha (by linarith : a ≤ a + 2 * h)
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hcongr :
      ∑ m ∈ Finset.Ioc 0 ⌊a + 2 * h⌋₊,
          (ArithmeticFunction.vonMangoldt m * max (a + 2 * h - (m : ℝ)) 0 -
            2 * (ArithmeticFunction.vonMangoldt m * max (a + h - (m : ℝ)) 0) +
            ArithmeticFunction.vonMangoldt m * max (a - (m : ℝ)) 0) =
        ∑ m ∈ Finset.Ioc 0 ⌊a + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * fejerTentWeight a h m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← fejerTentWeight_eq_max_diff hh.le m]
    ring
  rw [hcongr]
  refine (Finset.sum_subset (Finset.Ioc_subset_Ioc_left (Nat.zero_le _)) fun m hm0 hma ↦ ?_).symm
  simp only [Finset.mem_Ioc] at hm0 hma
  have hm_le_fl : m ≤ ⌊a⌋₊ := by
    by_contra! hlt
    exact hma ⟨hlt, hm0.2⟩
  have hm_le : (m : ℝ) ≤ a := le_trans (Nat.cast_le.mpr hm_le_fl) (Nat.floor_le ha)
  unfold fejerTentWeight
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), mul_zero]

/-- **T42b (Truncation-Free Shifted Fejér–Perron Spectral Identity Under Solved GRH)**:
Along any `1 / 2 < σ ≤ 2`, the Fejér tent prime-power sum minus `h ^ 2` equals the real part of the
absolutely convergent (`L¹`) vertical line integral of `(-logDeriv (entireL 1)) * fejerTentKernel a h`
with **zero truncation error** and **zero boundary discontinuity**. -/
theorem fejerTent_sub_sq_eq_spectral_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] {a h σ : ℝ}
    (ha : 1 ≤ a) (hh : 0 < h) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    (∑ m ∈ Finset.Ioc ⌊a⌋₊ ⌊a + 2 * h⌋₊,
        ArithmeticFunction.vonMangoldt m * fejerTentWeight a h m) - h ^ 2 =
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            fejerTentKernel a h ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
  rw [← psiOne_second_diff_eq_sum_fejerTent (by linarith : 0 ≤ a) hh]
  have h_eq1 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_strip_of_grh
    (by linarith : 1 ≤ a + 2 * h) hσ1 hσ2
  have h_eq2 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_strip_of_grh
    (by linarith : 1 ≤ a + h) hσ1 hσ2
  have h_eq3 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_strip_of_grh ha hσ1 hσ2
  have hint1 := integrable_smoothedPerronIntegrand_vertical_of_grh
    (by linarith : 0 < a + 2 * h) hσ1 hσ2
  have hint2 := integrable_smoothedPerronIntegrand_vertical_of_grh
    (by linarith : 0 < a + h) hσ1 hσ2
  have hint3 := integrable_smoothedPerronIntegrand_vertical_of_grh
    (by linarith : 0 < a) hσ1 hσ2
  have hc :
      (((psiOne (a + 2 * h) - 2 * psiOne (a + h) + psiOne a) - h ^ 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              fejerTentKernel a h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    have hint_comb :
        (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (a + 2 * h)
              ((σ : ℂ) + (t : ℂ) * Complex.I)) -
            2 * (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (a + h)
              ((σ : ℂ) + (t : ℂ) * Complex.I)) +
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) a
              ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              fejerTentKernel a h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      have hsub_int := MeasureTheory.integral_sub hint1 (hint2.const_mul 2)
      have hadd_int := MeasureTheory.integral_add (hint1.sub (hint2.const_mul 2)) hint3
      simp only [Pi.sub_apply] at hsub_int hadd_int
      rw [← MeasureTheory.integral_const_mul 2, ← hsub_int, ← hadd_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [smoothedPerronIntegrand, fejerTentKernel]
      ring
    rw [← hint_comb]
    push_cast at h_eq1 h_eq2 h_eq3 ⊢
    linear_combination h_eq1 - 2 * h_eq2 + h_eq3
  simpa only [Complex.ofReal_re] using congrArg Complex.re hc

/-- **T42c (Two-Regime Norm Bound on `fejerTentKernel`)**:
Double fundamental theorem of calculus suppresses low frequencies by `h ^ 2 * a ^ (s.re - 1)` while
preserving `O(‖s‖⁻²)` decay at high frequencies (`0 < a`, `0 ≤ h`, `0 ≤ s.re ≤ 1`). -/
theorem norm_fejerTentKernel_le_min {a h : ℝ} {s : ℂ}
    (ha : 0 < a) (hh : 0 ≤ h) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖fejerTentKernel a h s‖ ≤
      min (h ^ 2 * a ^ (s.re - 1))
        (4 * (a + 2 * h) ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)) := by
  refine le_min ?_ ?_
  · rcases eq_or_ne s 0 with rfl | hs
    · simp only [fejerTentKernel, zero_mul, div_zero, norm_zero]
      positivity
    · have hs1_ne : s + 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have h_id1 :
          ((a + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((a + h : ℝ) : ℂ) ^ (s + 1) + (a : ℂ) ^ (s + 1) =
            (s + 1) * ∫ v : ℝ in (0 : ℝ)..h,
              (((a + v + h : ℝ) : ℂ) ^ s - ((a + v : ℝ) : ℂ) ^ s) := by
        have h_split :
            ((a + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((a + h : ℝ) : ℂ) ^ (s + 1) + (a : ℂ) ^ (s + 1) =
              (((a + h + h : ℝ) : ℂ) ^ (s + 1) - ((a + h : ℝ) : ℂ) ^ (s + 1)) -
                (((a + h : ℝ) : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)) := by
          have h2h : a + 2 * h = a + h + h := by ring
          rw [h2h]
          ring
        rw [h_split, cpow_add_sub_cpow_eq_mul_integral (by linarith) hh (s + 1),
          cpow_add_sub_cpow_eq_mul_integral ha hh (s + 1)]
        simp only [add_sub_cancel_right]
        have hint1 :
            (∫ u : ℝ in (a + h)..(a + h + h), (u : ℂ) ^ s) =
              ∫ v : ℝ in (0 : ℝ)..h, ((a + v + h : ℝ) : ℂ) ^ s := by
          have hsh := intervalIntegral.integral_comp_add_right (a := 0) (b := h)
            (fun u : ℝ ↦ (u : ℂ) ^ s) (a + h)
          rw [zero_add, add_comm h (a + h)] at hsh
          rw [← hsh]
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          exact congrArg (· ^ s) (congrArg Complex.ofReal (by ring))
        have hint2 :
            (∫ u : ℝ in a..(a + h), (u : ℂ) ^ s) =
              ∫ v : ℝ in (0 : ℝ)..h, ((a + v : ℝ) : ℂ) ^ s := by
          have hsh := intervalIntegral.integral_comp_add_right (a := 0) (b := h)
            (fun u : ℝ ↦ (u : ℂ) ^ s) a
          rw [zero_add, add_comm h a] at hsh
          rw [← hsh]
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          exact congrArg (· ^ s) (congrArg Complex.ofReal (by ring))
        have hcont1 :
            IntervalIntegrable (fun v : ℝ ↦ ((a + v + h : ℝ) : ℂ) ^ s)
              MeasureTheory.volume 0 h := by
          refine ContinuousOn.intervalIntegrable_of_Icc hh ?_
          exact ContinuousOn.cpow_const
            (Complex.continuous_ofReal.comp (by continuity : Continuous fun v : ℝ ↦ a + v + h)).continuousOn
            fun v hv ↦ Complex.ofReal_mem_slitPlane.mpr (by linarith [hv.1])
        have hcont2 :
            IntervalIntegrable (fun v : ℝ ↦ ((a + v : ℝ) : ℂ) ^ s)
              MeasureTheory.volume 0 h := by
          refine ContinuousOn.intervalIntegrable_of_Icc hh ?_
          exact ContinuousOn.cpow_const
            (Complex.continuous_ofReal.comp (by continuity : Continuous fun v : ℝ ↦ a + v)).continuousOn
            fun v hv ↦ Complex.ofReal_mem_slitPlane.mpr (by linarith [hv.1])
        rw [hint1, hint2, ← mul_sub, ← intervalIntegral.integral_sub hcont1 hcont2]
      have h_id2 :
          (∫ v : ℝ in (0 : ℝ)..h, (((a + v + h : ℝ) : ℂ) ^ s - ((a + v : ℝ) : ℂ) ^ s)) =
            s * ∫ v : ℝ in (0 : ℝ)..h, ∫ u : ℝ in (a + v)..(a + v + h), (u : ℂ) ^ (s - 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le hh] at hv
        exact cpow_add_sub_cpow_eq_mul_integral (by linarith [hv.1]) hh s
      have hkernel :
          fejerTentKernel a h s =
            ∫ v : ℝ in (0 : ℝ)..h, ∫ u : ℝ in (a + v)..(a + v + h), (u : ℂ) ^ (s - 1) := by
        unfold fejerTentKernel
        rw [h_id1, h_id2]
        have hmul_eq :
            (s + 1) * (s * ∫ v : ℝ in (0 : ℝ)..h,
                ∫ u : ℝ in (a + v)..(a + v + h), (u : ℂ) ^ (s - 1)) =
              (s * (s + 1)) * ∫ v : ℝ in (0 : ℝ)..h,
                ∫ u : ℝ in (a + v)..(a + v + h), (u : ℂ) ^ (s - 1) := by ring
        rw [hmul_eq, mul_div_cancel_left₀ _ (mul_ne_zero hs hs1_ne)]
      rw [hkernel]
      have houter :
          ∀ v ∈ Set.uIoc 0 h,
            ‖∫ u : ℝ in (a + v)..(a + v + h), (u : ℂ) ^ (s - 1)‖ ≤ h * a ^ (s.re - 1) := by
        intro v hv
        rw [Set.uIoc_of_le hh] at hv
        have hinner :
            ∀ u ∈ Set.uIoc (a + v) (a + v + h), ‖(u : ℂ) ^ (s - 1)‖ ≤ a ^ (s.re - 1) := by
          intro u hu
          rw [Set.uIoc_of_le (by linarith)] at hu
          have hu_pos : 0 < u := by linarith [hv.1, hu.1]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
          simpa using Real.rpow_le_rpow_of_nonpos ha (by linarith [hv.1, hu.1])
            (by linarith : s.re - 1 ≤ 0)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hinner
        have habs : |(a + v + h) - (a + v)| = h := by
          rw [show (a + v + h) - (a + v) = h by ring, abs_of_nonneg hh]
        rw [habs, mul_comm] at hle
        exact hle
      have hle_out := intervalIntegral.norm_integral_le_of_norm_le_const houter
      have habs0 : |h - 0| = h := by rw [sub_zero, abs_of_nonneg hh]
      rw [habs0] at hle_out
      calc
        ‖∫ v : ℝ in (0 : ℝ)..h, ∫ u : ℝ in (a + v)..(a + v + h), (u : ℂ) ^ (s - 1)‖
          ≤ h * a ^ (s.re - 1) * h := hle_out
        _ = h ^ 2 * a ^ (s.re - 1) := by ring
  · unfold fejerTentKernel
    rw [norm_div, norm_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have ha1 : 0 < a + h := by linarith
    have ha2 : 0 < a + 2 * h := by linarith
    have hs1_nonneg : 0 ≤ s.re + 1 := by linarith
    have hle1 : (a + h) ^ (s.re + 1) ≤ (a + 2 * h) ^ (s.re + 1) :=
      Real.rpow_le_rpow ha1.le (by linarith) hs1_nonneg
    have hle2 : a ^ (s.re + 1) ≤ (a + 2 * h) ^ (s.re + 1) :=
      Real.rpow_le_rpow ha.le (by linarith) hs1_nonneg
    calc
      ‖((a + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((a + h : ℝ) : ℂ) ^ (s + 1) + (a : ℂ) ^ (s + 1)‖
        ≤ ‖((a + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((a + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(a : ℂ) ^ (s + 1)‖ := norm_add_le _ _
      _ ≤ ‖((a + 2 * h : ℝ) : ℂ) ^ (s + 1)‖ + ‖2 * ((a + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(a : ℂ) ^ (s + 1)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = (a + 2 * h) ^ (s.re + 1) + 2 * (a + h) ^ (s.re + 1) + a ^ (s.re + 1) := by
          rw [norm_mul, Complex.norm_ofNat,
            Complex.norm_cpow_eq_rpow_re_of_pos ha2,
            Complex.norm_cpow_eq_rpow_re_of_pos ha1,
            Complex.norm_cpow_eq_rpow_re_of_pos ha]
          simp
      _ ≤ 4 * (a + 2 * h) ^ (s.re + 1) := by linarith

private lemma theta_sub_theta_le_log_of_sub_le_one {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b - a ≤ 1) (hB1 : 1 ≤ B) (hbB : b ≤ B) :
    Chebyshev.theta b - Chebyshev.theta a ≤ Real.log B := by
  have hfl_le : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hfl_le_succ : ⌊b⌋₊ ≤ ⌊a⌋₊ + 1 := by
    rw [← Nat.floor_add_one ha]
    exact Nat.floor_mono (by linarith)
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB1
  rcases Nat.le_iff_lt_or_eq.mp hfl_le with hlt | heq
  · have hsucc : ⌊b⌋₊ = ⌊a⌋₊ + 1 := by omega
    unfold Chebyshev.theta
    rw [hsucc, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    simp only [add_sub_cancel_left]
    split_ifs
    · refine Real.log_le_log (by positivity) ?_
      have hcast : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ b := by
        rw [← hsucc]
        exact Nat.floor_le (le_trans ha hab)
      exact le_trans hcast hbB
    · exact hlogB_nonneg
  · unfold Chebyshev.theta
    rw [heq, sub_self]
    exact hlogB_nonneg

/-- **T42d (Endgame Gateway 1B — Fejér Tent Spectral Minorant Implies `AndricaAt n`)**:
Under `[Fact DirichletLNonvanishingRightOfHalf]`, for `n : ℕ` with `1,000,000 ≤ nthPrime n`,
setting `a = nthPrime n` and `h = √p_n + 1 / 2` (`a + 2 * h = (√p_n + 1)^2`), if along some
`1 / 2 < σ ≤ 2` the real part of the `L¹`-convergent Fejér spectral integral exceeds
`-(h ^ 2 - 2 * h * (Real.log (a + 2 * h)) ^ 2)`, then `AndricaAt n` holds! -/
theorem andricaAt_of_fejerTent_spectral_bound
    [Fact DirichletLNonvanishingRightOfHalf] {n : ℕ} (hn : 1000000 ≤ nthPrime n)
    {σ : ℝ} (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2)
    (hspec :
      -( ((Real.sqrt (nthPrime n : ℝ) + 1 / 2) ^ 2) -
          2 * (Real.sqrt (nthPrime n : ℝ) + 1 / 2) *
            (Real.log ((Real.sqrt (nthPrime n : ℝ) + 1) ^ 2)) ^ 2 ) <
        ((1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              fejerTentKernel (nthPrime n : ℝ) (Real.sqrt (nthPrime n : ℝ) + 1 / 2)
                ((σ : ℂ) + (t : ℂ) * Complex.I)).re) :
    AndricaAt n := by
  by_contra hnot
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  set b : ℝ := (Real.sqrt p + 1) ^ 2
  have hp_ge : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hp_ge2 : 2 ≤ p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by
    dsimp [h]
    linarith
  have hb_eq : p + 2 * h = b := by
    dsimp [h, b]
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith
  have hpb : p ≤ b := by linarith
  have hb2 : 2 ≤ b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hθ_not : ¬ (Chebyshev.theta p < Chebyshev.theta b) := by
    rw [← andricaAt_iff_theta_lt_sq n]
    exact hnot
  have hθ_eq : Chebyshev.theta b = Chebyshev.theta p :=
    le_antisymm (not_lt.mp hθ_not) (Chebyshev.theta_mono hpb)
  let N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNp : ⌊Real.log p / Real.log 2⌋₊ ≤ N := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log hp_pos hpb) (Real.log_pos (by norm_num)).le
  have hψ_b := Chebyshev.psi_eq_theta_add_sum_theta' hb2 (le_rfl : N ≤ N)
  have hψ_p := Chebyshev.psi_eq_theta_add_sum_theta' hp_ge2 hNp
  have hψ_sub :
      Chebyshev.psi b - Chebyshev.psi p =
        ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k))) := by
    rw [hψ_b, hψ_p, hθ_eq]
    have hcancel :
        (Chebyshev.theta p + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n))) -
            (Chebyshev.theta p + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n))) =
          (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n))) -
            (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n))) := by
      ring
    rw [hcancel, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ k ∈ Finset.Icc 2 N,
        Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k)) ≤ Real.log b := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hexp_pos : (0 : ℝ) < (1 : ℝ) / k := by positivity
    have hexp_le_one : (1 : ℝ) / k ≤ 1 := by
      rw [div_le_one hk_pos]
      exact_mod_cast (by omega : 1 ≤ k)
    have hdiff_le : b ^ ((1 : ℝ) / k) - p ^ ((1 : ℝ) / k) ≤ 1 := by
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · have h1 : b ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt p + 1 := by
          dsimp [b]
          norm_num
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
        have h2 : p ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt p := by
          norm_num
          rw [← Real.sqrt_eq_rpow]
        rw [h1, h2]
        linarith
      · have hexp_lt1 : (1 : ℝ) / k < 1 := by
          rw [div_lt_one hk_pos]
          exact_mod_cast (by omega : 1 < k)
        have hmvt := rpow_sub_rpow_le_of_pos hp_pos hpb hexp_pos hexp_lt1
        have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hk_inv : (1 : ℝ) / k ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3'
        have hexp_sub : (1 : ℝ) / k - 1 ≤ -(1 / 2 : ℝ) := by linarith
        have hrpow_le : p ^ ((1 : ℝ) / k - 1) ≤ (Real.sqrt p)⁻¹ := by
          have hle := Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_sub
          rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow] at hle
          exact hle
        have hbp : b - p = 2 * Real.sqrt p + 1 := by
          dsimp [b]
          have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
          nlinarith
        calc
          b ^ ((1 : ℝ) / k) - p ^ ((1 : ℝ) / k)
            ≤ (1 / (k : ℝ)) * p ^ ((1 : ℝ) / k - 1) * (b - p) := hmvt
          _ ≤ (1 / 3) * (Real.sqrt p)⁻¹ * (2 * Real.sqrt p + 1) := by
              rw [hbp]
              gcongr
          _ = 2 / 3 + 1 / (3 * Real.sqrt p) := by
              have hsq_ne : Real.sqrt p ≠ 0 := (by linarith : 0 < Real.sqrt p).ne'
              field_simp
          _ ≤ 1 := by
              have hinv : 1 / (3 * Real.sqrt p) ≤ 1 / 3 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              linarith
    have hpow_le : p ^ ((1 : ℝ) / k) ≤ b ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow hp_pos.le hpb hexp_pos.le
    have hpow_le_b : b ^ ((1 : ℝ) / k) ≤ b := by
      simpa using Real.rpow_le_rpow_of_exponent_le hb1 hexp_le_one
    exact theta_sub_theta_le_log_of_sub_le_one (by positivity) hpow_le hdiff_le hb1 hpow_le_b
  have hlog_b_pos : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hN_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log b := by
    have hcard : (Finset.Icc 2 N).card ≤ N := by
      rw [Nat.card_Icc]
      omega
    have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
      Nat.floor_le (div_nonneg hlog_b_pos (Real.log_pos (by norm_num)).le)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hinv_log2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.log_pos (by norm_num)) (by norm_num)]
      linarith
    calc
      ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
      _ ≤ Real.log b / Real.log 2 := hN_real
      _ = Real.log b * (Real.log 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.log b * 2 := mul_le_mul_of_nonneg_left hinv_log2 hlog_b_pos
      _ = 2 * Real.log b := by ring
  have hψ_jump : Chebyshev.psi b - Chebyshev.psi p ≤ 2 * (Real.log b) ^ 2 := by
    rw [hψ_sub]
    calc
      ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k)))
        ≤ ∑ _k ∈ Finset.Icc 2 N, Real.log b := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 N).card : ℝ) * Real.log b := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log b) * Real.log b := mul_le_mul_of_nonneg_right hN_le hlog_b_pos
      _ = 2 * (Real.log b) ^ 2 := by ring
  have hspec_eq := fejerTent_sub_sq_eq_spectral_of_grh hp_ge1 hh_pos hσ1 hσ2
  have hsum_gt :
      2 * h * (Real.log b) ^ 2 <
        ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m := by
    have hlt : -(h ^ 2 - 2 * h * (Real.log b) ^ 2) <
        (∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m) - h ^ 2 := by
      rw [hspec_eq]
      exact hspec
    linarith
  have hsum_le :
      ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m ≤
        h * (Chebyshev.psi b - Chebyshev.psi p) := by
    have hle_wt :
        ∀ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m ≤
            ArithmeticFunction.vonMangoldt m * h := by
      intro m _
      refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
      unfold fejerTentWeight
      exact max_le (sub_le_self h (abs_nonneg _)) hh_pos.le
    have hsub_sdiff :
        ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊, ArithmeticFunction.vonMangoldt m =
          Chebyshev.psi b - Chebyshev.psi p := by
      rw [hb_eq]
      unfold Chebyshev.psi
      have hsub1 : Finset.Ioc 0 ⌊p⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
        Finset.Ioc_subset_Ioc_right (Nat.floor_mono hpb)
      have hsdiff : Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊p⌋₊ = Finset.Ioc ⌊p⌋₊ ⌊b⌋₊ := by
        ext m
        simp only [Finset.mem_sdiff, Finset.mem_Ioc]
        omega
      have hs := Finset.sum_sdiff hsub1 (f := fun m ↦ ArithmeticFunction.vonMangoldt m)
      rw [hsdiff] at hs
      linarith
    calc
      ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m
        ≤ ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊, ArithmeticFunction.vonMangoldt m * h :=
          Finset.sum_le_sum hle_wt
      _ = h * ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊, ArithmeticFunction.vonMangoldt m := by
          rw [← Finset.sum_mul, mul_comm]
      _ = h * (Chebyshev.psi b - Chebyshev.psi p) := by rw [hsub_sdiff]
  have hcontr : h * (Chebyshev.psi b - Chebyshev.psi p) ≤ 2 * h * (Real.log b) ^ 2 := by
    calc
      h * (Chebyshev.psi b - Chebyshev.psi p)
        ≤ h * (2 * (Real.log b) ^ 2) := mul_le_mul_of_nonneg_left hψ_jump hh_pos.le
      _ = 2 * h * (Real.log b) ^ 2 := by ring
  linarith

end Andrica
