import Andrica.SmoothedPerron
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Task T32 — Exact `psiOne` Mellin–Perron Representation on `Re s = 2`

Isolated Neon proof task for `Andrica/SmoothedPerron.lean` (Stage I, Wave 8).
Keep all public `theorem` names and signatures below byte-for-byte unchanged.
-/

namespace Andrica

set_option linter.concreteInstances false

private lemma vertical_factors_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 ∧
      ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = 0 := by rw [h0, Complex.zero_re]
    simp at hre
    linarith
  · intro h0
    have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp at hre
    linarith

private lemma integrable_cesaro_kernel {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hs : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hnum : Continuous (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1)) :=
    (hs.add continuous_const).const_cpow (Or.inl hy_ne)
  have hden : Continuous
      (fun t : ℝ ↦ ((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    hs.mul (hs.add continuous_const)
  have hcont : Continuous
      (fun t : ℝ ↦
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
    hnum.div₀ hden fun t ↦
      mul_ne_zero (vertical_factors_ne_zero hσ t).1 (vertical_factors_ne_zero hσ t).2
  have hdom := (integrable_smoothedPerron_kernel hσ).const_mul (y ^ (σ + 1))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : (s + 1).re = σ + 1 := by simp [s]
  apply le_of_eq
  calc ‖(y : ℂ) ^ (s + 1) / (s * (s + 1))‖
      = ‖(y : ℂ) ^ (s + 1)‖ * ‖(1 : ℂ) / (s * (s + 1))‖ := by
          rw [← norm_mul, mul_one_div]
    _ = y ^ (σ + 1) * ‖(1 : ℂ) / (s * (s + 1))‖ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hs_re]
    _ = y ^ (σ + 1) * ‖(1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))‖ := rfl

private theorem mellin_cesaro_kernel_vertical {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) =
      ((max (y - 1) 0 : ℝ) : ℂ) := by
  let f₁ : ℝ → ℂ := fun t ↦ ((max (1 - t) 0 : ℝ) : ℂ)
  let g₁ : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  let g₂ : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun u : ℝ ↦ (u : ℂ) ^ (1 : ℂ))
  let g : ℝ → ℂ := fun t ↦ g₁ t - g₂ t
  have hfg : Set.EqOn f₁ g (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht_pos, ht1⟩
      simp only [f₁, g, g₁, g₂, Set.indicator_of_mem hmem, Complex.cpow_one,
        max_eq_left (sub_nonneg.mpr ht1)]
      push_cast
      ring
    · push Not at ht1
      have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht1.not_ge h.2
      simp only [f₁, g, g₁, g₂, Set.indicator_of_notMem hnot, sub_zero,
        max_eq_right (sub_nonpos.mpr ht1.le), Complex.ofReal_zero]
  have hhasMellin : ∀ {s : ℂ}, 0 < s.re → HasMellin g s (1 / (s * (s + 1))) := by
    intro s hs
    have h1 : HasMellin g₁ s (1 / s) := hasMellin_one_Ioc hs
    have h2 : HasMellin g₂ s (1 / (s + 1)) :=
      hasMellin_cpow_Ioc (1 : ℂ) (by simpa using add_pos hs zero_lt_one)
    have hsub := hasMellin_sub h1.1 h2.1
    rw [h1.2, h2.2] at hsub
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h ↦ by
      have hre : (s + 1).re = 0 := by rw [h, Complex.zero_re]
      simp at hre
      linarith
    have heq : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by
      field_simp [hs0, hs1]
      ring
    exact ⟨hsub.1, hsub.2.trans heq⟩
  have hf_conv : MellinConvergent f₁ (σ : ℂ) := by
    have hσ_re : 0 < (σ : ℂ).re := by simpa using hσ
    have hg_conv := (hhasMellin hσ_re).1
    refine (MeasureTheory.integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi).mp hg_conv
    simp only [smul_eq_mul, hfg ht]
  have hmellin : ∀ t : ℝ,
      mellin f₁ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        1 / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
    intro t
    have hs_re : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
    have hg_val := (hhasMellin hs_re).2
    rw [← hg_val]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simp only [smul_eq_mul, hfg hu]
  have hvert : Complex.VerticalIntegrable (mellin f₁) σ := by
    rw [Complex.VerticalIntegrable]
    have hcongr : (fun t : ℝ ↦ mellin f₁ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      funext hmellin
    rw [hcongr]
    have hs : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous
        (fun t : ℝ ↦
          (1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
      continuous_const.div₀ (hs.mul (hs.add continuous_const)) fun t ↦
        mul_ne_zero (vertical_factors_ne_zero hσ t).1 (vertical_factors_ne_zero hσ t).2
    exact (MeasureTheory.integrable_norm_iff hcont.aestronglyMeasurable).mp
      (integrable_smoothedPerron_kernel hσ)
  have hf_cont : ContinuousAt f₁ y⁻¹ := by
    refine Continuous.continuousAt ?_
    exact Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)
  have hinv := mellinInv_mellin_eq σ f₁ (inv_pos.mpr hy) hf_conv hvert hf_cont
  have hinv' : (1 / (2 * Real.pi) : ℂ) *
      (∫ t : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)))) =
      f₁ y⁻¹ := by
    simpa only [mellinInv, Complex.real_smul, smul_eq_mul, hmellin, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using hinv
  have hmul := congrArg (fun z : ℂ ↦ (y : ℂ) * z) hinv'
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hlhs :
      (y : ℂ) *
        ((1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))))) =
      (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
    rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    change (y : ℂ) * (((y⁻¹ : ℝ) : ℂ) ^ (-s) * (1 / (s * (s + 1)))) =
      (y : ℂ) ^ (s + 1) / (s * (s + 1))
    have hpow : (y : ℂ) ^ (s + 1) = (y : ℂ) * (y : ℂ) ^ s := by
      rw [add_comm s 1, Complex.cpow_add _ _ hy_ne, Complex.cpow_one]
    rw [Complex.ofReal_inv, Complex.cpow_neg, Complex.inv_cpow_ofReal_nonneg hy.le, inv_inv, hpow]
    ring
  have hrhs : (y : ℂ) * f₁ y⁻¹ = ((max (y - 1) 0 : ℝ) : ℂ) := by
    simp only [f₁, ← Complex.ofReal_mul]
    congr 1
    rw [mul_max_of_nonneg _ _ hy.le, mul_sub, mul_one, mul_inv_cancel₀ hy.ne', mul_zero]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **T32a (Cesàro–Mellin Kernel Identity)**: For every `y > 0`, the vertical line integral of
`y ^ (s + 1) / (s * (s + 1))` along `Re s = 2` equals `(y - 1)₊ = max (y - 1) 0`. -/
theorem mellin_cesaro_kernel_vertical_two {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
      ((max (y - 1) 0 : ℝ) : ℂ) := by
  simpa using mellin_cesaro_kernel_vertical (by norm_num : (0 : ℝ) < 2) hy

/-- **T32b (Pole-Cleared Cesàro Kernel Identity)**: For every `x ≥ 1`, the vertical line integral
of `x ^ (s + 1) / ((s - 1) * s * (s + 1))` along `Re s = 2` equals `(x - 1) ^ 2 / 2`
(accounting for the residues at `s = 1`, `s = 0`, and `s = -1`). -/
theorem mellin_pole_cesaro_kernel_vertical_two {x : ℝ} (hx : 1 ≤ x) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
              ((2 : ℂ) + (t : ℂ) * Complex.I) *
              (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
      (((x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have h1 := mellin_cesaro_kernel_vertical (by norm_num : (0 : ℝ) < 1) hx_pos
  have h2 := mellin_cesaro_kernel_vertical (by norm_num : (0 : ℝ) < 2) hx_pos
  rw [max_eq_left (sub_nonneg.mpr hx)] at h1 h2
  have hint1 : MeasureTheory.Integrable
      (fun t : ℝ ↦
        (x : ℂ) *
          ((x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1)))) :=
    (integrable_cesaro_kernel (by norm_num : (0 : ℝ) < 1) hx_pos).const_mul (x : ℂ)
  have hint2 : MeasureTheory.Integrable
      (fun t : ℝ ↦
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
    integrable_cesaro_kernel (by norm_num : (0 : ℝ) < 2) hx_pos
  have hsplit : ∀ t : ℝ,
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
            ((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) =
        (1 / 2 : ℂ) *
          ((x : ℂ) *
              ((x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) -
            (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
    intro t
    let w : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).1
    have hw1_ne : w + 1 ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).2
    have hw2_ne : w + 2 ≠ 0 := by
      have h2f := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).2
      convert h2f using 1
      simp [w]
      ring
    have hpow : (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) =
        (x : ℂ) * (x : ℂ) ^ (w + 1) := by
      have hexp : (2 : ℂ) + (t : ℂ) * Complex.I + 1 = 1 + (w + 1) := by
        simp [w]
        ring
      rw [hexp, Complex.cpow_add _ _ hx_ne, Complex.cpow_one]
    have hs2 : (2 : ℂ) + (t : ℂ) * Complex.I = w + 1 := by simp [w]; ring
    have h11 : w + 1 - 1 = w := by ring
    have h12 : w + 1 + 1 = w + 2 := by ring
    rw [hpow, hs2, h11, h12]
    change (x : ℂ) * (x : ℂ) ^ (w + 1) / (w * (w + 1) * (w + 2)) =
      (1 / 2 : ℂ) *
        ((x : ℂ) * ((x : ℂ) ^ (w + 1) / (w * (w + 1))) -
          (x : ℂ) * (x : ℂ) ^ (w + 1) / ((w + 1) * (w + 2)))
    field_simp [hw_ne, hw1_ne, hw2_ne]
    ring
  have hint_eq :
      (∫ t : ℝ,
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
              ((2 : ℂ) + (t : ℂ) * Complex.I) *
              (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
        (1 / 2 : ℂ) *
          ((x : ℂ) *
              (∫ t : ℝ,
                (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                  (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) -
            ∫ t : ℝ,
              (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsplit),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint1 hint2,
      MeasureTheory.integral_const_mul]
  rw [hint_eq]
  have h1_clean :
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ,
            (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
        ((x - 1 : ℝ) : ℂ) := by
    simpa using h1
  have h2_clean :
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ,
            (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
        ((x - 1 : ℝ) : ℂ) := by
    simpa using h2
  calc (1 / (2 * Real.pi) : ℂ) *
        ((1 / 2 : ℂ) *
          ((x : ℂ) *
              (∫ t : ℝ,
                (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                  (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) -
            ∫ t : ℝ,
              (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))))
      = (1 / 2 : ℂ) *
          ((x : ℂ) *
              ((1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ,
                  (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                    (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1)))) -
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ,
                (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                  (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) := by
          ring
    _ = (1 / 2 : ℂ) * ((x : ℂ) * ((x - 1 : ℝ) : ℂ) - ((x - 1 : ℝ) : ℂ)) := by
          rw [h1_clean, h2_clean]
    _ = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
          push_cast
          ring

private lemma psiOne_term_integrable {x : ℝ} (hx : 0 < x) (n : ℕ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
            ((2 : ℂ) + (t : ℂ) * Complex.I) n *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) := by
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hs : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hterm : Continuous
        (fun t : ℝ ↦
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
            ((2 : ℂ) + (t : ℂ) * Complex.I) n) := by
      have heq : (fun t : ℝ ↦
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
            ((2 : ℂ) + (t : ℂ) * Complex.I) n) =
          fun t : ℝ ↦
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
        ext t
        rw [LSeries.term_def₀ (by simp)]
      rw [heq]
      exact continuous_const.mul (hs.neg.const_cpow (Or.inl hn_ne))
    have hnum : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1)) :=
      (hs.add continuous_const).const_cpow (Or.inl hx_ne)
    have hden : Continuous
        (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      hs.mul (hs.add continuous_const)
    have hker : Continuous
        (fun t : ℝ ↦
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
      hnum.div₀ hden fun t ↦
        mul_ne_zero (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).1
          (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).2
    have hcont : Continuous
        (fun t : ℝ ↦
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
              ((2 : ℂ) + (t : ℂ) * Complex.I) n *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) :=
      hterm.mul hker
    have hdom := (integrable_smoothedPerron_kernel (by norm_num : (0 : ℝ) < 2)).const_mul
      (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-2 : ℝ) * x ^ (3 : ℝ))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 2 := by simp [s]
    have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
    have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    rw [LSeries.term_def₀ (by simp), norm_mul, norm_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      hn_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, hs_re, hs1_re]
    have h1 : ‖(1 : ℂ) / (s * (s + 1))‖ = 1 / ‖s * (s + 1)‖ := by rw [norm_div, norm_one]
    have hcast2 : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = s := by simp [s]
    rw [hcast2, h1]
    apply le_of_eq
    ring

/-- **T32c (Termwise `psiOne` Mellin–Perron Representation)**: For every `x > 0`, `psiOne x` equals
the vertical line integral of `LSeries Λ (2 + t * I) * x ^ (3 + t * I) / ((2 + t * I) * (3 + t * I))`. -/
theorem psiOne_eq_lseries_vertical_two {x : ℝ} (hx : 0 < x) :
    ((psiOne x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ,
          LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
              ((2 : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
  let Λℂ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
  have hΛ0 : Λℂ 0 = 0 := by simp [Λℂ]
  let K : ℝ → ℂ := fun t ↦
    (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
      (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))
  let F : ℕ → ℝ → ℂ := fun n t ↦ LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n * K t
  have hLsumm : ∀ t : ℝ, LSeriesSummable Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    simpa [Λℂ] using ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := (2 : ℂ) + (t : ℂ) * Complex.I) (by simp)
  have hL_eq : ∀ t : ℝ, LSeries Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) * K t = ∑' n : ℕ, F n t := by
    intro t
    change (∑' n : ℕ, LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n) * K t = _
    exact ((hLsumm t).tsum_mul_right (K t)).symm
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n) := fun n ↦ psiOne_term_integrable hx n
  have hL2 : LSeriesSummable Λℂ (2 : ℂ) := by
    simpa [Λℂ] using ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
  have hL2_norm : Summable (fun n : ℕ ↦ ‖LSeries.term Λℂ (2 : ℂ) n‖) :=
    summable_norm_iff.mpr hL2
  let C : ℝ := x ^ (3 : ℝ) *
    ∫ t : ℝ, ‖(1 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))‖
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    have hnorm_eq : ∀ n : ℕ, ∫ t : ℝ, ‖F n t‖ = ‖LSeries.term Λℂ (2 : ℂ) n‖ * C := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [F, LSeries.term]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hfn : (fun t : ℝ ↦ ‖F n t‖) =
            fun t : ℝ ↦
              (‖LSeries.term Λℂ (2 : ℂ) n‖ * x ^ (3 : ℝ)) *
                ‖(1 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))‖ := by
          ext t
          let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
          have hs_re : s.re = 2 := by simp [s]
          have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
          have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
          change ‖LSeries.term Λℂ s n * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))‖ =
            ‖LSeries.term Λℂ (2 : ℂ) n‖ * x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖
          rw [norm_mul, LSeries.term_def₀ hΛ0, LSeries.term_def₀ hΛ0, norm_mul, norm_mul,
            norm_div, norm_div, hn_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hx,
            Complex.neg_re, hs_re, hs1_re, Complex.neg_re, Complex.re_ofNat, norm_one]
          ring
        rw [hfn, MeasureTheory.integral_const_mul]
        dsimp [C]
        ring
    simp_rw [hnorm_eq]
    exact hL2_norm.mul_right C
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm_eval : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, F n t) =
        ((ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 : ℝ) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [F, LSeries.term, Λℂ]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      have hFn : (fun t : ℝ ↦ F n t) =
          fun t : ℝ ↦
            (Λℂ n * (n : ℂ)) *
              (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
        ext t
        let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
        change LSeries.term Λℂ s n * ((x : ℂ) ^ (s + 1) / (s * (s + 1))) =
          (Λℂ n * (n : ℂ)) * (((x / (n : ℝ) : ℝ) : ℂ) ^ (s + 1) / (s * (s + 1)))
        have hnpow : ((n : ℝ) : ℂ) ^ (1 + s) = ((n : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ s := by
          have hn_r_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          rw [Complex.cpow_add _ _ hn_r_ne, Complex.cpow_one]
        rw [LSeries.term_def₀ hΛ0, Complex.ofReal_div,
          div_eq_mul_inv (x : ℂ) ((n : ℝ) : ℂ), ← Complex.ofReal_inv,
          Complex.mul_cpow_ofReal_nonneg hx.le (inv_nonneg.mpr hn_pos.le),
          Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hn_pos.le,
          Complex.cpow_neg, add_comm s 1, hnpow]
        have hns : (n : ℂ) ^ s ≠ 0 := by
          rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
          exact Or.inl hn_ne
        have hn_cast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
        rw [hn_cast]
        field_simp [hn_ne, hns]
      rw [hFn, MeasureTheory.integral_const_mul, mul_left_comm,
        mellin_cesaro_kernel_vertical_two (div_pos hx hn_pos)]
      have hreal : ArithmeticFunction.vonMangoldt n * ((n : ℝ) * max (x / (n : ℝ) - 1) 0) =
          ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 := by
        rw [mul_max_of_nonneg _ _ hn_pos.le, mul_sub, mul_one,
          mul_div_cancel₀ _ hn_pos.ne', mul_zero]
      have hc := congrArg ((↑) : ℝ → ℂ) hreal
      push_cast at hc
      simpa [Λℂ, mul_assoc] using hc
  have hsum_fin :
      (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 : ℝ) : ℂ)) =
        ((psiOne x : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
    · unfold psiOne
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Ioc.mp hn).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hlt : ⌊x⌋₊ < n := by
          by_contra hle
          push Not at hle
          exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩)
        have hx_lt : x < (n : ℝ) := (Nat.floor_lt hx.le).mp hlt
        rw [max_eq_right (sub_nonpos.mpr hx_lt.le), mul_zero, Complex.ofReal_zero]
  calc ((psiOne x : ℝ) : ℂ)
      = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 : ℝ) : ℂ) :=
          hsum_fin.symm
    _ = ∑' n : ℕ, (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, F n t) := by
          refine tsum_congr fun n ↦ (hterm_eval n).symm
    _ = (1 / (2 * Real.pi) : ℂ) * ∑' n : ℕ, ∫ t : ℝ, F n t := by
          rw [tsum_mul_left]
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ∑' n : ℕ, F n t := by
          rw [hswap]
    _ = (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ,
            LSeries Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) * K t := by
          congr 1
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hL_eq t).symm)

/-- **T32d (Exact Pole-Cleared `psiOne x - x^2 / 2` Mellin–Perron Representation)**: For every
`x ≥ 1`, `psiOne x - x^2 / 2` is given exactly by the `Re s = 2` vertical integral of
`smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x` minus `x - 1 / 2`
(equivalently `psiOne x - (x - 1)^2 / 2` equals the vertical integral directly). -/
theorem psiOne_sub_half_sq_eq_smoothedPerron_vertical_two {x : ℝ} (hx : 1 ≤ x) :
    ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        (x : ℂ) + (1 / 2 : ℂ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let Λℂ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
  have hΛ0 : Λℂ 0 = 0 := by simp [Λℂ]
  let f : ℝ → ℂ := fun t ↦
    LSeries Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) *
      ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
  let g : ℝ → ℂ := fun t ↦
    (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
      ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
        ((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))
  have hpoint : ∀ t : ℝ,
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (t : ℂ) * Complex.I) =
        f t - g t := by
    intro t
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 1 < s.re := by simp [s]
    have hL := LSeries_twist_vonMangoldt_eq_entireL (1 : DirichletCharacter ℂ 1) hs_re
    simp only [↓reduceIte] at hL
    have hcongr : LSeries (fun n ↦ (1 : DirichletCharacter ℂ 1) n * Λℂ n) s = LSeries Λℂ s := by
      refine LSeries_congr (fun {n} _ ↦ ?_) s
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]
    rw [hcongr] at hL
    have hneg : -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s = LSeries Λℂ s - 1 / (s - 1) := by
      linear_combination -hL
    have hs0 : s ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).1
    have hs1 : s + 1 ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).2
    have hs_sub1 : s - 1 ≠ 0 := by
      have h1 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).1
      convert h1 using 1
      simp [s]
      ring
    change (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) *
        ((x : ℂ) ^ (s + 1) / (s * (s + 1))) =
      LSeries Λℂ s * ((x : ℂ) ^ (s + 1) / (s * (s + 1))) -
        (x : ℂ) ^ (s + 1) / ((s - 1) * s * (s + 1))
    rw [hneg]
    field_simp [hs_sub1, hs0, hs1]
  have hf_int : MeasureTheory.Integrable f := by
    have hLsumm : ∀ t : ℝ, LSeriesSummable Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
      simpa [Λℂ] using ArithmeticFunction.LSeriesSummable_vonMangoldt
        (s := (2 : ℂ) + (t : ℂ) * Complex.I) (by simp)
    have hL2 : LSeriesSummable Λℂ (2 : ℂ) := by
      simpa [Λℂ] using ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
    let C : ℝ := ∑' n : ℕ, ‖LSeries.term Λℂ (2 : ℂ) n‖
    have hf_meas : MeasureTheory.AEStronglyMeasurable f := by
      have hsum_meas : ∀ N : ℕ, MeasureTheory.AEStronglyMeasurable
          (fun t : ℝ ↦ ∑ n ∈ Finset.range N,
            LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n *
              ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) :=
        fun N ↦ (MeasureTheory.integrable_finsetSum (Finset.range N) fun n _ ↦
          psiOne_term_integrable hx_pos n).aestronglyMeasurable
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hsum_meas
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have hhs : HasSum
          (fun n : ℕ ↦ LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))))
          (f t) :=
        (hLsumm t).hasSum.mul_right _
      exact hhs.tendsto_sum_nat
    have hdom := (integrable_smoothedPerron_kernel (by norm_num : (0 : ℝ) < 2)).const_mul
      (C * x ^ (3 : ℝ))
    refine hdom.mono' hf_meas (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hnormL : ‖LSeries Λℂ s‖ ≤ C := by
      have h1 : ‖∑' n : ℕ, LSeries.term Λℂ s n‖ ≤ ∑' n : ℕ, ‖LSeries.term Λℂ s n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_iff.mpr (hLsumm t))
      have h2 : (fun n : ℕ ↦ ‖LSeries.term Λℂ s n‖) = fun n : ℕ ↦ ‖LSeries.term Λℂ (2 : ℂ) n‖ := by
        ext n
        by_cases hn : n = 0
        · simp [hn, LSeries.term]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
          rw [LSeries.term_def₀ hΛ0, LSeries.term_def₀ hΛ0, norm_mul, norm_mul, hn_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          simp [s]
      simpa only [LSeries, h2, C] using h1
    have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
    have hcast2 : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = s := by simp [s]
    rw [hcast2]
    calc ‖f t‖
        = ‖LSeries Λℂ s‖ * ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖ := norm_mul _ _
      _ = ‖LSeries Λℂ s‖ * (x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖) := by
            rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs1_re, norm_div, norm_one]
            ring
      _ ≤ C * (x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖) := by
            gcongr
      _ = (C * x ^ (3 : ℝ)) * ‖(1 : ℂ) / (s * (s + 1))‖ := by ring
  have hg_int : MeasureTheory.Integrable g := by
    have hs : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hnum : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1)) :=
      (hs.add continuous_const).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
    have hden : Continuous
        (fun t : ℝ ↦
          (((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
            ((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      ((hs.sub continuous_const).mul hs).mul (hs.add continuous_const)
    have hcont : Continuous g := by
      refine hnum.div₀ hden fun t ↦ ?_
      have h0 : ((2 : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := by
        have h1 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).1
        convert h1 using 1
        simp
        ring
      obtain ⟨h1, h2⟩ := vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t
      exact mul_ne_zero (mul_ne_zero h0 h1) h2
    have hdom := (integrable_smoothedPerron_kernel (by norm_num : (0 : ℝ) < 2)).const_mul (x ^ (3 : ℝ))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
    have hs_sub1_ge : (1 : ℝ) ≤ ‖s - 1‖ := by
      have hre1 : (s - 1).re = 1 := by simp [s]; norm_num
      calc (1 : ℝ) = |(s - 1).re| := by rw [hre1, abs_one]
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
    have hcast2 : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = s := by simp [s]
    have hden_pos : 0 < 1 * ‖s * (s + 1)‖ := by
      obtain ⟨h1, h2⟩ := vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t
      exact mul_pos zero_lt_one (norm_pos_iff.mpr (mul_ne_zero h1 h2))
    rw [hcast2]
    calc ‖g t‖
        = ‖(x : ℂ) ^ (s + 1)‖ / (‖s - 1‖ * ‖s * (s + 1)‖) := by
            change ‖(x : ℂ) ^ (s + 1) / ((s - 1) * s * (s + 1))‖ = _
            rw [norm_div, mul_assoc (s - 1), norm_mul (s - 1)]
      _ ≤ x ^ (3 : ℝ) / (1 * ‖s * (s + 1)‖) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs1_re]
            gcongr
      _ = x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖ := by
            rw [norm_div, norm_one]
            ring
  have hint_eq :
      (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ, f t) - ∫ t : ℝ, g t := by
    rw [← MeasureTheory.integral_sub hf_int hg_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hint_eq, mul_sub]
  have hT32c := (psiOne_eq_lseries_vertical_two hx_pos).symm
  have hT32b := mellin_pole_cesaro_kernel_vertical_two hx
  change (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, f t) = ((psiOne x : ℝ) : ℂ) at hT32c
  change (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, g t) = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) at hT32b
  rw [hT32c, hT32b]
  push_cast
  ring

end Andrica
