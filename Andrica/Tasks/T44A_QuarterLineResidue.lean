import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Task `T44A` — Rectangle Cauchy Residue Formula & Factored `logDeriv` Contour Shift

Isolated Neon proof task (`Andrica/Tasks/T44A_QuarterLineResidue.lean`).
Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
Read `research/mathlib_kb/14_wave11_quarter_line_residue_selberg.md` first!
-/

namespace Andrica

private noncomputable def rectIntegral (g : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, g ((x : ℂ) + (c : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, g ((x : ℂ) + (d : ℂ) * Complex.I)) +
    Complex.I * (∫ y : ℝ in c..d, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I * (∫ y : ℝ in c..d, g ((a : ℂ) + (y : ℂ) * Complex.I))

private lemma rectIntegral_eq_zero_of_differentiableOn {g : ℂ → ℂ} {a b c d : ℝ}
    (hg : DifferentiableOn ℂ g (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectIntegral g a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((a : ℂ) + (c : ℂ) * Complex.I) ((b : ℂ) + (d : ℂ) * Complex.I) (by simpa using hg)
  simpa [rectIntegral, smul_eq_mul] using h

private lemma rectIntegral_split_x {g : ℂ → ℂ} {a x₁ b c d : ℝ}
    (hc1 : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ) * Complex.I))
      MeasureTheory.volume a x₁)
    (hc2 : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ) * Complex.I))
      MeasureTheory.volume x₁ b)
    (hd1 : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (d : ℂ) * Complex.I))
      MeasureTheory.volume a x₁)
    (hd2 : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (d : ℂ) * Complex.I))
      MeasureTheory.volume x₁ b) :
    rectIntegral g a b c d = rectIntegral g a x₁ c d + rectIntegral g x₁ b c d := by
  simp only [rectIntegral]
  rw [← intervalIntegral.integral_add_adjacent_intervals hc1 hc2,
    ← intervalIntegral.integral_add_adjacent_intervals hd1 hd2]
  ring

private lemma rectIntegral_split_y {g : ℂ → ℂ} {a b c y₁ d : ℝ}
    (ha1 : IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume c y₁)
    (ha2 : IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume y₁ d)
    (hb1 : IntervalIntegrable (fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume c y₁)
    (hb2 : IntervalIntegrable (fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume y₁ d) :
    rectIntegral g a b c d = rectIntegral g a b c y₁ + rectIntegral g a b y₁ d := by
  simp only [rectIntegral]
  rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2,
    ← intervalIntegral.integral_add_adjacent_intervals hb1 hb2]
  ring

private lemma intervalIntegral_change_var_symm (h : ℝ → ℂ) (c₀ r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in (c₀ - r)..(c₀ + r), h t) =
      (r : ℂ) * ∫ u : ℝ in (-1 : ℝ)..1, h (c₀ + r * u) := by
  have h1 : (∫ x : ℝ in (-r)..r, h (x + c₀)) = ∫ t : ℝ in (c₀ - r)..(c₀ + r), h t := by
    simp [sub_eq_add_neg, add_comm c₀]
  have h2 : (∫ u : ℝ in (-1 : ℝ)..1, h (c₀ + r * u)) =
      (r : ℂ)⁻¹ * ∫ x : ℝ in (-r)..r, h (x + c₀) := by
    have := intervalIntegral.integral_comp_mul_left (f := fun x ↦ h (x + c₀))
      (a := -1) (b := 1) hr.ne'
    simp only [mul_neg, mul_one, Complex.real_smul, Complex.ofReal_inv] at this
    simpa [add_comm c₀] using this
  rw [← h1, h2]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp [hrC]

private lemma intervalIntegral_odd_one_add_sq :
    (∫ u : ℝ in (-1 : ℝ)..1, u / (1 + u ^ 2)) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ u / (1 + u ^ 2))
    (a := (-1 : ℝ)) (b := 1)
  have hneg : (∫ u : ℝ in (-1 : ℝ)..1, (-u) / (1 + (-u) ^ 2)) =
      -(∫ u : ℝ in (-1 : ℝ)..1, u / (1 + u ^ 2)) := by
    have hfun : (fun u : ℝ ↦ (-u) / (1 + (-u) ^ 2)) = (fun u : ℝ ↦ -(u / (1 + u ^ 2))) := by
      ext u
      ring
    rw [hfun, intervalIntegral.integral_neg]
  simp only [neg_neg] at hcomp
  linarith

private lemma intervalIntegral_inv_one_add_sq_symm :
    (∫ u : ℝ in (-1 : ℝ)..1, (1 + u ^ 2)⁻¹) = Real.pi / 2 := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) MeasureTheory.volume (-1) 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.inv₀ (continuous_const.add (continuous_id.pow 2))
      (fun (u : ℝ) ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arctan)
    (fun x _ ↦ Real.hasDerivAt_arctan' x) hint, Real.arctan_neg, Real.arctan_one]
  ring

private lemma intervalIntegrable_inv_one_add_sq_complex :
    IntervalIntegrable (fun u : ℝ ↦ (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) MeasureTheory.volume (-1) 1 := by
  refine Continuous.intervalIntegrable ?_ _ _
  refine Complex.continuous_ofReal.comp ?_
  exact Continuous.inv₀ (continuous_const.add (continuous_id.pow 2))
    (fun (u : ℝ) ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))

private lemma intervalIntegrable_odd_one_add_sq_complex :
    IntervalIntegrable (fun u : ℝ ↦ ((u / (1 + u ^ 2) : ℝ) : ℂ)) MeasureTheory.volume (-1) 1 := by
  refine Continuous.intervalIntegrable ?_ _ _
  refine Complex.continuous_ofReal.comp ?_
  exact Continuous.div continuous_id (continuous_const.add (continuous_id.pow 2))
    (fun (u : ℝ) ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))

/-- **T44A.1**: Cauchy integral of `(z - ρ)⁻¹` around any rectangle `[a, b] × [c, d]` strictly
containing `ρ` (`a < ρ.re < b`, `c < ρ.im < d`) equals `2 * π * I`. -/
theorem integral_boundary_rect_sub_inv_eq {a b c d : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    (∫ x : ℝ in a..b, (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)⁻¹) -
      (∫ x : ℝ in a..b, (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)⁻¹) +
      Complex.I * (∫ y : ℝ in c..d, (((b : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹) -
      Complex.I * (∫ y : ℝ in c..d, (((a : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  change rectIntegral (fun w ↦ (w - ρ)⁻¹) a b c d = 2 * (Real.pi : ℂ) * Complex.I
  set r : ℝ := min (min (ρ.re - a) (b - ρ.re)) (min (ρ.im - c) (d - ρ.im)) / 2
  have hr : 0 < r := by
    have h1 : 0 < ρ.re - a := sub_pos.mpr ha
    have h2 : 0 < b - ρ.re := sub_pos.mpr hb
    have h3 : 0 < ρ.im - c := sub_pos.mpr hc
    have h4 : 0 < d - ρ.im := sub_pos.mpr hd
    positivity
  have hx1 : a < ρ.re - r := by
    have : r ≤ (ρ.re - a) / 2 := by
      simpa [r] using div_le_div_of_nonneg_right
        (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hx2 : ρ.re + r < b := by
    have : r ≤ (b - ρ.re) / 2 := by
      simpa [r] using div_le_div_of_nonneg_right
        (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hy1 : c < ρ.im - r := by
    have : r ≤ (ρ.im - c) / 2 := by
      simpa [r] using div_le_div_of_nonneg_right
        (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hy2 : ρ.im + r < d := by
    have : r ≤ (d - ρ.im) / 2 := by
      simpa [r] using div_le_div_of_nonneg_right
        (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hdiff_sub : ∀ {u₁ u₂ v₁ v₂ : ℝ},
      (∀ w ∈ Set.uIcc u₁ u₂ ×ℂ Set.uIcc v₁ v₂, w ≠ ρ) →
      DifferentiableOn ℂ (fun w ↦ (w - ρ)⁻¹) (Set.uIcc u₁ u₂ ×ℂ Set.uIcc v₁ v₂) := by
    intro u₁ u₂ v₁ v₂ hne
    refine DifferentiableOn.inv (differentiableOn_id.sub (differentiableOn_const ρ)) ?_
    intro w hw
    exact sub_ne_zero.mpr (hne w hw)
  have h_horiz_c : Continuous (fun x : ℝ ↦ (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) (fun x hzero ↦ ?_)
    have him := congrArg Complex.im (sub_eq_zero.mp hzero)
    simp at him
    linarith
  have h_horiz_d : Continuous (fun x : ℝ ↦ (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) (fun x hzero ↦ ?_)
    have him := congrArg Complex.im (sub_eq_zero.mp hzero)
    simp at him
    linarith
  have h_vert_x1 : Continuous (fun y : ℝ ↦ (((ρ.re - r : ℝ) + (y : ℂ) * Complex.I) - ρ)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) (fun y hzero ↦ ?_)
    have hre := congrArg Complex.re (sub_eq_zero.mp hzero)
    simp at hre
    linarith
  have h_vert_x2 : Continuous (fun y : ℝ ↦ (((ρ.re + r : ℝ) + (y : ℂ) * Complex.I) - ρ)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) (fun y hzero ↦ ?_)
    have hre := congrArg Complex.re (sub_eq_zero.mp hzero)
    simp at hre
    linarith
  have hsplit_x1 := rectIntegral_split_x (g := fun w ↦ (w - ρ)⁻¹) (a := a) (x₁ := ρ.re - r)
    (b := b) (c := c) (d := d)
    (h_horiz_c.intervalIntegrable _ _) (h_horiz_c.intervalIntegrable _ _)
    (h_horiz_d.intervalIntegrable _ _) (h_horiz_d.intervalIntegrable _ _)
  have hsplit_x2 := rectIntegral_split_x (g := fun w ↦ (w - ρ)⁻¹) (a := ρ.re - r)
    (x₁ := ρ.re + r) (b := b) (c := c) (d := d)
    (h_horiz_c.intervalIntegrable _ _) (h_horiz_c.intervalIntegrable _ _)
    (h_horiz_d.intervalIntegrable _ _) (h_horiz_d.intervalIntegrable _ _)
  have hsplit_y1 := rectIntegral_split_y (g := fun w ↦ (w - ρ)⁻¹) (a := ρ.re - r)
    (b := ρ.re + r) (c := c) (y₁ := ρ.im - r) (d := d)
    (h_vert_x1.intervalIntegrable _ _) (h_vert_x1.intervalIntegrable _ _)
    (h_vert_x2.intervalIntegrable _ _) (h_vert_x2.intervalIntegrable _ _)
  have hsplit_y2 := rectIntegral_split_y (g := fun w ↦ (w - ρ)⁻¹) (a := ρ.re - r)
    (b := ρ.re + r) (c := ρ.im - r) (y₁ := ρ.im + r) (d := d)
    (h_vert_x1.intervalIntegrable _ _) (h_vert_x1.intervalIntegrable _ _)
    (h_vert_x2.intervalIntegrable _ _) (h_vert_x2.intervalIntegrable _ _)
  have hzero_left : rectIntegral (fun w ↦ (w - ρ)⁻¹) a (ρ.re - r) c d = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn (hdiff_sub ?_)
    intro w hw hweq
    have hmem : w.re ∈ Set.Icc a (ρ.re - r) := by
      simpa [Set.uIcc_of_le hx1.le] using hw.1
    linarith [hmem.2, congrArg Complex.re hweq]
  have hzero_right : rectIntegral (fun w ↦ (w - ρ)⁻¹) (ρ.re + r) b c d = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn (hdiff_sub ?_)
    intro w hw hweq
    have hmem : w.re ∈ Set.Icc (ρ.re + r) b := by
      simpa [Set.uIcc_of_le hx2.le] using hw.1
    linarith [hmem.1, congrArg Complex.re hweq]
  have hzero_bot : rectIntegral (fun w ↦ (w - ρ)⁻¹) (ρ.re - r) (ρ.re + r) c (ρ.im - r) = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn (hdiff_sub ?_)
    intro w hw hweq
    have hmem : w.im ∈ Set.Icc c (ρ.im - r) := by
      simpa [Set.uIcc_of_le hy1.le] using hw.2
    linarith [hmem.2, congrArg Complex.im hweq]
  have hzero_top : rectIntegral (fun w ↦ (w - ρ)⁻¹) (ρ.re - r) (ρ.re + r) (ρ.im + r) d = 0 := by
    refine rectIntegral_eq_zero_of_differentiableOn (hdiff_sub ?_)
    intro w hw hweq
    have hmem : w.im ∈ Set.Icc (ρ.im + r) d := by
      simpa [Set.uIcc_of_le hy2.le] using hw.2
    linarith [hmem.1, congrArg Complex.im hweq]
  have hred : rectIntegral (fun w ↦ (w - ρ)⁻¹) a b c d =
      rectIntegral (fun w ↦ (w - ρ)⁻¹) (ρ.re - r) (ρ.re + r) (ρ.im - r) (ρ.im + r) := by
    rw [hsplit_x1, hzero_left, zero_add, hsplit_x2, hzero_right, add_zero,
      hsplit_y1, hzero_bot, zero_add, hsplit_y2, hzero_top, add_zero]
  rw [hred]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h_even_C :
      (∫ u : ℝ in (-1 : ℝ)..1, (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by
    have := Complex.ofRealLI.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (f := fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (a := (-1 : ℝ)) (b := 1)
    simpa [Complex.ofRealLI_apply, intervalIntegral_inv_one_add_sq_symm] using this
  have h_odd_C : (∫ u : ℝ in (-1 : ℝ)..1, ((u / (1 + u ^ 2) : ℝ) : ℂ)) = 0 := by
    have := Complex.ofRealLI.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (f := fun u : ℝ ↦ u / (1 + u ^ 2)) (a := (-1 : ℝ)) (b := 1)
    simpa [Complex.ofRealLI_apply, intervalIntegral_odd_one_add_sq] using this
  have he1 : (∫ x : ℝ in (ρ.re - r)..(ρ.re + r),
      (((x : ℂ) + ((ρ.im - r : ℝ) : ℂ) * Complex.I) - ρ)⁻¹) =
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral_change_var_symm _ ρ.re r hr, ← intervalIntegral.integral_const_mul]
    have hfun : (fun u : ℝ ↦ (r : ℂ) * (((↑(ρ.re + r * u) + ↑(ρ.im - r) * Complex.I) - ρ)⁻¹)) =
        (fun u : ℝ ↦ ((u / (1 + u ^ 2) : ℝ) : ℂ) +
          Complex.I * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) := by
      ext u
      have hden : (1 + (u : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
      have hz : ((↑(ρ.re + r * u) + ↑(ρ.im - r) * Complex.I) - ρ) =
          (r : ℂ) * ((u : ℂ) - Complex.I) := by
        apply Complex.ext <;> simp
      rw [hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hrC, one_mul]
      have hz2 : ((u : ℂ) - Complex.I) ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this
      push_cast
      field_simp [hz2, hden]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_odd_one_add_sq_complex
      (intervalIntegrable_inv_one_add_sq_complex.const_mul Complex.I),
      intervalIntegral.integral_const_mul, h_odd_C, h_even_C, zero_add]
  have he2 : (∫ x : ℝ in (ρ.re - r)..(ρ.re + r),
      (((x : ℂ) + ((ρ.im + r : ℝ) : ℂ) * Complex.I) - ρ)⁻¹) =
      -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    rw [intervalIntegral_change_var_symm _ ρ.re r hr, ← intervalIntegral.integral_const_mul]
    have hfun : (fun u : ℝ ↦ (r : ℂ) * (((↑(ρ.re + r * u) + ↑(ρ.im + r) * Complex.I) - ρ)⁻¹)) =
        (fun u : ℝ ↦ ((u / (1 + u ^ 2) : ℝ) : ℂ) -
          Complex.I * (((1 + u ^ 2)⁻¹ : ℝ) : ℂ)) := by
      ext u
      have hden : (1 + (u : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
      have hz : ((↑(ρ.re + r * u) + ↑(ρ.im + r) * Complex.I) - ρ) =
          (r : ℂ) * ((u : ℂ) + Complex.I) := by
        apply Complex.ext <;> simp
      rw [hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hrC, one_mul]
      have hz2 : ((u : ℂ) + Complex.I) ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this
      push_cast
      field_simp [hz2, hden]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_odd_one_add_sq_complex
      (intervalIntegrable_inv_one_add_sq_complex.const_mul Complex.I),
      intervalIntegral.integral_const_mul, h_odd_C, h_even_C, zero_sub]
  have he3 : (∫ y : ℝ in (ρ.im - r)..(ρ.im + r),
      (((↑(ρ.re + r) + (y : ℂ) * Complex.I) - ρ)⁻¹)) =
      ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral_change_var_symm _ ρ.im r hr, ← intervalIntegral.integral_const_mul]
    have hfun : (fun u : ℝ ↦ (r : ℂ) * (((↑(ρ.re + r) + ↑(ρ.im + r * u) * Complex.I) - ρ)⁻¹)) =
        (fun u : ℝ ↦ (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) -
          Complex.I * ((u / (1 + u ^ 2) : ℝ) : ℂ)) := by
      ext u
      have hden : (1 + (u : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
      have hz : ((↑(ρ.re + r) + ↑(ρ.im + r * u) * Complex.I) - ρ) =
          (r : ℂ) * (1 + (u : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hrC, one_mul]
      have hz2 : (1 + (u : ℂ) * Complex.I) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
      push_cast
      field_simp [hz2, hden]
      ring_nf
      simp [Complex.I_sq]
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_inv_one_add_sq_complex
      (intervalIntegrable_odd_one_add_sq_complex.const_mul Complex.I),
      intervalIntegral.integral_const_mul, h_odd_C, h_even_C, mul_zero, sub_zero]
  have he4 : (∫ y : ℝ in (ρ.im - r)..(ρ.im + r),
      (((↑(ρ.re - r) + (y : ℂ) * Complex.I) - ρ)⁻¹)) =
      -((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral_change_var_symm _ ρ.im r hr, ← intervalIntegral.integral_const_mul]
    have hfun : (fun u : ℝ ↦ (r : ℂ) * (((↑(ρ.re - r) + ↑(ρ.im + r * u) * Complex.I) - ρ)⁻¹)) =
        (fun u : ℝ ↦ -(((1 + u ^ 2)⁻¹ : ℝ) : ℂ) -
          Complex.I * ((u / (1 + u ^ 2) : ℝ) : ℂ)) := by
      ext u
      have hden : (1 + (u : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
      have hz : ((↑(ρ.re - r) + ↑(ρ.im + r * u) * Complex.I) - ρ) =
          (r : ℂ) * (-1 + (u : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      rw [hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hrC, one_mul]
      have hz2 : (-1 + (u : ℂ) * Complex.I) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
      push_cast
      field_simp [hz2, hden]
      ring_nf
      simp [Complex.I_sq]
    have hneg_int : IntervalIntegrable (fun u : ℝ ↦ -(((1 + u ^ 2)⁻¹ : ℝ) : ℂ))
        MeasureTheory.volume (-1) 1 := intervalIntegrable_inv_one_add_sq_complex.neg
    rw [hfun, intervalIntegral.integral_sub hneg_int
      (intervalIntegrable_odd_one_add_sq_complex.const_mul Complex.I),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      h_odd_C, h_even_C, mul_zero, sub_zero]
  simp only [rectIntegral, he1, he2, he3, he4]
  push_cast
  ring

/-- **T44A.2**: Rectangle Cauchy Integral Formula via `dslope`: if `f` is holomorphic on the closed
rectangle `Set.uIcc a b ×ℂ Set.uIcc c d` and `a < ρ.re < b`, `c < ρ.im < d`, then the boundary
integral of `f z / (z - ρ)` equals `2 * π * I * f ρ`. -/
theorem integral_boundary_rect_div_sub_eq {a b c d : ℝ} {ρ : ℂ} {f : ℂ → ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d)
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I) / (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)) -
      (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I) / (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)) +
      Complex.I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I) / (((b : ℂ) + (y : ℂ) * Complex.I) - ρ)) -
      Complex.I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I) / (((a : ℂ) + (y : ℂ) * Complex.I) - ρ)) =
      2 * (Real.pi : ℂ) * Complex.I * f ρ := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  let R : Set ℂ := Set.uIcc a b ×ℂ Set.uIcc c d
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hρU : ρ ∈ U := ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  have hU_nhds : U ∈ nhds ρ := hU_open.mem_nhds hρU
  have hU_sub : U ⊆ R := Set.inter_subset_inter
    (Set.preimage_mono (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc))
    (Set.preimage_mono (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc))
  have hdslope_diff : DifferentiableOn ℂ (dslope f ρ) U :=
    (Complex.differentiableOn_dslope hU_nhds).mpr (hf.mono hU_sub)
  have hdslope_cont_R : ContinuousOn (dslope f ρ) R := by
    intro z hz
    by_cases hzp : z = ρ
    · subst hzp
      exact (hdslope_diff.continuousOn.continuousAt hU_nhds).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hzp).mpr (hf.continuousOn z hz)
  have hdslope_rect : rectIntegral (dslope f ρ) a b c d = 0 := by
    have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (dslope f ρ) ((a : ℂ) + (c : ℂ) * Complex.I) ((b : ℂ) + (d : ℂ) * Complex.I)
      (by simpa [R] using hdslope_cont_R)
      (by simpa [U, min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hdslope_diff)
    simpa [rectIntegral, smul_eq_mul] using hrect
  have hdecomp : ∀ {z : ℂ}, z ≠ ρ → f z / (z - ρ) = f ρ * (z - ρ)⁻¹ + dslope f ρ z := by
    intro z hz
    have hsub : (z - ρ) * dslope f ρ z = f z - f ρ := by
      simpa [smul_eq_mul] using sub_smul_dslope f ρ z
    have hsub0 : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    have hf_eq : f z = f ρ + (z - ρ) * dslope f ρ z := by linear_combination -hsub
    rw [hf_eq, add_div, mul_div_cancel_left₀ _ hsub0, div_eq_mul_inv]
  have h_inv_int_horiz : ∀ y : ℝ, y ≠ ρ.im →
      IntervalIntegrable (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹)
        MeasureTheory.volume a b := by
    intro y hy
    refine Continuous.intervalIntegrable ?_ a b
    refine Continuous.inv₀ (by fun_prop) (fun x h0 ↦ ?_)
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp at him
    exact hy him
  have h_inv_int_vert : ∀ x : ℝ, x ≠ ρ.re →
      IntervalIntegrable (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹)
        MeasureTheory.volume c d := by
    intro x hx
    refine Continuous.intervalIntegrable ?_ c d
    refine Continuous.inv₀ (by fun_prop) (fun y h0 ↦ ?_)
    have hre := congrArg Complex.re (sub_eq_zero.mp h0)
    simp at hre
    exact hx hre
  have h_ds_int_horiz : ∀ y ∈ Set.uIcc c d,
      IntervalIntegrable (fun x : ℝ ↦ dslope f ρ ((x : ℂ) + (y : ℂ) * Complex.I))
        MeasureTheory.volume a b := by
    intro y hy
    refine ContinuousOn.intervalIntegrable ?_
    refine hdslope_cont_R.comp (by fun_prop : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)).continuousOn ?_
    intro x hx
    exact ⟨by simpa using hx, by simpa using hy⟩
  have h_ds_int_vert : ∀ x ∈ Set.uIcc a b,
      IntervalIntegrable (fun y : ℝ ↦ dslope f ρ ((x : ℂ) + (y : ℂ) * Complex.I))
        MeasureTheory.volume c d := by
    intro x hx
    refine ContinuousOn.intervalIntegrable ?_
    refine hdslope_cont_R.comp (by fun_prop : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)).continuousOn ?_
    intro y hy
    exact ⟨by simpa using hx, by simpa using hy⟩
  have he_c : (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I) / (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)) =
      f ρ * (∫ x : ℝ in a..b, (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)⁻¹) +
        (∫ x : ℝ in a..b, dslope f ρ ((x : ℂ) + (c : ℂ) * Complex.I)) := by
    have hfun : (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * Complex.I) / (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)) =
        (fun x : ℝ ↦ f ρ * (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)⁻¹ +
          dslope f ρ ((x : ℂ) + (c : ℂ) * Complex.I)) := by
      ext x
      refine hdecomp ?_
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      linarith
    rw [hfun, intervalIntegral.integral_add ((h_inv_int_horiz c hc.ne).const_mul (f ρ))
      (h_ds_int_horiz c Set.left_mem_uIcc), intervalIntegral.integral_const_mul]
  have he_d : (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I) / (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)) =
      f ρ * (∫ x : ℝ in a..b, (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)⁻¹) +
        (∫ x : ℝ in a..b, dslope f ρ ((x : ℂ) + (d : ℂ) * Complex.I)) := by
    have hfun : (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * Complex.I) / (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)) =
        (fun x : ℝ ↦ f ρ * (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)⁻¹ +
          dslope f ρ ((x : ℂ) + (d : ℂ) * Complex.I)) := by
      ext x
      refine hdecomp ?_
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      linarith
    rw [hfun, intervalIntegral.integral_add ((h_inv_int_horiz d hd.ne').const_mul (f ρ))
      (h_ds_int_horiz d Set.right_mem_uIcc), intervalIntegral.integral_const_mul]
  have he_b : (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I) / (((b : ℂ) + (y : ℂ) * Complex.I) - ρ)) =
      f ρ * (∫ y : ℝ in c..d, (((b : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹) +
        (∫ y : ℝ in c..d, dslope f ρ ((b : ℂ) + (y : ℂ) * Complex.I)) := by
    have hfun : (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * Complex.I) / (((b : ℂ) + (y : ℂ) * Complex.I) - ρ)) =
        (fun y : ℝ ↦ f ρ * (((b : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹ +
          dslope f ρ ((b : ℂ) + (y : ℂ) * Complex.I)) := by
      ext y
      refine hdecomp ?_
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    rw [hfun, intervalIntegral.integral_add ((h_inv_int_vert b hb.ne').const_mul (f ρ))
      (h_ds_int_vert b Set.right_mem_uIcc), intervalIntegral.integral_const_mul]
  have he_a : (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I) / (((a : ℂ) + (y : ℂ) * Complex.I) - ρ)) =
      f ρ * (∫ y : ℝ in c..d, (((a : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹) +
        (∫ y : ℝ in c..d, dslope f ρ ((a : ℂ) + (y : ℂ) * Complex.I)) := by
    have hfun : (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * Complex.I) / (((a : ℂ) + (y : ℂ) * Complex.I) - ρ)) =
        (fun y : ℝ ↦ f ρ * (((a : ℂ) + (y : ℂ) * Complex.I) - ρ)⁻¹ +
          dslope f ρ ((a : ℂ) + (y : ℂ) * Complex.I)) := by
      ext y
      refine hdecomp ?_
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    rw [hfun, intervalIntegral.integral_add ((h_inv_int_vert a ha.ne).const_mul (f ρ))
      (h_ds_int_vert a Set.left_mem_uIcc), intervalIntegral.integral_const_mul]
  rw [he_c, he_d, he_b, he_a]
  have hsub_eq := integral_boundary_rect_sub_inv_eq ha hb hc hd
  simp only [rectIntegral] at hdslope_rect
  linear_combination (f ρ) * hsub_eq + hdslope_rect

/-- **T44A.3**: When `ρ.im < c ∨ d < ρ.im` (`a ≤ b`, `c ≤ d`), `z - ρ ≠ 0` throughout the closed
rectangle `Set.uIcc a b ×ℂ Set.uIcc c d`, so the boundary integral of `f z / (z - ρ)` vanishes. -/
theorem integral_boundary_rect_div_sub_eq_zero_of_im_outside {a b c d : ℝ} {ρ : ℂ} {f : ℂ → ℂ}
    (hab : a ≤ b) (hcd : c ≤ d) (hout : ρ.im < c ∨ d < ρ.im)
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I) / (((x : ℂ) + (c : ℂ) * Complex.I) - ρ)) -
      (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I) / (((x : ℂ) + (d : ℂ) * Complex.I) - ρ)) +
      Complex.I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I) / (((b : ℂ) + (y : ℂ) * Complex.I) - ρ)) -
      Complex.I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I) / (((a : ℂ) + (y : ℂ) * Complex.I) - ρ)) =
      0 := by
  have _ := hab
  change rectIntegral (fun z ↦ f z / (z - ρ)) a b c d = 0
  refine rectIntegral_eq_zero_of_differentiableOn ?_
  refine hf.div (differentiableOn_id.sub (differentiableOn_const ρ)) ?_
  intro z hz h0
  have hmem : z.im ∈ Set.Icc c d := by
    simpa [Set.uIcc_of_le hcd] using hz.2
  have him : z.im = ρ.im := congrArg Complex.im (sub_eq_zero.mp h0)
  rcases hout with hlt | hgt <;> linarith [hmem.1, hmem.2]

private lemma list_prod_ne_zero {L : List ℂ} (hL : ∀ x ∈ L, x ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hL a List.mem_cons_self)
      (ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)))

private lemma differentiable_list_prod (L : List ℂ) :
    Differentiable ℂ (fun w ↦ (L.map (fun ρ ↦ w - ρ)).prod) := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hfun : (fun w ↦ ((ρ :: L).map (fun r ↦ w - r)).prod) =
        (fun w ↦ w - ρ) * (fun w ↦ (L.map (fun r ↦ w - r)).prod) := by
      ext w
      simp [List.map_cons, List.prod_cons]
    rw [hfun]
    exact (differentiable_id.sub (differentiable_const ρ)).mul ih

private lemma logDeriv_list_prod (L : List ℂ) (s : ℂ) (hs : ∀ ρ ∈ L, s - ρ ≠ 0) :
    logDeriv (fun w ↦ (L.map (fun ρ ↦ w - ρ)).prod) s = (L.map (fun ρ ↦ (s - ρ)⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hρ : s - ρ ≠ 0 := hs ρ List.mem_cons_self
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

private lemma list_sum_inv_mul (L : List ℂ) (w c : ℂ) :
    (L.map (fun ρ ↦ (w - ρ)⁻¹)).sum * c = (L.map (fun ρ ↦ c / (w - ρ))).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, ih]
    congr 1
    ring

private lemma intervalIntegrable_list_sum {a b : ℝ} {L : List ℂ} {g : ℂ → ℝ → ℂ}
    (hg : ∀ ρ ∈ L, IntervalIntegrable (g ρ) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ (L.map (fun ρ ↦ g ρ t)).sum) MeasureTheory.volume a b := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg ρ List.mem_cons_self).add (ih fun r hr ↦ hg r (List.mem_cons_of_mem ρ hr))

private lemma horiz_mem_rect (a b c d y : ℝ) (hy : y ∈ Set.uIcc c d) :
    ∀ x ∈ Set.uIcc a b, (x : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d :=
  fun x hx ↦ ⟨by simpa using hx, by simpa using hy⟩

private lemma vert_mem_rect (a b c d x : ℝ) (hx : x ∈ Set.uIcc a b) :
    ∀ y ∈ Set.uIcc c d, (x : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d :=
  fun y hy ↦ ⟨by simpa using hx, by simpa using hy⟩

private lemma continuousOn_horiz (y : ℝ) (s : Set ℝ) :
    ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) s :=
  (Complex.continuous_ofReal.add continuous_const).continuousOn

private lemma continuousOn_vert (x : ℝ) (s : Set ℝ) :
    ContinuousOn (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) s :=
  (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn

private lemma intervalIntegrable_div_sub_horiz (a b c d y : ℝ) {K : ℂ → ℂ} {ρ : ℂ}
    (hy : y ∈ Set.uIcc c d) (hρim : ρ.im ≠ y)
    (hK : ContinuousOn K (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    IntervalIntegrable (fun x : ℝ ↦ K ((x : ℂ) + (y : ℂ) * Complex.I) /
      (((x : ℂ) + (y : ℂ) * Complex.I) - ρ)) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hcomp : ContinuousOn (fun x : ℝ ↦ K ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc a b) :=
    hK.comp (continuousOn_horiz y (Set.uIcc a b)) (horiz_mem_rect a b c d y hy)
  have hsub : ContinuousOn (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I) - ρ) (Set.uIcc a b) :=
    (continuousOn_horiz y (Set.uIcc a b)).sub continuousOn_const
  refine hcomp.div hsub (fun x _ h0 ↦ ?_)
  have him := congrArg Complex.im (sub_eq_zero.mp h0)
  simp at him
  exact hρim him.symm

private lemma intervalIntegrable_div_sub_vert (a b c d x : ℝ) {K : ℂ → ℂ} {ρ : ℂ}
    (hx : x ∈ Set.uIcc a b) (hρre : ρ.re ≠ x)
    (hK : ContinuousOn K (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    IntervalIntegrable (fun y : ℝ ↦ K ((x : ℂ) + (y : ℂ) * Complex.I) /
      (((x : ℂ) + (y : ℂ) * Complex.I) - ρ)) MeasureTheory.volume c d := by
  refine ContinuousOn.intervalIntegrable ?_
  have hcomp : ContinuousOn (fun y : ℝ ↦ K ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc c d) :=
    hK.comp (continuousOn_vert x (Set.uIcc c d)) (vert_mem_rect a b c d x hx)
  have hsub : ContinuousOn (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I) - ρ) (Set.uIcc c d) :=
    (continuousOn_vert x (Set.uIcc c d)).sub continuousOn_const
  refine hcomp.div hsub (fun y _ h0 ↦ ?_)
  have hre := congrArg Complex.re (sub_eq_zero.mp h0)
  simp at hre
  exact hρre hre.symm

private lemma rectIntegral_list_div_sub
    {K : ℂ → ℂ} {L : List ℂ} {T' : ℝ}
    (hT' : 0 < T')
    (hL : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T')
    (hK : DifferentiableOn ℂ K (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T')) :
    rectIntegral (fun w ↦ (L.map (fun ρ ↦ K w / (w - ρ))).sum) (1 / 4) 2 (-T') T' =
      2 * (Real.pi : ℂ) * Complex.I * ((L.filter (fun ρ ↦ |ρ.im| < T')).map K).sum := by
  have h14_2 : (1 / 4 : ℝ) ≤ 2 := by norm_num
  have hTT' : -T' ≤ T' := by linarith
  have hcont_K : ContinuousOn K (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := hK.continuousOn
  have h2C : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have h14C : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  induction L with
  | nil => simp [rectIntegral]
  | cons ρ L ih =>
    have hρ_spec := hL ρ List.mem_cons_self
    have hL_tail : ∀ r ∈ L, r.re = 1 / 2 ∧ r.im ≠ T' ∧ r.im ≠ -T' :=
      fun r hr ↦ hL r (List.mem_cons_of_mem ρ hr)
    have ih' := ih hL_tail
    have hbot_ρ : IntervalIntegrable (fun x : ℝ ↦ K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) /
        (((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) - ρ)) MeasureTheory.volume (1 / 4) 2 :=
      intervalIntegrable_div_sub_horiz (1 / 4) 2 (-T') T' (-T') Set.left_mem_uIcc hρ_spec.2.2 hcont_K
    have htop_ρ : IntervalIntegrable (fun x : ℝ ↦ K ((x : ℂ) + (T' : ℂ) * Complex.I) /
        (((x : ℂ) + (T' : ℂ) * Complex.I) - ρ)) MeasureTheory.volume (1 / 4) 2 :=
      intervalIntegrable_div_sub_horiz (1 / 4) 2 (-T') T' T' Set.right_mem_uIcc hρ_spec.2.1 hcont_K
    have hright_ρ : IntervalIntegrable (fun y : ℝ ↦ K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        ((((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - ρ)) MeasureTheory.volume (-T') T' :=
      intervalIntegrable_div_sub_vert (1 / 4) 2 (-T') T' 2 Set.right_mem_uIcc
        (by linarith [hρ_spec.1]) hcont_K
    have hleft_ρ : IntervalIntegrable (fun y : ℝ ↦ K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - ρ)) MeasureTheory.volume (-T') T' :=
      intervalIntegrable_div_sub_vert (1 / 4) 2 (-T') T' (1 / 4) Set.left_mem_uIcc
        (by linarith [hρ_spec.1]) hcont_K
    have hsum_int_bot := intervalIntegrable_list_sum (a := (1 / 4 : ℝ)) (b := 2)
      (g := fun r x ↦ K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) /
        (((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) - r))
      (fun r hr ↦ intervalIntegrable_div_sub_horiz (1 / 4) 2 (-T') T' (-T')
        Set.left_mem_uIcc (hL_tail r hr).2.2 hcont_K)
    have hsum_int_top := intervalIntegrable_list_sum (a := (1 / 4 : ℝ)) (b := 2)
      (g := fun r x ↦ K ((x : ℂ) + (T' : ℂ) * Complex.I) /
        (((x : ℂ) + (T' : ℂ) * Complex.I) - r))
      (fun r hr ↦ intervalIntegrable_div_sub_horiz (1 / 4) 2 (-T') T' T'
        Set.right_mem_uIcc (hL_tail r hr).2.1 hcont_K)
    have hsum_int_right := intervalIntegrable_list_sum (a := -T') (b := T')
      (g := fun r y ↦ K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        ((((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - r))
      (fun r hr ↦ intervalIntegrable_div_sub_vert (1 / 4) 2 (-T') T' 2
        Set.right_mem_uIcc (by linarith [(hL_tail r hr).1]) hcont_K)
    have hsum_int_left := intervalIntegrable_list_sum (a := -T') (b := T')
      (g := fun r y ↦ K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - r))
      (fun r hr ↦ intervalIntegrable_div_sub_vert (1 / 4) 2 (-T') T' (1 / 4)
        Set.left_mem_uIcc (by linarith [(hL_tail r hr).1]) hcont_K)
    have hsplit : rectIntegral (fun w ↦ ((ρ :: L).map (fun r ↦ K w / (w - r))).sum) (1 / 4) 2 (-T') T' =
        rectIntegral (fun w ↦ K w / (w - ρ)) (1 / 4) 2 (-T') T' +
          rectIntegral (fun w ↦ (L.map (fun r ↦ K w / (w - r))).sum) (1 / 4) 2 (-T') T' := by
      simp only [rectIntegral, List.map_cons, List.sum_cons]
      rw [intervalIntegral.integral_add hbot_ρ hsum_int_bot,
        intervalIntegral.integral_add htop_ρ hsum_int_top,
        intervalIntegral.integral_add hright_ρ hsum_int_right,
        intervalIntegral.integral_add hleft_ρ hsum_int_left]
      ring
    rw [hsplit, ih']
    by_cases him : |ρ.im| < T'
    · have him_lt : -T' < ρ.im ∧ ρ.im < T' := abs_lt.mp him
      have hterm := integral_boundary_rect_div_sub_eq
        (by linarith [hρ_spec.1] : (1 / 4 : ℝ) < ρ.re)
        (by linarith [hρ_spec.1] : ρ.re < 2)
        him_lt.1 him_lt.2 hK
      change rectIntegral (fun w ↦ K w / (w - ρ)) (1 / 4) 2 (-T') T' =
        2 * (Real.pi : ℂ) * Complex.I * K ρ at hterm
      rw [hterm]
      simp only [List.filter_cons, him, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      ring
    · have hnot : T' ≤ |ρ.im| := not_lt.mp him
      have hout : ρ.im < -T' ∨ T' < ρ.im := by
        rcases le_or_gt 0 ρ.im with hnn | hneg
        · right
          rw [abs_of_nonneg hnn] at hnot
          exact lt_of_le_of_ne hnot hρ_spec.2.1.symm
        · left
          rw [abs_of_neg hneg] at hnot
          exact lt_of_le_of_ne (by linarith) hρ_spec.2.2
      have hterm := integral_boundary_rect_div_sub_eq_zero_of_im_outside h14_2 hTT' hout hK
      change rectIntegral (fun w ↦ K w / (w - ρ)) (1 / 4) 2 (-T') T' = 0 at hterm
      rw [hterm, zero_add]
      simp [him]

/-- **T44A.4**: Exact rectangle residue shift from `Re s = 2` to `Re s = 1/4` for any entire
function `f` factored on `[1/4, 2] × [-T', T']` as `f w = G w * (L.map (w - ·)).prod` with `G ≠ 0`
on `[1/4, 2] × [-T', T']`, `∀ ρ ∈ L, ρ.re = 1/2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T'`, and any kernel `K`
holomorphic on `[1/4, 2] × [-T', T']`. -/
theorem rect_shift_logDeriv_quarter_of_factorization
    {f G K : ℂ → ℂ} {L : List ℂ} {T' : ℝ}
    (hT' : 0 < T')
    (hG_diff : Differentiable ℂ G)
    (hG_ne : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0)
    (hf_eq : ∀ w : ℂ, f w = G w * (L.map (fun ρ ↦ w - ρ)).prod)
    (hL : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T')
    (hK : DifferentiableOn ℂ K (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T')) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ y : ℝ in (-T')..T',
          (-logDeriv f ((2 : ℂ) + (y : ℂ) * Complex.I)) *
            K ((2 : ℂ) + (y : ℂ) * Complex.I)) =
      -((L.filter (fun ρ ↦ |ρ.im| < T')).map K).sum +
        (1 / (2 * Real.pi) : ℂ) *
          (∫ y : ℝ in (-T')..T',
            (-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
              K ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ x : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv f ((x : ℂ) + (T' : ℂ) * Complex.I)) *
              K ((x : ℂ) + (T' : ℂ) * Complex.I)) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ x : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv f ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
              K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) := by
  have h14_2 : (1 / 4 : ℝ) ≤ 2 := by norm_num
  have hTT' : -T' ≤ T' := by linarith
  have h2C : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have h14C : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  simp only [h2C, h14C]
  let R : Set ℂ := Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T'
  have hG_ne_R : ∀ w ∈ R, G w ≠ 0 := by
    intro w hw
    have hwre : w.re ∈ Set.Icc (1 / 4 : ℝ) 2 := by
      have h := hw.1
      rwa [Set.uIcc_of_le h14_2] at h
    have hwim : w.im ∈ Set.Icc (-T') T' := by
      have h := hw.2
      rwa [Set.uIcc_of_le hTT'] at h
    exact hG_ne w hwre.1 hwre.2 hwim.1 hwim.2
  have hG_logDeriv_diff : DifferentiableOn ℂ (fun w ↦ (-logDeriv G w) * K w) R := by
    have hlogG : DifferentiableOn ℂ (fun w ↦ deriv G w / G w) R :=
      (hG_diff.deriv.differentiableOn).div hG_diff.differentiableOn hG_ne_R
    have hlogG' : DifferentiableOn ℂ (fun w ↦ -(logDeriv G w)) R := by
      simpa [logDeriv_apply] using hlogG.neg
    exact hlogG'.mul hK
  have hG_rect : rectIntegral (fun w ↦ (-logDeriv G w) * K w) (1 / 4) 2 (-T') T' = 0 :=
    rectIntegral_eq_zero_of_differentiableOn hG_logDeriv_diff
  have hL_rect := rectIntegral_list_div_sub hT' hL hK
  have hf_fun : f = G * (fun w ↦ (L.map (fun ρ ↦ w - ρ)).prod) := by
    ext w
    exact hf_eq w
  have hlogDeriv_edge : ∀ w ∈ R, (∀ ρ ∈ L, w - ρ ≠ 0) →
      (-logDeriv f w) * K w =
        (-logDeriv G w) * K w - (L.map (fun ρ ↦ K w / (w - ρ))).sum := by
    intro w hw hLne
    have hprod_ne : (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
      refine list_prod_ne_zero ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      exact hLne ρ hρ
    have hld : logDeriv f w = logDeriv G w + (L.map (fun ρ ↦ (w - ρ)⁻¹)).sum := by
      rw [hf_fun, logDeriv_mul w (hG_ne_R w hw) hprod_ne
        hG_diff.differentiableAt (differentiable_list_prod L).differentiableAt,
        logDeriv_list_prod L w hLne]
    rw [hld]
    have hsum_mul := list_sum_inv_mul L w (K w)
    linear_combination -hsum_mul
  have hcont_G : ContinuousOn (fun w ↦ (-logDeriv G w) * K w) R := hG_logDeriv_diff.continuousOn
  have hcont_K : ContinuousOn K R := hK.continuousOn
  have hG_bot : IntervalIntegrable
      (fun x : ℝ ↦ (-logDeriv G ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
        K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I))
      MeasureTheory.volume (1 / 4) 2 :=
    ContinuousOn.intervalIntegrable
      (hcont_G.comp (continuousOn_horiz (-T') _) (horiz_mem_rect (1 / 4) 2 (-T') T' (-T') Set.left_mem_uIcc))
  have hG_top : IntervalIntegrable
      (fun x : ℝ ↦ (-logDeriv G ((x : ℂ) + (T' : ℂ) * Complex.I)) *
        K ((x : ℂ) + (T' : ℂ) * Complex.I))
      MeasureTheory.volume (1 / 4) 2 :=
    ContinuousOn.intervalIntegrable
      (hcont_G.comp (continuousOn_horiz T' _) (horiz_mem_rect (1 / 4) 2 (-T') T' T' Set.right_mem_uIcc))
  have hG_right : IntervalIntegrable
      (fun y : ℝ ↦ (-logDeriv G (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume (-T') T' :=
    ContinuousOn.intervalIntegrable
      (hcont_G.comp (continuousOn_vert 2 _) (vert_mem_rect (1 / 4) 2 (-T') T' 2 Set.right_mem_uIcc))
  have hG_left : IntervalIntegrable
      (fun y : ℝ ↦ (-logDeriv G (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume (-T') T' :=
    ContinuousOn.intervalIntegrable
      (hcont_G.comp (continuousOn_vert (1 / 4) _) (vert_mem_rect (1 / 4) 2 (-T') T' (1 / 4) Set.left_mem_uIcc))
  have hL_bot : IntervalIntegrable
      (fun x : ℝ ↦ (L.map (fun ρ ↦ K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) /
        (((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) - ρ))).sum)
      MeasureTheory.volume (1 / 4) 2 :=
    intervalIntegrable_list_sum (fun ρ hρ ↦
      intervalIntegrable_div_sub_horiz (1 / 4) 2 (-T') T' (-T') Set.left_mem_uIcc (hL ρ hρ).2.2 hcont_K)
  have hL_top : IntervalIntegrable
      (fun x : ℝ ↦ (L.map (fun ρ ↦ K ((x : ℂ) + (T' : ℂ) * Complex.I) /
        (((x : ℂ) + (T' : ℂ) * Complex.I) - ρ))).sum)
      MeasureTheory.volume (1 / 4) 2 :=
    intervalIntegrable_list_sum (fun ρ hρ ↦
      intervalIntegrable_div_sub_horiz (1 / 4) 2 (-T') T' T' Set.right_mem_uIcc (hL ρ hρ).2.1 hcont_K)
  have hL_right : IntervalIntegrable
      (fun y : ℝ ↦ (L.map (fun ρ ↦ K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        ((((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - ρ))).sum)
      MeasureTheory.volume (-T') T' :=
    intervalIntegrable_list_sum (fun ρ hρ ↦
      intervalIntegrable_div_sub_vert (1 / 4) 2 (-T') T' 2 Set.right_mem_uIcc (by linarith [(hL ρ hρ).1]) hcont_K)
  have hL_left : IntervalIntegrable
      (fun y : ℝ ↦ (L.map (fun ρ ↦ K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
        ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - ρ))).sum)
      MeasureTheory.volume (-T') T' :=
    intervalIntegrable_list_sum (fun ρ hρ ↦
      intervalIntegrable_div_sub_vert (1 / 4) 2 (-T') T' (1 / 4) Set.left_mem_uIcc
        (by linarith [(hL ρ hρ).1]) hcont_K)
  have h_bot : (∫ x : ℝ in (1 / 4 : ℝ)..2,
      (-logDeriv f ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
        K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) =
      (∫ x : ℝ in (1 / 4 : ℝ)..2,
        (-logDeriv G ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
          K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in (1 / 4 : ℝ)..2,
        (L.map (fun ρ ↦ K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) /
          (((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) - ρ))).sum) := by
    rw [← intervalIntegral.integral_sub hG_bot hL_bot]
    refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
    refine hlogDeriv_edge _ (horiz_mem_rect (1 / 4) 2 (-T') T' (-T') Set.left_mem_uIcc x hx) ?_
    intro ρ hρ h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp at him
    exact (hL ρ hρ).2.2 him.symm
  have h_top : (∫ x : ℝ in (1 / 4 : ℝ)..2,
      (-logDeriv f ((x : ℂ) + (T' : ℂ) * Complex.I)) *
        K ((x : ℂ) + (T' : ℂ) * Complex.I)) =
      (∫ x : ℝ in (1 / 4 : ℝ)..2,
        (-logDeriv G ((x : ℂ) + (T' : ℂ) * Complex.I)) *
          K ((x : ℂ) + (T' : ℂ) * Complex.I)) -
      (∫ x : ℝ in (1 / 4 : ℝ)..2,
        (L.map (fun ρ ↦ K ((x : ℂ) + (T' : ℂ) * Complex.I) /
          (((x : ℂ) + (T' : ℂ) * Complex.I) - ρ))).sum) := by
    rw [← intervalIntegral.integral_sub hG_top hL_top]
    refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
    refine hlogDeriv_edge _ (horiz_mem_rect (1 / 4) 2 (-T') T' T' Set.right_mem_uIcc x hx) ?_
    intro ρ hρ h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp at him
    exact (hL ρ hρ).2.1 him.symm
  have h_right : (∫ y : ℝ in (-T')..T',
      (-logDeriv f (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in (-T')..T',
        (-logDeriv G (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ in (-T')..T',
        (L.map (fun ρ ↦ K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
          ((((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - ρ))).sum) := by
    rw [← intervalIntegral.integral_sub hG_right hL_right]
    refine intervalIntegral.integral_congr (fun y hy ↦ ?_)
    refine hlogDeriv_edge _ (vert_mem_rect (1 / 4) 2 (-T') T' 2 Set.right_mem_uIcc y hy) ?_
    intro ρ hρ h0
    have hre := congrArg Complex.re (sub_eq_zero.mp h0)
    simp at hre
    linarith [(hL ρ hρ).1]
  have h_left : (∫ y : ℝ in (-T')..T',
      (-logDeriv f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in (-T')..T',
        (-logDeriv G (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y : ℝ in (-T')..T',
        (L.map (fun ρ ↦ K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
          ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - ρ))).sum) := by
    rw [← intervalIntegral.integral_sub hG_left hL_left]
    refine intervalIntegral.integral_congr (fun y hy ↦ ?_)
    refine hlogDeriv_edge _ (vert_mem_rect (1 / 4) 2 (-T') T' (1 / 4) Set.left_mem_uIcc y hy) ?_
    intro ρ hρ h0
    have hre := congrArg Complex.re (sub_eq_zero.mp h0)
    simp at hre
    linarith [(hL ρ hρ).1]
  have hrect_f :
      (∫ x : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv f ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv f ((x : ℂ) + (T' : ℂ) * Complex.I)) *
            K ((x : ℂ) + (T' : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-T')..T',
          (-logDeriv f (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            K (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T')..T',
          (-logDeriv f (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            K (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        -(2 * (Real.pi : ℂ) * Complex.I * ((L.filter (fun ρ ↦ |ρ.im| < T')).map K).sum) := by
    rw [h_bot, h_top, h_right, h_left]
    simp only [rectIntegral] at hG_rect hL_rect
    linear_combination hG_rect - hL_rect
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hdiv := congrArg (fun z : ℂ ↦ z / (2 * (Real.pi : ℂ) * Complex.I)) hrect_f
  field_simp [hpi, hI] at hdiv ⊢
  simp only [← h2C] at hdiv ⊢
  linear_combination hdiv

end Andrica
