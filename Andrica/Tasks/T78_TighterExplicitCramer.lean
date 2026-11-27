import Andrica.ExplicitCramerConstant
import Andrica.Verified10M

/-!
# Task `T78` — Sharpening All-`n` Explicit Cramér Constant by `10^7×` (`10^{12} → 10^5`)

Reuses `quarterLine_explicit_constants_of_rh` (`C₀ = 155`, `C₁ = 2,500,000`) from
`Andrica/ExplicitCramerConstant.lean` while preserving the true `h^(3/4) * √x` decay of the
`Re s = 1/4` integral (`pieceB`) and the `O(1)` bound of the horizontal/tail piece (`pieceC`),
combined with our zero-`native_decide` `10^7` Pratt ladder (`Andrica/Verified10M.lean`), to drop
our unconditional RH all-`n` explicit bound from `max 1 (10^{12} * log p_n)` down to
`max 1 (100000 * log p_n)` (a `10,000,000×` improvement, zero `native_decide`, zero extra hypotheses).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

section TightHelpers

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
        have hK₂r : (16 : ℝ) ≤ (K₂ : ℝ) := by linarith
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (K₂ : ℝ))
      have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
        have : 5 ≤ n := le_trans hK₀_ge5 hn_ge
        exact_mod_cast (by omega : 0 < n)
      have hpos_mem : posMap n ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ) := by
        rw [Finset.mem_Icc]
        dsimp [posMap]
        omega
      have hneg_mem : negMap n ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ) := by
        rw [Finset.mem_Icc]
        dsimp [negMap]
        omega
      have hw_pos : w (posMap n) ≤ 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by
        dsimp [w]
        have hpt : ∀ ρ ∈ L'.filter (fun ρ ↦ ((posMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((posMap n : ℤ) : ℝ) + 1),
            ‖secondDiffKernel x h ρ‖ ≤ 12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2 := by
          intro ρ hρ
          have hmem := List.mem_filter.mp hρ
          have hρL : ρ ∈ L := (List.mem_filter.mp hmem.1).1
          have hband := of_decide_eq_true hmem.2
          have him_ge : (n : ℝ) ≤ ρ.im := by
            have : (n : ℝ) + 1 ≤ ((posMap n : ℤ) : ℝ) := by dsimp [posMap]; push_cast; linarith
            linarith [hband.1]
          have him_pos : 0 < ρ.im := lt_of_lt_of_le hn_pos_real him_ge
          have hsq : (n : ℝ) ^ 2 ≤ ρ.im ^ 2 := by nlinarith
          have hker := norm_secondDiffKernel_half_high (by linarith) hh_pos.le hh2 (hL_re ρ hρL) him_pos.ne'
          exact hker.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos_real) hsq)
        have hlen := list_sum_map_le_length_mul
          (L'.filter (fun ρ ↦ ((posMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((posMap n : ℤ) : ℝ) + 1))
          (fun ρ ↦ ‖secondDiffKernel x h ρ‖) (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) hpt
        have hcnt := hcnt_k (posMap n) hpos_mem
        calc ((L'.filter (fun ρ ↦ ((posMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((posMap n : ℤ) : ℝ) + 1)).map
                (fun ρ ↦ ‖secondDiffKernel x h ρ‖)).sum
            ≤ ((L'.filter (fun ρ ↦ ((posMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((posMap n : ℤ) : ℝ) + 1)).length : ℝ) *
                (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) := hlen
          _ ≤ (5 * C₀ * Real.log x) * (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) := by gcongr
          _ = 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by ring
      have hw_neg : w (negMap n) ≤ 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by
        dsimp [w]
        have hpt : ∀ ρ ∈ L'.filter (fun ρ ↦ ((negMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((negMap n : ℤ) : ℝ) + 1),
            ‖secondDiffKernel x h ρ‖ ≤ 12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2 := by
          intro ρ hρ
          have hmem := List.mem_filter.mp hρ
          have hρL : ρ ∈ L := (List.mem_filter.mp hmem.1).1
          have hband := of_decide_eq_true hmem.2
          have him_le : ρ.im < -(n : ℝ) := by
            have hcast : ((negMap n : ℤ) : ℝ) + 1 = -(n : ℝ) := by dsimp [negMap]; push_cast; ring
            linarith [hband.2]
          have him_neg : ρ.im < 0 := lt_of_lt_of_le him_le (by linarith)
          have hsq : (n : ℝ) ^ 2 ≤ ρ.im ^ 2 := by nlinarith
          have hker := norm_secondDiffKernel_half_high (by linarith) hh_pos.le hh2 (hL_re ρ hρL) him_neg.ne
          exact hker.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos_real) hsq)
        have hlen := list_sum_map_le_length_mul
          (L'.filter (fun ρ ↦ ((negMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((negMap n : ℤ) : ℝ) + 1))
          (fun ρ ↦ ‖secondDiffKernel x h ρ‖) (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) hpt
        have hcnt := hcnt_k (negMap n) hneg_mem
        calc ((L'.filter (fun ρ ↦ ((negMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((negMap n : ℤ) : ℝ) + 1)).map
                (fun ρ ↦ ‖secondDiffKernel x h ρ‖)).sum
            ≤ ((L'.filter (fun ρ ↦ ((negMap n : ℤ) : ℝ) ≤ ρ.im ∧ ρ.im < ((negMap n : ℤ) : ℝ) + 1)).length : ℝ) *
                (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) := hlen
          _ ≤ (5 * C₀ * Real.log x) * (12 * x ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2) := by gcongr
          _ = 60 * C₀ * x ^ (3 / 2 : ℝ) * Real.log x * (1 / ((n : ℝ) ^ 2)) := by ring
      linarith
    have hK₀_inv : 1 / ((K₀ : ℝ) - 1) ≤ h / x := by
      have hceil : x / h ≤ ((K₀ : ℝ) - 1) := by
        have : ((K₀ : ℝ) - 1) = (Nat.ceil (x / h) : ℝ) := by dsimp [K₀]; push_cast; ring
        rw [this]
        exact Nat.le_ceil (x / h)
      have hxh_pos : 0 < x / h := div_pos hx_pos hh_pos
      calc 1 / ((K₀ : ℝ) - 1) ≤ 1 / (x / h) := one_div_le_one_div_of_le hxh_pos hceil
        _ = h / x := one_div_div x h
    have hx_32_div : x ^ (3 / 2 : ℝ) * (h / x) = h * Real.sqrt x := by
      have hx_32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hx_32]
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

private lemma pieceB_char_quarter_line_bound_tight {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {C₁ x h T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 8 * (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hh1 : 2 * (10 : ℝ) ^ (12 : ℕ) ≤ h) (hh2 : h ≤ x / 4)
    (hT' : x ^ 4 ≤ T')
    (hVert14 : ∀ t : ℝ,
      ‖logDeriv (entireL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * Real.log (5 + |t|))
    (hlog_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv (entireL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-T') T')) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
        (-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (11 / 2500 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hlogx_ge25 : 25 ≤ Real.log x := by
    have h2_42 : (2 : ℝ) ^ 42 ≤ x := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (42 : ℝ) * Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by positivity) h2_42
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx14_le : x ^ (1 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * Real.sqrt x := by
    have hpow : (x ^ (1 / 4 : ℝ)) ^ 4 ≤ ((1 / 1000 : ℝ) * Real.sqrt x) ^ 4 := by
      have hlhs : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      have hrhs : ((1 / 1000 : ℝ) * Real.sqrt x) ^ 4 = ((1 / 1000 : ℝ) ^ 4) * (Real.sqrt x ^ 2) ^ 2 := by
        ring
      rw [hlhs, hrhs, Real.sq_sqrt hx_pos.le]
      have h12 : (10 : ℝ) ^ (12 : ℕ) ≤ x := by linarith
      have h1000 : ((1 / 1000 : ℝ) ^ 4) = 1 / (10 : ℝ) ^ (12 : ℕ) := by norm_num
      rw [h1000, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx_pos.le _) (by positivity)
      (by norm_num : 4 ≠ 0)).mp hpow
  have hh14_ge : (1000 : ℝ) ≤ h ^ (1 / 4 : ℝ) := by
    have hpow : (1000 : ℝ) ^ 4 ≤ (h ^ (1 / 4 : ℝ)) ^ 4 := by
      have hrhs : (h ^ (1 / 4 : ℝ)) ^ 4 = h := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
        norm_num
      rw [hrhs]
      norm_num at *
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hh_pos.le _)
      (by norm_num : 4 ≠ 0)).mp hpow
  have hh34_le : h ^ (3 / 4 : ℝ) ≤ (1 / 25000 : ℝ) * h * Real.log x := by
    have hsplit_h : h ^ (3 / 4 : ℝ) * h ^ (1 / 4 : ℝ) = h := by
      rw [← Real.rpow_add hh_pos]
      norm_num
    have h25k : (25000 : ℝ) ≤ h ^ (1 / 4 : ℝ) * Real.log x := by nlinarith
    have hmul : (25000 : ℝ) * h ^ (3 / 4 : ℝ) ≤ (h ^ (1 / 4 : ℝ) * Real.log x) * h ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h25k (Real.rpow_nonneg hh_pos.le _)
    have hrhs_eq : (h ^ (1 / 4 : ℝ) * Real.log x) * h ^ (3 / 4 : ℝ) = h * Real.log x := by
      calc (h ^ (1 / 4 : ℝ) * Real.log x) * h ^ (3 / 4 : ℝ)
          = (h ^ (3 / 4 : ℝ) * h ^ (1 / 4 : ℝ)) * Real.log x := by ring
        _ = h * Real.log x := by rw [hsplit_h]
    linarith
  let M : ℝ := x / h
  have hM_ge4 : 4 ≤ M := by dsimp [M]; rw [le_div_iff₀ hh_pos]; linarith
  have hM_pos : 0 < M := by linarith
  have hM_le_T' : M ≤ T' := by
    have h1x : 1 ≤ x := by linarith
    have hh1' : 1 ≤ h := by linarith
    have hM_le_x : M ≤ x := div_le_self hx_pos.le hh1'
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
  have hlow : ‖∫ y : ℝ in (-M)..M, g y‖ ≤
      (4 / 1000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by
    have hpt : ∀ y ∈ Set.uIoc (-M) M,
        ‖g y‖ ≤ 2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy_abs : |y| ≤ M := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hh1' : 1 ≤ h := by linarith
      have hM_le_x : M ≤ x := div_le_self hx_pos.le hh1'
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
    have hx_14 : x * x ^ (-(3 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
      calc x * x ^ (-(3 / 4 : ℝ))
          = x ^ (1 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hx_pos 1 (-(3 / 4 : ℝ))).symm
        _ = x ^ (1 / 4 : ℝ) := by norm_num
    calc ‖∫ y : ℝ in (-M)..M, g y‖
        ≤ (2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x) * |M - (-M)| := hle
      _ = 4 * C₁ * h * (x * x ^ (-(3 / 4 : ℝ))) * Real.log x := by
          rw [hlen]; field_simp [hh_pos.ne']; ring
      _ = 4 * C₁ * h * x ^ (1 / 4 : ℝ) * Real.log x := by rw [hx_14]
      _ ≤ 4 * C₁ * h * ((1 / 1000 : ℝ) * Real.sqrt x) * Real.log x := by gcongr
      _ = (4 / 1000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by ring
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
  have hx_M_eval : x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ)) ≤
      (1 / 25000 : ℝ) * h * Real.sqrt x * Real.log x := by
    have hM_rpow : M ^ (-(3 / 4 : ℝ)) = h ^ (3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by
      dsimp [M]
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.mpr hh_pos.le),
        Real.inv_rpow hh_pos.le, Real.rpow_neg hh_pos.le, inv_inv]
      ring
    have hx_54 : x ^ (5 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) = Real.sqrt x := by
      rw [← Real.rpow_add hx_pos, show (5 / 4 : ℝ) + -(3 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    rw [hM_rpow]
    calc x ^ (5 / 4 : ℝ) * (h ^ (3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)))
        = h ^ (3 / 4 : ℝ) * (x ^ (5 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ))) := by ring
      _ = h ^ (3 / 4 : ℝ) * Real.sqrt x := by rw [hx_54]
      _ ≤ ((1 / 25000 : ℝ) * h * Real.log x) * Real.sqrt x := by gcongr
      _ = (1 / 25000 : ℝ) * h * Real.sqrt x * Real.log x := by ring
  have hright : ‖∫ y : ℝ in M..T', g y‖ ≤
      (256 / 25000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by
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
      _ ≤ 256 * C₁ * ((1 / 25000 : ℝ) * h * Real.sqrt x * Real.log x) := by gcongr
      _ = (256 / 25000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by ring
  have hleft : ‖∫ y : ℝ in (-T')..(-M), g y‖ ≤
      (256 / 25000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by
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
      _ ≤ 256 * C₁ * ((1 / 25000 : ℝ) * h * Real.sqrt x * Real.log x) := by gcongr
      _ = (256 / 25000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by ring
  have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have htot : ‖∫ y : ℝ in (-T')..T', g y‖ ≤
      (612 / 25000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by
    rw [hsplit1, hsplit2]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
    linarith
  rw [norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-T')..T', g y‖
      ≤ (1 / 6) * ((612 / 25000 : ℝ) * C₁ * h * Real.sqrt x * Real.log x) :=
        mul_le_mul hdiv_pi htot (norm_nonneg _) (by positivity)
    _ ≤ (11 / 2500 : ℝ) * C₁ * h * Real.sqrt x * Real.log x := by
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

end TightHelpers

/-- **T78.1 (Tight Second-Difference `psiOne` Bound on Large `x, h` Under `RiemannHypothesis`)**:
For all `x ≥ 8 * 10^12` and `2 * 10^12 ≤ h ≤ x / 4`,
`|secondDiffPsiOne x h - h ^ 2| ≤ 40000 * h * Real.sqrt x * Real.log x`. -/
theorem secondDiffPsiOne_sub_sq_le_tight_of_rh (hRH : RiemannHypothesis)
    {x h : ℝ} (hx : 8 * (10 : ℝ) ^ (12 : ℕ) ≤ x)
    (hh1 : 2 * (10 : ℝ) ^ (12 : ℕ) ≤ h) (hh2 : h ≤ x / 4) :
    |secondDiffPsiOne x h - h ^ 2| ≤
      40000 * h * Real.sqrt x * Real.log x := by
  obtain ⟨hVert, hDecomp⟩ := quarterLine_explicit_constants_of_rh hRH
  let C₀ : ℝ := 155
  let C₁ : ℝ := 2500000
  have hC₀ : 0 < C₀ := by norm_num
  have hC₁ : 0 < C₁ := by norm_num
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hx_100k : 100000 ≤ x := by linarith
  have hh_ge1 : 1 ≤ h := by linarith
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
  have hA := pieceA_char_critical_line_bound hC₀ hx_100k hh_ge1 hh2 hT'_le L
    (fun ρ hρ ↦ (hL_mem ρ hρ).1) hL_cnt
  have hB := pieceB_char_quarter_line_bound_tight (1 : DirichletCharacter ℂ 1) hC₁ hx hh1 hh2 hT_le
    (fun t ↦ (hVert t).1) hlog_re14_cont
  have hC := pieceC_char_horiz_tail_bound (1 : DirichletCharacter ℂ 1) hC₁ hx_100k hh_ge1 hh2 hT_le
    (fun t ↦ (hVert t).2) hHoriz hF₂_int
  have h1_le_sqlog : 1 ≤ Real.sqrt x * Real.log x := by
    have hsq1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog1 : 1 ≤ Real.log x := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.sqrt x * Real.log x := by gcongr
  have hC' : 20000 * C₁ ≤ 1 * h * Real.sqrt x * Real.log x := by
    have hC1_val : 20000 * C₁ ≤ h := by
      dsimp [C₁]
      norm_num at *
      linarith
    calc 20000 * C₁ ≤ h := hC1_val
      _ = h * 1 := by ring
      _ ≤ h * (Real.sqrt x * Real.log x) := by gcongr
      _ = 1 * h * Real.sqrt x * Real.log x := by ring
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
  have hB_num : 140 * C₀ + (11 / 2500 : ℝ) * C₁ + 1 ≤ 40000 := by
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
        (140 * C₀ + (11 / 2500 : ℝ) * C₁ + 1) * h * Real.sqrt x * Real.log x := by
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith [hA, hB, hC, hC']
  exact hsum_le.trans (by gcongr)

/-- **T78.2 (Tight Explicit Cramér Prime-Gap Bound Above `10^7` Under `RiemannHypothesis`)**:
For every `n : ℕ` with `10,000,000 ≤ nthPrime n`,
`(primeGap n : ℝ) ≤ 200000 * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)`. -/
theorem primeGap_le_tight_sqrt_mul_log_of_rh (hRH : RiemannHypothesis)
    {n : ℕ} (hn : 10000000 ≤ nthPrime n) :
    (primeGap n : ℝ) ≤
      200000 * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ) := by
  let p : ℝ := (nthPrime n : ℝ)
  have hp_10m : (10000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_ge16 : 16 ≤ Real.log p := by
    have hexp1 : Real.exp 1 ≤ (2.72 : ℝ) := (Real.exp_one_lt_d9.le).trans (by norm_num)
    have hpow16 : (Real.exp 1) ^ 16 ≤ (10000000 : ℝ) := by
      calc (Real.exp 1) ^ 16 ≤ (2.72 : ℝ) ^ 16 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 16
        _ ≤ (10000000 : ℝ) := by norm_num
    calc (16 : ℝ) = (16 : ℕ) * Real.log (Real.exp 1) := by rw [Real.log_exp]; norm_num
      _ = Real.log ((Real.exp 1) ^ 16) := by rw [Real.log_pow]
      _ ≤ Real.log p := Real.log_le_log (pow_pos (Real.exp_pos 1) 16) (hpow16.trans hp_10m)
  have hlog_ge1 : 1 ≤ Real.log p := by linarith
  let B : ℝ := 40000
  let K : ℝ := 45000
  let h : ℝ := K * Real.sqrt p * Real.log p
  have hh_pos : 0 < h := by
    dsimp [h, K]
    positivity
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - p := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  rcases le_or_gt h (p / 4) with hh_le | hh_gt
  · have hsqrt_ge : 2880000 ≤ Real.sqrt p := by
      have hp_ge_4h : 180000 * Real.sqrt p * Real.log p ≤ p := by
        have : 4 * h ≤ p := by linarith
        dsimp [h, K] at this
        linarith
      have hsq_p : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
      have h1 : 180000 * Real.sqrt p * 16 ≤ Real.sqrt p * Real.sqrt p := by
        have h16 : 180000 * Real.sqrt p * 16 ≤ 180000 * Real.sqrt p * Real.log p := by
          gcongr
        linarith
      nlinarith
    have hp_ge_8T : 8 * (10 : ℝ) ^ (12 : ℕ) ≤ p := by
      have hsq_p : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
      nlinarith
    have hh_ge_2T : 2 * (10 : ℝ) ^ (12 : ℕ) ≤ h := by
      dsimp [h, K]
      have h1 : 45000 * (2880000 : ℝ) * 16 ≤ 45000 * Real.sqrt p * Real.log p := by
        have h1' : (2880000 : ℝ) * 16 ≤ Real.sqrt p * Real.log p := by
          exact mul_le_mul hsqrt_ge hlog_ge16 (by norm_num) hsqrt_pos.le
        linarith
      linarith
    have h2nd := secondDiffPsiOne_sub_sq_le_tight_of_rh hRH hp_ge_8T hh_ge_2T hh_le
    have h2nd_lower : h ^ 2 - B * h * Real.sqrt p * Real.log p ≤ secondDiffPsiOne p h := by
      dsimp [B]
      linarith [(abs_le.mp h2nd).1]
    have hunsmooth := secondDiffPsiOne_le_mul_psi_sub p hh_pos
    have hid : h ^ 2 - B * h * Real.sqrt p * Real.log p =
        h * (5000 * Real.sqrt p * Real.log p) := by
      dsimp [h, K, B]
      ring
    have hmul_le : h * (5000 * Real.sqrt p * Real.log p) ≤
        h * (Chebyshev.psi (p + 2 * h) - Chebyshev.psi p) := by
      linarith
    have hpsi_diff : 5000 * Real.sqrt p * Real.log p ≤ Chebyshev.psi (p + 2 * h) - Chebyshev.psi p :=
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
        5000 * Real.sqrt p * Real.log p := by
      have h1 : 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) ≤
          18 * Real.sqrt (p + 2 * h) :=
        mul_le_mul_of_nonneg_right h3log4 (Real.sqrt_nonneg _)
      have h2 : 18 * Real.sqrt (p + 2 * h) ≤ 36 * Real.sqrt p := by linarith
      have h3 : 36 * Real.sqrt p < 5000 * Real.sqrt p * Real.log p := by nlinarith
      linarith
    have htheta : Chebyshev.theta p < Chebyshev.theta (p + 2 * h) := by linarith
    obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
    have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
    have hsucc_le : nthPrime (n + 1) ≤ q :=
      (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
    have hsucc_le_p2h : (nthPrime (n + 1) : ℝ) ≤ p + 2 * h :=
      (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
    have h2K : 2 * K ≤ 200000 := by dsimp [K]; norm_num
    calc (primeGap n : ℝ) ≤ 2 * h := by linarith
      _ = (2 * K) * Real.sqrt p * Real.log p := by dsimp [h]; ring
      _ ≤ 200000 * Real.sqrt p * Real.log p := by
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
    have h4K : 4 * K ≤ 200000 := by dsimp [K]; norm_num
    calc (primeGap n : ℝ) ≤ p := hgap_le_p
      _ ≤ 4 * h := by linarith
      _ = (4 * K) * Real.sqrt p * Real.log p := by dsimp [h]; ring
      _ ≤ 200000 * Real.sqrt p * Real.log p := by
          have hnn : 0 ≤ Real.sqrt p * Real.log p := mul_nonneg hsqrt_pos.le (by linarith)
          nlinarith

/-- **T78.3 (Tight All-`n` Explicit `O(log p_n)` Andrica Bound Under `RiemannHypothesis`)**:
For every `n : ℕ`, `andricaDiff n ≤ max 1 (100000 * Real.log (nthPrime n : ℝ))`. -/
theorem andricaDiff_le_tight_log_of_rh (hRH : RiemannHypothesis) (n : ℕ) :
    andricaDiff n ≤ max 1 (100000 * Real.log (nthPrime n : ℝ)) := by
  rcases lt_or_ge (nthPrime n) 10000000 with hp_lt | hp_ge
  · exact (andricaAt_of_nthPrime_lt_10000000 hp_lt).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    let p : ℝ := (nthPrime n : ℝ)
    have hp_pos : 0 < p := by
      have : (10000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp_ge
      linarith
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hlt := andricaDiff_lt_primeGap_div_two_sqrt n
    have hgap := primeGap_le_tight_sqrt_mul_log_of_rh hRH hp_ge
    have hdiv : (primeGap n : ℝ) / (2 * Real.sqrt p) ≤ 100000 * Real.log p := by
      have h1 : (primeGap n : ℝ) / (2 * Real.sqrt p) ≤
          (200000 * Real.sqrt p * Real.log p) / (2 * Real.sqrt p) :=
        div_le_div_of_nonneg_right hgap (by positivity)
      have h2 : (200000 * Real.sqrt p * Real.log p) / (2 * Real.sqrt p) = 100000 * Real.log p := by
        field_simp [hsqrt_pos.ne']; ring
      linarith
    exact hlt.le.trans hdiv

/-- **T78.4 (Tight All-`n` Explicit `O(log p_n)` Andrica Bound Under Solved GRH)**:
Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem andricaDiff_le_tight_log_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] (n : ℕ) :
    andricaDiff n ≤ max 1 (100000 * Real.log (nthPrime n : ℝ)) :=
  andricaDiff_le_tight_log_of_rh riemannHypothesis n

end Andrica
