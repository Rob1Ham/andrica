import Andrica.ResonantBandGateway

/-!
# Task `T62` — Factorization-Preserving Resonant-Band Critical-Line Zero-Sum Gateway (`Gateway 1E`)

Isolated Neon proof task (`Andrica/Tasks/T62_FactorizedResonantGateway.lean`).
Read `Andrica/ResonantBandGateway.lean` (`T57`) and `Andrica/CriticalLineZeroSum.lean`
(`CriticalLineZeroCancellation`) first!

Upgrades `ResonantBandGateway.lean` (`T57`) so the resonant-band zero list `L_res` retains its **exact
Weierstrass rectangle factorization** (`L_res = L_full.filter (...)` where `entireL 1 w = G w * ∏ (w - ρ)`
with nonvanishing holomorphic `G` on `[1/4, 2] ×ℂ [-T', T']`, hence `entireL 1 ρ = 0` with exact multiplicity
for every `ρ ∈ L_res`), eliminating the `26.2 * p` adversarial non-zero alignment diagnostic (`Pruned #10`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

section Helpers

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

private lemma real_log_le_eight_rpow_one_eighth {p : ℝ} (hp : 0 < p) :
    Real.log p ≤ 8 * p ^ (1 / 8 : ℝ) := by
  have h1 : Real.log p = 8 * Real.log (p ^ (1 / 8 : ℝ)) := by
    rw [Real.log_rpow hp]; ring
  have h2 : Real.log (p ^ (1 / 8 : ℝ)) ≤ p ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp _)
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

private lemma intervalIntegral_inv_sq_le {M T' : ℝ} (hM : 0 < M) (hMT : M ≤ T') :
    (∫ y : ℝ in M..T', (y ^ 2)⁻¹) ≤ M⁻¹ := by
  let F : ℝ → ℝ := fun y ↦ -y⁻¹
  have hderiv : ∀ y ∈ Set.uIcc M T', HasDerivAt F ((y ^ 2)⁻¹) y := by
    intro y hy
    rw [Set.uIcc_of_le hMT] at hy
    have hy_ne : y ≠ 0 := (lt_of_lt_of_le hM hy.1).ne'
    have hd : HasDerivAt (fun y : ℝ ↦ -y⁻¹) (-(-(y ^ 2)⁻¹)) y := (hasDerivAt_inv hy_ne).neg
    simpa [F, neg_neg] using hd
  have hint : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2)⁻¹) MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (continuousOn_id.pow 2) fun y hy ↦ ?_
    rw [Set.uIcc_of_le hMT] at hy
    exact pow_ne_zero 2 (lt_of_lt_of_le hM hy.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hT'_nonneg : 0 ≤ T'⁻¹ := inv_nonneg.mpr (by linarith)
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

private lemma norm_secondDiffKernel_half_le_high {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
    {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1 / 2) (him : s.im ≠ 0) :
    ‖secondDiffKernel x h s‖ ≤ 12 * x ^ (s.re + 1) / s.im ^ 2 := by
  have hmin := (norm_secondDiffKernel_le_min (x := x) (h := h) (s := s)
    (by linarith) hh hs0 (by linarith)).trans (min_le_right _ _)
  have h2_rpow : (2 : ℝ) ^ (s.re + 1) ≤ 3 := by
    have hle : (2 : ℝ) ^ (s.re + 1) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hpow : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp hpow
    linarith
  have hx2h : (x + 2 * h) ^ (s.re + 1) ≤ 3 * x ^ (s.re + 1) := by
    calc (x + 2 * h) ^ (s.re + 1)
        ≤ (2 * x) ^ (s.re + 1) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ = (2 : ℝ) ^ (s.re + 1) * x ^ (s.re + 1) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * x ^ (s.re + 1) := mul_le_mul_of_nonneg_right h2_rpow (by positivity)
  have hden : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have hs_le : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    have hy_sq : s.im ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    calc s.im ^ 2 ≤ ‖s‖ ^ 2 := hy_sq
      _ = ‖s‖ * ‖s‖ := sq ‖s‖
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs_le (norm_nonneg s)
  have hy2_pos : 0 < s.im ^ 2 := sq_pos_of_ne_zero him
  calc ‖secondDiffKernel x h s‖
      ≤ 4 * (x + 2 * h) ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := hmin
    _ ≤ 4 * (3 * x ^ (s.re + 1)) / (‖s‖ * ‖s + 1‖) := by gcongr
    _ ≤ 4 * (3 * x ^ (s.re + 1)) / s.im ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hy2_pos hden
    _ = 12 * x ^ (s.re + 1) / s.im ^ 2 := by ring

private lemma list_prod_sub_ne_zero (L : List ℂ) (w : ℂ) (hw : ∀ ρ ∈ L, w - ρ ≠ 0) :
    (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hw ρ (List.mem_cons_self ..))
        (ih fun r hr ↦ hw r (List.mem_cons_of_mem ρ hr))

private lemma list_prod_filter_partition (L : List ℂ) (P : ℂ → Bool) (φ : ℂ → ℂ) :
    (L.map φ).prod = ((L.filter P).map φ).prod * ((L.filter (fun x ↦ !P x)).map φ).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hPa : P a
    · simp [hPa, ih]
      ring
    · simp [hPa, ih]
      ring

private lemma list_filter_congr_iff {α : Type*} (L : List α) (P Q : α → Bool)
    (h : ∀ a ∈ L, P a = Q a) : L.filter P = L.filter Q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    have ih' := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons, ha, ih']

private lemma integrable_smoothedPerron_one_re2
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hC₁ : 0 < C₁) {y : ℝ} (hy : 1 ≤ y) :
    MeasureTheory.Integrable (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hy_pos : 0 < y := by linarith
  have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this
  have hs1_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this; norm_num at this
  have hlog_re2_cont :
      Continuous (fun t : ℝ ↦
        -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s; exact logDeriv_apply _ s
    have hnum : Continuous (fun t : ℝ ↦
        deriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL 1 _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
        fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL 1).continuous.comp hs_cont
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
  have hpow_cont : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    Continuous.const_cpow (hs_cont.add continuous_const)
      (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
  have hden_cont : Continuous (fun t : ℝ ↦
      ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    hs_cont.mul (hs_cont.add continuous_const)
  have hcont : Continuous (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    hlog_re2_cont.mul (hpow_cont.div₀ hden_cont fun t ↦ mul_ne_zero (hs_ne t) (hs1_ne t))
  have hint_rpow74 : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (7 / 4 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine (hint_rpow74.const_mul (16 * C₁ * y ^ 3)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp [smoothedPerronIntegrand]
  rw [norm_mul, norm_neg, norm_div]
  have hld := hVert2 t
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

private lemma pieceB_quarter_line_sharp {C₁ p T' : ℝ}
    (hC₁ : 0 < C₁) (hp : 1000000 ≤ p) (hT'_le : T' ≤ p ^ (4 : ℕ) + 1) (hT'_ge : p ^ (4 : ℕ) ≤ T')
    (hVert14 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hlog_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc (-T') T')) :
    let h := Real.sqrt p + 1 / 2
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      27 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
  intro h
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt p := by linarith
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_le_2sqrt : h ≤ 2 * Real.sqrt p := by dsimp [h]; linarith
  have hh_sq : h ^ 2 ≤ 4 * p := by
    calc h ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by gcongr
      _ = 4 * Real.sqrt p ^ 2 := by ring
      _ = 4 * p := by rw [Real.sq_sqrt hp_pos.le]
  have hh2 : h ≤ p / 4 := by
    have h2sqrt_le : 2 * Real.sqrt p ≤ p / 4 := by
      have : 8 ≤ Real.sqrt p := by linarith
      nlinarith [Real.sq_sqrt hp_pos.le]
    linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by linarith)
  let M : ℝ := Real.sqrt p
  have hM_pos : 0 < M := hsqrt_pos
  have hM_le_T' : M ≤ T' := by
    have hM_le_p : M ≤ p := by
      dsimp [M]
      nlinarith [Real.sq_sqrt hp_pos.le]
    have hp_le_p4 : p ≤ p ^ (4 : ℕ) := by
      have hp2 : p ≤ p ^ 2 := by nlinarith
      have hp3 : p ^ 2 ≤ p ^ 3 := by nlinarith
      calc p ≤ p ^ 3 := by linarith
        _ ≤ p ^ 4 := by nlinarith
    linarith
  have hlog_T' : ∀ y : ℝ, |y| ≤ T' → Real.log (5 + |y|) ≤ 5 * Real.log p := by
    intro y hy
    have hp4_ge : (6 : ℝ) ≤ p ^ (4 : ℕ) := by
      have : (2 : ℝ) ≤ p := by linarith
      have : 4 ≤ p ^ 2 := by nlinarith
      nlinarith
    have h5y : 5 + |y| ≤ 2 * p ^ (4 : ℕ) := by linarith
    calc Real.log (5 + |y|)
        ≤ Real.log (2 * p ^ (4 : ℕ)) := Real.log_le_log (by linarith [abs_nonneg y]) h5y
      _ = Real.log 2 + Real.log (p ^ (4 : ℕ)) := Real.log_mul (by norm_num) (pow_ne_zero 4 hp_pos.ne')
      _ = Real.log 2 + 4 * Real.log p := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 5 * Real.log p := by linarith
  let g : ℝ → ℂ := fun y ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
      secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hker_cont : Continuous (fun y : ℝ ↦
        secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      (differentiableOn_secondDiffKernel hp_pos hh_pos.le).continuousOn.comp_continuous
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
  have hp_14 : p * p ^ (-(3 / 4 : ℝ)) = p ^ (1 / 4 : ℝ) := by
    calc p * p ^ (-(3 / 4 : ℝ))
        = p ^ (1 : ℝ) * p ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = p ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hp_pos 1 (-(3 / 4 : ℝ))).symm
      _ = p ^ (1 / 4 : ℝ) := by norm_num
  have hp_34 : Real.sqrt p * p ^ (1 / 4 : ℝ) = p ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    norm_num
  have hp_54_sqrt : p ^ (5 / 4 : ℝ) * (Real.sqrt p)⁻¹ = p ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
    norm_num
  have hlow : ‖∫ y : ℝ in (-M)..M, g y‖ ≤ 40 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
    have hpt : ∀ y ∈ Set.uIoc (-M) M,
        ‖g y‖ ≤ 20 * C₁ * p ^ (1 / 4 : ℝ) * Real.log p := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy_abs : |y| ≤ T' := (abs_le.mpr ⟨hy.1.le, hy.2⟩).trans hM_le_T'
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          5 * C₁ * Real.log p := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ ≤ C₁ * (5 * Real.log p) := by gcongr; exact hlog_T' y hy_abs
          _ = 5 * C₁ * Real.log p := by ring
      have hker : ‖secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          4 * p ^ (1 / 4 : ℝ) := by
        have hmin := (norm_secondDiffKernel_le_min (x := p) (h := h)
          (s := (1 / 4 : ℂ) + (y : ℂ) * Complex.I)
          hp_pos hh_pos.le (by simp) (by simp; norm_num)).trans (min_le_left _ _)
        rw [show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).re - 1 = -(3 / 4 : ℝ) by simp; norm_num]
          at hmin
        calc ‖secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ h ^ 2 * p ^ (-(3 / 4 : ℝ)) := hmin
          _ ≤ (4 * p) * p ^ (-(3 / 4 : ℝ)) := by gcongr
          _ = 4 * (p * p ^ (-(3 / 4 : ℝ))) := by ring
          _ = 4 * p ^ (1 / 4 : ℝ) := by rw [hp_14]
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (5 * C₁ * Real.log p) * (4 * p ^ (1 / 4 : ℝ)) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 20 * C₁ * p ^ (1 / 4 : ℝ) * Real.log p := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |M - (-M)| = 2 * Real.sqrt p := by
      dsimp [M]; rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    calc ‖∫ y : ℝ in (-M)..M, g y‖
        ≤ (20 * C₁ * p ^ (1 / 4 : ℝ) * Real.log p) * |M - (-M)| := hle
      _ = 40 * C₁ * (Real.sqrt p * p ^ (1 / 4 : ℝ)) * Real.log p := by rw [hlen]; ring
      _ = 40 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by rw [hp_34]
  have hint_inv_sq : IntervalIntegrable (fun y : ℝ ↦ 60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹)
      MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun y hy ↦ ?_) _
    rw [Set.uIcc_of_le hM_le_T'] at hy
    exact pow_ne_zero 2 (lt_of_lt_of_le hM_pos hy.1).ne'
  have hright : ‖∫ y : ℝ in M..T', g y‖ ≤ 60 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := g) hM_le_T'
    have h2 : (∫ y : ℝ in M..T', ‖g y‖) ≤
        ∫ y : ℝ in M..T', 60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hM_le_T'
        (hg_int_sub M T' (by linarith) le_rfl hM_le_T').norm hint_inv_sq fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have hy_abs : |y| ≤ T' := by rw [abs_of_pos hy_pos]; exact hy.2
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          5 * C₁ * Real.log p := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ ≤ C₁ * (5 * Real.log p) := by gcongr; exact hlog_T' y hy_abs
          _ = 5 * C₁ * Real.log p := by ring
      have hker : ‖secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          12 * p ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹ := by
        have hk := norm_secondDiffKernel_half_le_high (by linarith) hh_pos.le hh2
          (s := (1 / 4 : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp; norm_num)
          (by simp [hy_pos.ne'])
        have hre_eq : ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).re = 1 / 4 := by simp
        have him_eq : ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [hre_eq, him_eq, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num, div_eq_mul_inv] at hk
        exact hk
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (5 * C₁ * Real.log p) * (12 * p ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by ring
    have h3 : (∫ y : ℝ in M..T', 60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹) =
        (60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_inv_sq_le hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g y‖
        ≤ ∫ y : ℝ in M..T', ‖g y‖ := h1
      _ ≤ (60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ := h2.trans_eq h3
      _ ≤ (60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p) * (Real.sqrt p)⁻¹ := by
          gcongr
      _ = 60 * C₁ * (p ^ (5 / 4 : ℝ) * (Real.sqrt p)⁻¹) * Real.log p := by ring
      _ = 60 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by rw [hp_54_sqrt]
  have hleft : ‖∫ y : ℝ in (-T')..(-M), g y‖ ≤ 60 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
    have hcomp : (∫ y : ℝ in (-T')..(-M), g y) = ∫ y : ℝ in M..T', g (-y) :=
      (intervalIntegral.integral_comp_neg (f := g) (a := M) (b := T')).symm
    rw [hcomp]
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) (f := fun y : ℝ ↦ g (-y)) hM_le_T'
    have hg_neg_int : IntervalIntegrable (fun y : ℝ ↦ ‖g (-y)‖) MeasureTheory.volume M T' := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM_le_T']
      exact (hg_cont.comp continuous_neg.continuousOn fun y hy ↦
        ⟨by linarith [hy.2], by linarith [hy.1]⟩).norm
    have h2 : (∫ y : ℝ in M..T', ‖g (-y)‖) ≤
        ∫ y : ℝ in M..T', 60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hM_le_T' hg_neg_int hint_inv_sq fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have hy_abs : |-y| ≤ T' := by rw [abs_neg, abs_of_pos hy_pos]; exact hy.2
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤ 5 * C₁ * Real.log p := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |-y|) := hVert14 (-y)
          _ ≤ C₁ * (5 * Real.log p) := by gcongr; exact hlog_T' (-y) hy_abs
          _ = 5 * C₁ * Real.log p := by ring
      have hker : ‖secondDiffKernel p h ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
          12 * p ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹ := by
        have hk := norm_secondDiffKernel_half_le_high (by linarith) hh_pos.le hh2
          (s := (1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) (by simp) (by simp; norm_num)
          (by simp [hy_pos.ne'])
        have hre_eq : ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I).re = 1 / 4 := by simp
        have him_eq : ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I).im = -y := by simp
        rw [hre_eq, him_eq, neg_sq, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num, div_eq_mul_inv] at hk
        exact hk
      dsimp [g]
      rw [Complex.ofReal_neg, norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖ *
            ‖secondDiffKernel p h ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖
          ≤ (5 * C₁ * Real.log p) * (12 * p ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹) :=
            mul_le_mul (by simpa using hld) (by simpa using hker) (norm_nonneg _) (by positivity)
        _ = 60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by ring
    have h3 : (∫ y : ℝ in M..T', 60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹) =
        (60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_inv_sq_le hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g (-y)‖
        ≤ ∫ y : ℝ in M..T', ‖g (-y)‖ := h1
      _ ≤ (60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ := h2.trans_eq h3
      _ ≤ (60 * C₁ * p ^ (5 / 4 : ℝ) * Real.log p) * (Real.sqrt p)⁻¹ := by
          gcongr
      _ = 60 * C₁ * (p ^ (5 / 4 : ℝ) * (Real.sqrt p)⁻¹) * Real.log p := by ring
      _ = 60 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by rw [hp_54_sqrt]
  have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have htot : ‖∫ y : ℝ in (-T')..T', g y‖ ≤
      160 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
    rw [hsplit1, hsplit2]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
    linarith
  rw [norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-T')..T', g y‖
      ≤ (1 / 6) * (160 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p) :=
        mul_le_mul hdiv_pi htot (norm_nonneg _) (by positivity)
    _ ≤ 27 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
        have : 0 ≤ C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by positivity
        linarith

private lemma pieceC_one_horiz_tail_bound {C₁ x h T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4) (hT' : x ^ 4 ≤ T')
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hHoriz : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ 4)) ^ 2 ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ 4)) ^ 2)
    (hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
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
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          C₁ * (Real.log (6 + x ^ 4)) ^ 2) →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    intro s_im hs_im hld
    have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int_bnd :
        ‖∫ u : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
              secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          (7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) fun u hu ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hu
        have hu1 : 1 / 4 ≤ u := hu.1.le
        have hu2 : u ≤ 2 := hu.2
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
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
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ *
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
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h_integrand_bnd : ∀ t : ℝ,
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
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
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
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
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := hT'_pos.trans ht
        simpa [abs_of_pos ht_pos] using h_integrand_bnd t
      calc ‖∫ t : ℝ in Set.Ioi T', _‖
          ≤ ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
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
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have himg_neg : Neg.neg '' Set.Ioi T' = Set.Iio (-T') := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨v, hv, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖) =
            ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                    ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (hT'_pos.trans ht)]
        simpa [ht_abs] using h_integrand_bnd (-t)
      calc ‖∫ t : ℝ in Set.Iio (-T'), _‖
          ≤ ∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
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
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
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

private lemma norm_list_map_sum_le_sum_norm {α : Type*} (L : List α) (f : α → ℂ) :
    ‖(L.map f).sum‖ ≤ (L.map (fun a ↦ ‖f a‖)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_map_sum_eq_filter_add_not {α : Type*} (L : List α) (P : α → Bool) (f : α → ℂ) :
    (L.map f).sum = ((L.filter P).map f).sum + ((L.filter (fun a ↦ !P a)).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hPa : P a
    · simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, List.sum_cons, ih]
      ring
    · simp only [List.filter_cons, hPa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, List.sum_cons, ih]
      ring

private lemma list_length_filter_le_of_imp {α : Type*} (L : List α) (P Q : α → Bool)
    (hPQ : ∀ a ∈ L, P a = true → Q a = true) :
    (L.filter P).length ≤ (L.filter Q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun x hx hPx ↦ hPQ x (List.mem_cons_of_mem a hx) hPx
    cases hPa : P a
    · simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte]
      cases hQa : Q a <;> simp <;> omega
    · have hQa : Q a = true := hPQ a (List.mem_cons_self ..) hPa
      simp only [List.filter_cons, hPa, hQa, ↓reduceIte, List.length_cons]
      omega

private lemma list_length_eq_sum_filter_int {α : Type*} [DecidableEq ℤ]
    (L : List α) (S : Finset ℤ) (key : α → ℤ) (hkey : ∀ a ∈ L, key a ∈ S) :
    L.length = ∑ k ∈ S, (L.filter (fun a ↦ decide (key a = k))).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have haS : key a ∈ S := hkey a (List.mem_cons_self ..)
    have ih' := ih fun x hx ↦ hkey x (List.mem_cons_of_mem a hx)
    have hsplit :
        ∑ k ∈ S, ((a :: L).filter (fun x ↦ decide (key x = k))).length =
          ((a :: L).filter (fun x ↦ decide (key x = key a))).length +
            ∑ k ∈ S.erase (key a), ((a :: L).filter (fun x ↦ decide (key x = k))).length := by
      rw [← Finset.add_sum_erase S _ haS]
    have hself : ((a :: L).filter (fun x ↦ decide (key x = key a))).length =
        (L.filter (fun x ↦ decide (key x = key a))).length + 1 := by
      simp
    have hrest :
        ∑ k ∈ S.erase (key a), ((a :: L).filter (fun x ↦ decide (key x = k))).length =
          ∑ k ∈ S.erase (key a), (L.filter (fun x ↦ decide (key x = k))).length := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : key a ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp [hne]
    have hsum_L :
        (L.filter (fun x ↦ decide (key x = key a))).length +
            ∑ k ∈ S.erase (key a), (L.filter (fun x ↦ decide (key x = k))).length =
          ∑ k ∈ S, (L.filter (fun x ↦ decide (key x = k))).length :=
      Finset.add_sum_erase S (fun k ↦ (L.filter (fun x ↦ decide (key x = k))).length) haS
    rw [List.length_cons, ih', hsplit, hself, hrest]
    omega

private lemma list_map_sum_eq_sum_filter_nat {α : Type*}
    (L : List α) (S : Finset ℕ) (key : α → ℕ) (hkey : ∀ a ∈ L, key a ∈ S) (g : α → ℝ) :
    (L.map g).sum = ∑ m ∈ S, ((L.filter (fun a ↦ decide (key a = m))).map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have haS : key a ∈ S := hkey a (List.mem_cons_self ..)
    have ih' := ih fun x hx ↦ hkey x (List.mem_cons_of_mem a hx)
    have hsplit :
        ∑ m ∈ S, (((a :: L).filter (fun x ↦ decide (key x = m))).map g).sum =
          (((a :: L).filter (fun x ↦ decide (key x = key a))).map g).sum +
            ∑ m ∈ S.erase (key a), (((a :: L).filter (fun x ↦ decide (key x = m))).map g).sum :=
      (Finset.add_sum_erase S _ haS).symm
    have hself : (((a :: L).filter (fun x ↦ decide (key x = key a))).map g).sum =
        g a + ((L.filter (fun x ↦ decide (key x = key a))).map g).sum := by
      simp
    have hrest :
        ∑ m ∈ S.erase (key a), (((a :: L).filter (fun x ↦ decide (key x = m))).map g).sum =
          ∑ m ∈ S.erase (key a), ((L.filter (fun x ↦ decide (key x = m))).map g).sum := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : key a ≠ m := (Finset.mem_erase.mp hm).1.symm
      simp [hne]
    have hsum_L :
        ((L.filter (fun x ↦ decide (key x = key a))).map g).sum +
            ∑ m ∈ S.erase (key a), ((L.filter (fun x ↦ decide (key x = m))).map g).sum =
          ∑ m ∈ S, ((L.filter (fun x ↦ decide (key x = m))).map g).sum :=
      Finset.add_sum_erase S (fun m ↦ ((L.filter (fun x ↦ decide (key x = m))).map g).sum) haS
    rw [List.map_cons, List.sum_cons, ih', hsplit, hself, hrest, ← hsum_L]
    ring

private lemma list_map_sum_le_length_mul {α : Type*} (L : List α) (g : α → ℝ) {B : ℝ}
    (hg : ∀ a ∈ L, g a ≤ B) :
    (L.map g).sum ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun x hx ↦ hg x (List.mem_cons_of_mem a hx)
    have ha := hg a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma sum_Ico_inv_sq_le (K₀ n : ℕ) (hK₀ : 2 ≤ K₀) :
    ∑ m ∈ Finset.Ico K₀ (K₀ + n), (1 : ℝ) / (m : ℝ) ^ 2 ≤
      1 / ((K₀ : ℝ) - 1) - 1 / ((K₀ + n : ℕ) - 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show K₀ + (n + 1) = (K₀ + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have hu_ge : (2 : ℝ) ≤ (K₀ + n : ℕ) := by exact_mod_cast (by omega : 2 ≤ K₀ + n)
    have hstep : (1 : ℝ) / ((K₀ + n : ℕ) : ℝ) ^ 2 ≤
        1 / (((K₀ + n : ℕ) : ℝ) - 1) - 1 / ((K₀ + n : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < ((K₀ + n : ℕ) : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < ((K₀ + n : ℕ) : ℝ) := by linarith
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
      nlinarith
    have hcast : ((K₀ + n + 1 : ℕ) : ℝ) - 1 = ((K₀ + n : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith

private lemma sum_Icc_inv_sq_le (K₀ M : ℕ) (hK₀ : 2 ≤ K₀) :
    ∑ m ∈ Finset.Icc K₀ M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((K₀ : ℝ) - 1) := by
  by_cases hKM : K₀ ≤ M
  · have hIcc : Finset.Icc K₀ M = Finset.Ico K₀ (K₀ + (M + 1 - K₀)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc]
    have hle := sum_Ico_inv_sq_le K₀ (M + 1 - K₀) hK₀
    have hpos : (0 : ℝ) ≤ 1 / ((K₀ + (M + 1 - K₀) : ℕ) - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (K₀ + (M + 1 - K₀) : ℕ) := by exact_mod_cast (by omega : 2 ≤ K₀ + (M + 1 - K₀))
      exact div_nonneg (by norm_num) (by linarith)
    linarith
  · have hEmp : Finset.Icc K₀ M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmp, Finset.sum_empty]
    have : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    exact div_nonneg (by norm_num) (by linarith)

private lemma high_band_sum_le
    {L L_sub : List ℂ} (hsubL : List.Sublist L_sub L)
    {C₀ p h U_high T' : ℝ} (hC₀ : 0 ≤ C₀) (hp : 1000000 ≤ p) (hh_nonneg : 0 ≤ h)
    (hh2 : h ≤ p / 4) (hU_high_ge : 4000 ≤ U_high)
    (hlog_T'_bound : ∀ k : ℤ, |(k : ℝ)| ≤ T' + 1 → Real.log (5 + |(k : ℝ)|) ≤ 5 * Real.log p)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2)
    (hL_cnt : ∀ k : ℤ, ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
      C₀ * Real.log (5 + |(k : ℝ)|))
    (key : ℂ → ℕ) (k_of : ℕ → ℤ)
    (hkey_mem : ∀ ρ ∈ L_sub, key ρ ∈ Finset.Icc ⌊U_high⌋₊ ⌊T'⌋₊)
    (hk_bucket : ∀ (m : ℕ) (ρ : ℂ), ρ ∈ L_sub → key ρ = m →
      ((k_of m : ℝ) ≤ ρ.im ∧ ρ.im < (k_of m : ℝ) + 1))
    (hk_abs : ∀ m ∈ Finset.Icc ⌊U_high⌋₊ ⌊T'⌋₊, |(k_of m : ℝ)| ≤ T' + 1)
    (hm_im : ∀ (m : ℕ) (ρ : ℂ), ρ ∈ L_sub → key ρ = m → (m : ℝ) ≤ |ρ.im|) :
    ‖(L_sub.map (secondDiffKernel p h)).sum‖ ≤
      120 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p / U_high := by
  classical
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  let K₀ : ℕ := ⌊U_high⌋₊
  let M : ℕ := ⌊T'⌋₊
  have hK₀_ge : 4000 ≤ K₀ := Nat.le_floor hU_high_ge
  have hK₀_ge2 : 2 ≤ K₀ := by omega
  have hU_lt_K₀ : U_high < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one U_high
  have hK₀_inv : 1 / ((K₀ : ℝ) - 1) ≤ 2 / U_high := by
    have h1 : U_high / 2 ≤ (K₀ : ℝ) - 1 := by linarith
    calc 1 / ((K₀ : ℝ) - 1) ≤ 1 / (U_high / 2) :=
          one_div_le_one_div_of_le (by linarith) h1
      _ = 2 / U_high := by ring
  have hsum_eq := list_map_sum_eq_sum_filter_nat L_sub (Finset.Icc K₀ M)
    key hkey_mem (fun ρ ↦ ‖secondDiffKernel p h ρ‖)
  have hterm : ∀ m ∈ Finset.Icc K₀ M,
      ((L_sub.filter (fun ρ ↦ decide (key ρ = m))).map
        (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum ≤
        (5 * C₀ * Real.log p) * (12 * p ^ (3 / 2 : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
    intro m hm
    have hm_ge : K₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    let B_m := L_sub.filter (fun ρ ↦ decide (key ρ = m))
    have hlen_m : (B_m.length : ℝ) ≤ 5 * C₀ * Real.log p := by
      have hlen_sub1 : B_m.length ≤
          (L_sub.filter (fun ρ ↦ decide ((k_of m : ℝ) ≤ ρ.im ∧ ρ.im < (k_of m : ℝ) + 1))).length :=
        list_length_filter_le_of_imp L_sub _ _ fun ρ hρ hfl ↦
          decide_eq_true (hk_bucket m ρ hρ (of_decide_eq_true hfl))
      have hlen_sub2 :
          (L_sub.filter (fun ρ ↦ decide ((k_of m : ℝ) ≤ ρ.im ∧ ρ.im < (k_of m : ℝ) + 1))).length ≤
            (L.filter (fun ρ ↦ decide ((k_of m : ℝ) ≤ ρ.im ∧ ρ.im < (k_of m : ℝ) + 1))).length :=
        (List.Sublist.filter _ hsubL).length_le
      have hreal : (B_m.length : ℝ) ≤ C₀ * Real.log (5 + |(k_of m : ℝ)|) := by
        have hnat : (B_m.length : ℝ) ≤
            ((L.filter (fun ρ ↦ decide ((k_of m : ℝ) ≤ ρ.im ∧ ρ.im < (k_of m : ℝ) + 1))).length : ℝ) := by
          exact_mod_cast (hlen_sub1.trans hlen_sub2)
        exact hnat.trans (by simpa using hL_cnt (k_of m))
      calc (B_m.length : ℝ)
          ≤ C₀ * Real.log (5 + |(k_of m : ℝ)|) := hreal
        _ ≤ C₀ * (5 * Real.log p) := by gcongr; exact hlog_T'_bound (k_of m) (hk_abs m hm)
        _ = 5 * C₀ * Real.log p := by ring
    have hker_m : ∀ ρ ∈ B_m, ‖secondDiffKernel p h ρ‖ ≤ 12 * p ^ (3 / 2 : ℝ) / (m : ℝ) ^ 2 := by
      intro ρ hρ
      have hρ1 := List.mem_filter.mp hρ
      have hρL : ρ ∈ L := hsubL.mem hρ1.1
      have hre : ρ.re = 1 / 2 := hL_mem ρ hρL
      have hm_le_abs : (m : ℝ) ≤ |ρ.im| := hm_im m ρ hρ1.1 (of_decide_eq_true hρ1.2)
      have him_ne : ρ.im ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hm_le_abs
        linarith
      have hk := norm_secondDiffKernel_half_le_high (by linarith) hh_nonneg hh2
        (s := ρ) (by linarith) (by linarith) him_ne
      rw [hre, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] at hk
      have hm_sq : (m : ℝ) ^ 2 ≤ ρ.im ^ 2 := by
        calc (m : ℝ) ^ 2 ≤ |ρ.im| ^ 2 := pow_le_pow_left₀ hm_pos.le hm_le_abs 2
          _ = ρ.im ^ 2 := sq_abs ρ.im
      exact hk.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hm_sq)
    calc (B_m.map (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum
        ≤ (B_m.length : ℝ) * (12 * p ^ (3 / 2 : ℝ) / (m : ℝ) ^ 2) :=
          list_map_sum_le_length_mul B_m _ hker_m
      _ ≤ (5 * C₀ * Real.log p) * (12 * p ^ (3 / 2 : ℝ) / (m : ℝ) ^ 2) := by gcongr
      _ = (5 * C₀ * Real.log p) * (12 * p ^ (3 / 2 : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
  have hsum_factor :
      ∑ m ∈ Finset.Icc K₀ M,
          (5 * C₀ * Real.log p) * (12 * p ^ (3 / 2 : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) =
        (60 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p) *
          ∑ m ∈ Finset.Icc K₀ M, (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  calc ‖(L_sub.map (secondDiffKernel p h)).sum‖
      ≤ (L_sub.map (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum :=
        norm_list_map_sum_le_sum_norm L_sub _
    _ = ∑ m ∈ Finset.Icc K₀ M,
          ((L_sub.filter (fun ρ ↦ decide (key ρ = m))).map
            (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum := hsum_eq
    _ ≤ ∑ m ∈ Finset.Icc K₀ M,
          (5 * C₀ * Real.log p) * (12 * p ^ (3 / 2 : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (60 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p) *
          ∑ m ∈ Finset.Icc K₀ M, (1 : ℝ) / (m : ℝ) ^ 2 := hsum_factor
    _ ≤ (60 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p) * (1 / ((K₀ : ℝ) - 1)) := by
        gcongr; exact sum_Icc_inv_sq_le K₀ M hK₀_ge2
    _ ≤ (60 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p) * (2 / U_high) := by gcongr
    _ = 120 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p / U_high := by ring

private lemma abs_sub_sub_le (r a b : ℝ) : |r - a - b| ≤ |r| + |a| + |b| := by
  have h1 : |r - a - b| ≤ |r - a| + |b| := by
    simpa [Real.norm_eq_abs] using norm_sub_le (r - a) b
  have h2 : |r - a| ≤ |r| + |a| := by
    simpa [Real.norm_eq_abs] using norm_sub_le r a
  linarith

private lemma quarterLine_sharp_zeroSum_rem
    {C₁ p T' : ℝ} {L : List ℂ} {G : ℂ → ℂ}
    (hC₁ : 0 < C₁) (hp : 1000000 ≤ p)
    (hT_le : p ^ (4 : ℕ) ≤ T') (hT'_le : T' ≤ p ^ (4 : ℕ) + 1)
    (hVert : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|) ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hG_diff : Differentiable ℂ G)
    (hG_nz : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -(p ^ (4 : ℕ) + 1) ≤ w.im → w.im ≤ p ^ (4 : ℕ) + 1 → G w ≠ 0)
    (hProd : ∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w = G w * (L.map (fun ρ ↦ w - ρ)).prod)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ p ^ (4 : ℕ) + 3 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T')
    (hHoriz : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + p ^ (4 : ℕ))) ^ 2 ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + p ^ (4 : ℕ))) ^ 2) :
    let h : ℝ := Real.sqrt p + 1 / 2
    |(secondDiffPsiOne p h - h ^ 2) +
        (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel p h)).sum).re| ≤
      20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
  intro h
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh1 : 1 ≤ h := by dsimp [h]; linarith
  have hh2 : h ≤ p / 4 := by
    have : 2 * Real.sqrt p ≤ p / 4 := by
      have : 8 ≤ Real.sqrt p := by linarith
      nlinarith [Real.sq_sqrt hp_pos.le]
    dsimp [h]
    linarith
  have hlogp_ge2 : 2 < Real.log p := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ p := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log p := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hT'_pos : 0 < T' := by
    have : (0 : ℝ) < p ^ (4 : ℕ) := by positivity
    linarith
  have hG_nz' : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0 :=
    fun w hw1 hw2 hw3 hw4 ↦ hG_nz w hw1 hw2 (by linarith) (by linarith)
  have hL_mem' : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T' :=
    fun ρ hρ ↦ ⟨(hL_mem ρ hρ).1, (hL_mem ρ hρ).2.2.1, (hL_mem ρ hρ).2.2.2⟩
  have hsp_int : ∀ y : ℝ, 1 ≤ y →
      MeasureTheory.Integrable (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    fun y hy ↦ integrable_smoothedPerron_one_re2 (fun t ↦ (hVert t).2) hC₁ hy
  have hi0 := hsp_int p (by linarith)
  have hi1 := hsp_int (p + h) (by linarith)
  have hi2 := hsp_int (p + 2 * h) (by linarith)
  have hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + 2 * h)
              ((2 : ℂ) + (t : ℂ) * Complex.I) -
            2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + h)
              ((2 : ℂ) + (t : ℂ) * Complex.I)) +
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) p
              ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      ext t
      dsimp [smoothedPerronIntegrand, secondDiffKernel]
      ring
    rw [heq]
    exact (hi2.sub (hi1.const_mul 2)).add hi0
  have hcomb :
      ((secondDiffPsiOne p h - h ^ 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hp0 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ p)
    have hp1 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ p + h)
    have hp2 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ p + 2 * h)
    have h_lhs_real :
        secondDiffPsiOne p h - h ^ 2 =
          (psiOne (p + 2 * h) - (p + 2 * h) ^ 2 / 2) -
            2 * (psiOne (p + h) - (p + h) ^ 2 / 2) +
            (psiOne p - p ^ 2 / 2) +
            ((p + 2 * h) - 2 * (p + h) + p) := by
      have hmt := secondDiffPsiOne_mainTerm_eq p h
      dsimp [secondDiffPsiOne]
      linarith
    have h_lhs :
        ((secondDiffPsiOne p h - h ^ 2 : ℝ) : ℂ) =
          ((psiOne (p + 2 * h) - (p + 2 * h) ^ 2 / 2 : ℝ) : ℂ) -
            2 * ((psiOne (p + h) - (p + h) ^ 2 / 2 : ℝ) : ℂ) +
            ((psiOne p - p ^ 2 / 2 : ℝ) : ℂ) +
            (((p + 2 * h : ℝ) : ℂ) - 2 * ((p + h : ℝ) : ℂ) + (p : ℂ)) := by
      simpa using congrArg ((↑) : ℝ → ℂ) h_lhs_real
    have h_int_comb :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + 2 * h)
                ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          2 * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + h)
                ((2 : ℂ) + (t : ℂ) * Complex.I))) +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) p
                ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      have hfactor :
          (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + 2 * h)
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) -
            2 * ((1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + h)
                  ((2 : ℂ) + (t : ℂ) * Complex.I))) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) p
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) =
            (1 / (2 * Real.pi) : ℂ) *
              ((∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + 2 * h)
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) -
                2 * (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + h)
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) +
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) p
                  ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
      rw [hfactor]
      congr 1
      rw [← MeasureTheory.integral_const_mul (2 : ℂ),
        ← MeasureTheory.integral_sub hi2 (hi1.const_mul 2)]
      have hadd_eq :
          (∫ a : ℝ,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + 2 * h)
                  ((2 : ℂ) + (a : ℂ) * Complex.I) -
                2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + h)
                  ((2 : ℂ) + (a : ℂ) * Complex.I)) +
            ∫ a : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) p
                ((2 : ℂ) + (a : ℂ) * Complex.I) =
          ∫ a : ℝ,
            (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + 2 * h)
                ((2 : ℂ) + (a : ℂ) * Complex.I) -
              2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p + h)
                ((2 : ℂ) + (a : ℂ) * Complex.I)) +
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) p
                ((2 : ℂ) + (a : ℂ) * Complex.I) :=
        (MeasureTheory.integral_add (hi2.sub (hi1.const_mul 2)) hi0).symm
      rw [hadd_eq]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp [smoothedPerronIntegrand, secondDiffKernel]
      ring
    rw [h_lhs, hp2, hp1, hp0, ← h_int_comb]
    push_cast
    ring
  have hK_diff : DifferentiableOn ℂ (secondDiffKernel p h)
      (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
    refine (differentiableOn_secondDiffKernel hp_pos hh_pos.le).mono fun s hs ↦ ?_
    have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at hre
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
  have hsplit :
      (∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T')..T',
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hF₂_int]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  have hsh := rect_shift_logDeriv_quarter_of_factorization
    (f := entireL (1 : DirichletCharacter ℂ 1)) (G := G) (K := secondDiffKernel p h)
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
      (analyticOnNhd_entireL 1 _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
        fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL (1 : DirichletCharacter ℂ 1) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL 1).continuous.comp hs_cont
    refine (hnum.continuousOn.div hden.continuousOn fun t ht ↦ ?_).neg
    let w : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I
    change entireL (1 : DirichletCharacter ℂ 1) w ≠ 0
    rw [hProd w]
    refine mul_ne_zero
      (hG_nz' w (by simp [w]) (by simp [w]; norm_num) (by simp [w]; linarith [ht.1])
        (by simp [w]; linarith [ht.2]))
      (list_prod_sub_ne_zero L w fun ρ hρ h0 ↦ ?_)
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  have hB := pieceB_quarter_line_sharp hC₁ hp hT'_le hT_le
    (fun t ↦ (hVert t).1) hlog_re14_cont
  have hC := pieceC_one_horiz_tail_bound hC₁ (by linarith) hh1 hh2 hT_le
    (fun t ↦ (hVert t).2) hHoriz hF₂_int
  have h1_le_p34log : 1 ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by
    have hp34_ge1 : 1 ≤ p ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog1 : 1 ≤ Real.log p := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by gcongr
  have hC' : 20000 * C₁ ≤ 20000 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
    calc 20000 * C₁ = 20000 * C₁ * 1 := by ring
      _ ≤ 20000 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by gcongr
  have hsum_eq :
      ((secondDiffPsiOne p h - h ^ 2 : ℝ) : ℂ) +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel p h)).sum) =
        (1 / (2 * Real.pi) : ℂ) *
            (∫ y : ℝ in (-T')..T',
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                  secondDiffKernel p h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                    ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel p h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [hcomb, hsplit, mul_add, hsh]
    ring
  have hre_eq :
      (secondDiffPsiOne p h - h ^ 2) +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel p h)).sum).re =
        (((secondDiffPsiOne p h - h ^ 2 : ℝ) : ℂ) +
          ((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel p h)).sum).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
  rw [hre_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hsum_eq]
  refine (norm_add_le _ _).trans ?_
  dsimp only at hB
  linarith [hB, hC, hC']

end Helpers

open Real

/-- **T62.1 (Exact Factorization-Preserving Resonant-Band Isolation for the Andrica Fejér Tent)**:
Strengthens `exists_fejerTent_resonant_zero_sum_of_rh` (`T57.1`) by witnessing `T' ∈ [p^4, p^4 + 1]`,
`L_full : List ℂ`, and nonvanishing holomorphic `G` on `[1/4, 2] ×ℂ [-T', T']` such that
`entireL 1 w = G w * (L_full.map (w - ·)).prod` and `L_res` is the resonant-band filter of `L_full`! -/
theorem exists_fejerTent_factorized_resonant_zero_sum_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ 0 < B₀ ∧
      ∀ {A p : ℝ}, 2 ≤ A → 1000000 ≤ p →
        let h : ℝ := Real.sqrt p + 1 / 2
        ∃ (T' : ℝ) (L_full L_res : List ℂ) (G : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T' ∧ T' ≤ p ^ (4 : ℕ) + 1 ∧
          (∀ ρ ∈ L_full, ρ.re = 1 / 2 ∧ |ρ.im| < T' ∧
            entireL (1 : DirichletCharacter ℂ 1) ρ = 0) ∧
          (∀ k : ℤ,
            ((L_full.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          DifferentiableOn ℂ G (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T') ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T', G w ≠ 0) ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T',
            entireL (1 : DirichletCharacter ℂ 1) w =
              G w * (L_full.map (fun ρ ↦ w - ρ)).prod) ∧
          L_res = L_full.filter (fun ρ ↦
            Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧ |ρ.im| ≤ A * Real.sqrt p * log p) ∧
          |((∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
              ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m) - h ^ 2) +
            ((L_res.map (fun ρ ↦ fejerTentKernel p h ρ)).sum).re| ≤
            B₀ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by
  classical
  obtain ⟨C₀, C₁, hC₀, hC₁, hVert, hDecomp⟩ := exists_quarterLine_zero_factorization_of_rh hRH
  refine ⟨C₀, 256 * C₀ + 20027 * C₁, hC₀, by positivity, ?_⟩
  intro A p hA hp
  dsimp only
  set h : ℝ := Real.sqrt p + 1 / 2
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt p := by linarith
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh1 : 1 ≤ h := by dsimp [h]; linarith
  have hh_le_2sqrt : h ≤ 2 * Real.sqrt p := by dsimp [h]; linarith
  have hh_sq : h ^ 2 ≤ 4 * p := by
    calc h ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by gcongr
      _ = 4 * Real.sqrt p ^ 2 := by ring
      _ = 4 * p := by rw [Real.sq_sqrt hp_pos.le]
  have hh2 : h ≤ p / 4 := by
    have : 2 * Real.sqrt p ≤ p / 4 := by
      have : 8 ≤ Real.sqrt p := by linarith
      nlinarith [Real.sq_sqrt hp_pos.le]
    linarith
  have hlogp_ge2 : 2 < Real.log p := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ p := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log p := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogp_pos : 0 < Real.log p := by linarith
  have hT_ge2 : 2 ≤ p ^ (4 : ℕ) := by
    have h2p : 2 ≤ p := by linarith
    have h4p2 : 4 ≤ p ^ 2 := by nlinarith
    calc (2 : ℝ) ≤ 4 * 4 := by norm_num
      _ ≤ p ^ 2 * p ^ 2 := by nlinarith
      _ = p ^ (4 : ℕ) := by ring
  obtain ⟨L, T', G, hT_le, hT'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp (p ^ (4 : ℕ)) hT_ge2
  have hT'_pos : 0 < T' := by linarith
  let L_full : List ℂ := L.filter (fun ρ ↦ decide (|ρ.im| < T'))
  let L_out : List ℂ := L.filter (fun ρ ↦ !decide (|ρ.im| < T'))
  let G_full : ℂ → ℂ := fun w ↦ G w * (L_out.map (fun ρ ↦ w - ρ)).prod
  have hL'_rem :
      |(secondDiffPsiOne p h - h ^ 2) + ((L_full.map (secondDiffKernel p h)).sum).re| ≤
        20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) :=
    quarterLine_sharp_zeroSum_rem hC₁ hp hT_le hT'_le hVert hG_diff hG_nz hProd hL_mem hHoriz
  let U_low : ℝ := Real.sqrt p / (A * Real.log p)
  let U_high : ℝ := A * Real.sqrt p * Real.log p
  have hU_low_pos : 0 < U_low := by dsimp [U_low]; positivity
  have hU_high_ge : 4000 ≤ U_high := by
    dsimp [U_high]
    have : 2 * 1000 * 2 ≤ A * Real.sqrt p * Real.log p := by gcongr
    linarith
  have hU_low_lt_high : U_low < U_high := by
    dsimp [U_low, U_high]
    have hAlog : 1 < A * Real.log p := by nlinarith
    have hsq : Real.sqrt p / (A * Real.log p) < Real.sqrt p := div_lt_self hsqrt_pos hAlog
    have hmul : Real.sqrt p < A * Real.sqrt p * Real.log p := by nlinarith
    exact hsq.trans hmul
  let L_low : List ℂ := L_full.filter (fun ρ ↦ decide (|ρ.im| < U_low))
  let L_ge_low : List ℂ := L_full.filter (fun ρ ↦ !decide (|ρ.im| < U_low))
  let L_res : List ℂ := L_full.filter (fun ρ ↦
    Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧ |ρ.im| ≤ A * Real.sqrt p * Real.log p)
  let L_res' : List ℂ := L_ge_low.filter (fun ρ ↦ decide (|ρ.im| ≤ U_high))
  let L_high : List ℂ := L_ge_low.filter (fun ρ ↦ !decide (|ρ.im| ≤ U_high))
  have hL_res_eq : L_res = L_res' := by
    have h_rhs : L_res' = L_full.filter (fun ρ ↦ decide (|ρ.im| ≤ U_high) && !decide (|ρ.im| < U_low)) :=
      List.filter_filter
    rw [h_rhs]
    dsimp [L_res]
    refine list_filter_congr_iff L_full _ _ fun ρ _ ↦ ?_
    change decide (U_low ≤ |ρ.im| ∧ |ρ.im| ≤ U_high) =
      (decide (|ρ.im| ≤ U_high) && !decide (|ρ.im| < U_low))
    by_cases h1 : |ρ.im| < U_low
    · have h1' : ¬ (U_low ≤ |ρ.im|) := not_le.mpr h1
      simp [h1, h1']
    · have h1' : U_low ≤ |ρ.im| := le_of_not_gt h1
      by_cases h2 : |ρ.im| ≤ U_high <;> simp [h1, h1', h2]
  have hL'_split :
      (L_full.map (secondDiffKernel p h)).sum =
        (L_low.map (secondDiffKernel p h)).sum +
          ((L_res.map (secondDiffKernel p h)).sum + (L_high.map (secondDiffKernel p h)).sum) := by
    have h1 := list_map_sum_eq_filter_add_not L_full (fun ρ ↦ decide (|ρ.im| < U_low))
      (secondDiffKernel p h)
    have h2 := list_map_sum_eq_filter_add_not L_ge_low (fun ρ ↦ decide (|ρ.im| ≤ U_high))
      (secondDiffKernel p h)
    rw [h1, h2, hL_res_eq]
  have hL_full_sub_L : List.Sublist L_full L := List.filter_sublist
  have hL_low_bnd :
      ‖(L_low.map (secondDiffKernel p h)).sum‖ ≤
        16 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p := by
    let K_low : ℕ := ⌊U_low⌋₊
    let S_low : Finset ℤ := Finset.Icc (-(K_low : ℤ) - 1) (K_low : ℤ)
    have hkey_mem : ∀ ρ ∈ L_low, ⌊ρ.im⌋ ∈ S_low := by
      intro ρ hρ
      have hρ_lt : |ρ.im| < U_low := by
        simpa [L_low] using (List.mem_filter.mp hρ).2
      have hU_lt : U_low < (K_low : ℝ) + 1 := Nat.lt_floor_add_one U_low
      have him_lt : ρ.im < ((K_low : ℤ) + 1 : ℝ) := by
        have := (abs_lt.mp hρ_lt).2
        push_cast; linarith
      have him_gt : (-(K_low : ℤ) - 1 : ℝ) ≤ ρ.im := by
        have := (abs_lt.mp hρ_lt).1
        push_cast; linarith
      rw [Finset.mem_Icc]
      constructor
      · exact Int.le_floor.mpr (by push_cast; exact him_gt)
      · have hflt : ⌊ρ.im⌋ < (K_low : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast him_lt)
        omega
    have hlen_eq := list_length_eq_sum_filter_int L_low S_low (fun ρ ↦ ⌊ρ.im⌋) hkey_mem
    have hbucket_le : ∀ k ∈ S_low,
        ((L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) ≤ 2 * C₀ * Real.log p := by
      intro k hk
      have hk_bounds := Finset.mem_Icc.mp hk
      have hlen_sub1 : (L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length ≤
          (L_low.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length :=
        list_length_filter_le_of_imp L_low _ _ fun ρ _ hfl ↦ by
          have hfl' : ⌊ρ.im⌋ = k := of_decide_eq_true hfl
          rw [← hfl']
          exact decide_eq_true ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      have hsubL : List.Sublist L_low L :=
        (List.filter_sublist : List.Sublist L_low L_full).trans hL_full_sub_L
      have hlen_sub2 :
          (L_low.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length ≤
            (L.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length :=
        (List.Sublist.filter _ hsubL).length_le
      have hlen1 : ((L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) ≤
          C₀ * Real.log (5 + |(k : ℝ)|) := by
        have hreal : ((L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) ≤
            ((L.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length : ℝ) := by
          exact_mod_cast (hlen_sub1.trans hlen_sub2)
        exact hreal.trans (by simpa using hL_cnt k)
      have hk_abs : |(k : ℝ)| ≤ (K_low : ℝ) + 1 := by
        have hkz : |k| ≤ (K_low : ℤ) + 1 := abs_le.mpr ⟨by omega, by omega⟩
        have hkr : ((|k| : ℤ) : ℝ) ≤ ((K_low : ℤ) + 1 : ℤ) := by exact_mod_cast hkz
        simpa using hkr
      have hK_le_U : (K_low : ℝ) ≤ U_low := Nat.floor_le hU_low_pos.le
      have hU_le_sqrt : U_low ≤ Real.sqrt p := by
        dsimp [U_low]
        have hAlog1 : 1 ≤ A * Real.log p := by nlinarith
        exact div_le_self hsqrt_pos.le hAlog1
      have h5k : 5 + |(k : ℝ)| ≤ 2 * p := by
        have : Real.sqrt p ≤ p := by nlinarith [Real.sq_sqrt hp_pos.le]
        linarith
      have hlog_k : Real.log (5 + |(k : ℝ)|) ≤ 2 * Real.log p := by
        calc Real.log (5 + |(k : ℝ)|)
            ≤ Real.log (2 * p) := Real.log_le_log (by linarith [abs_nonneg (k : ℝ)]) h5k
          _ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp_pos.ne'
          _ ≤ 2 * Real.log p := by linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ p)]
      calc ((L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ)
          ≤ C₀ * Real.log (5 + |(k : ℝ)|) := hlen1
        _ ≤ C₀ * (2 * Real.log p) := by gcongr
        _ = 2 * C₀ * Real.log p := by ring
    have hS_card : (S_low.card : ℝ) = 2 * (K_low : ℝ) + 2 := by
      have hc : S_low.card = 2 * K_low + 2 := by
        dsimp [S_low]
        rw [Int.card_Icc]
        omega
      exact_mod_cast hc
    have hlen_le : (L_low.length : ℝ) ≤ 4 * C₀ * (Real.sqrt p / A) + 4 * C₀ * Real.log p := by
      have hsum_nat : (L_low.length : ℝ) =
          ∑ k ∈ S_low, ((L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) := by
        exact_mod_cast hlen_eq
      rw [hsum_nat]
      calc ∑ k ∈ S_low, ((L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ)
          ≤ ∑ _k ∈ S_low, (2 * C₀ * Real.log p) := Finset.sum_le_sum hbucket_le
        _ = (S_low.card : ℝ) * (2 * C₀ * Real.log p) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (K_low : ℝ) + 2) * (2 * C₀ * Real.log p) := by rw [hS_card]
        _ ≤ (2 * U_low + 2) * (2 * C₀ * Real.log p) := by
            gcongr
            exact Nat.floor_le hU_low_pos.le
        _ = 4 * C₀ * (U_low * Real.log p) + 4 * C₀ * Real.log p := by ring
        _ = 4 * C₀ * (Real.sqrt p / A) + 4 * C₀ * Real.log p := by
            congr 2
            dsimp [U_low]
            field_simp [hlogp_pos.ne']
    have hker_low : ∀ ρ ∈ L_low, ‖secondDiffKernel p h ρ‖ ≤ 4 * Real.sqrt p := by
      intro ρ hρ
      have hρL : ρ ∈ L := (List.mem_filter.mp (List.mem_filter.mp hρ).1).1
      have hre : ρ.re = 1 / 2 := (hL_mem ρ hρL).1
      have hmin := (norm_secondDiffKernel_le_min (x := p) (h := h) (s := ρ)
        hp_pos hh_pos.le (by linarith) (by linarith)).trans (min_le_left _ _)
      rw [hre] at hmin
      have hpow : p ^ (1 / 2 - 1 : ℝ) = (Real.sqrt p)⁻¹ := by
        rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
          ← Real.sqrt_eq_rpow]
      rw [hpow] at hmin
      calc ‖secondDiffKernel p h ρ‖
          ≤ h ^ 2 * (Real.sqrt p)⁻¹ := hmin
        _ ≤ (4 * p) * (Real.sqrt p)⁻¹ := by gcongr
        _ = 4 * (Real.sqrt p * Real.sqrt p) * (Real.sqrt p)⁻¹ := by rw [Real.mul_self_sqrt hp_pos.le]
        _ = 4 * Real.sqrt p := by field_simp [hsqrt_pos.ne']
    have hsqrt_le_p34 : Real.sqrt p ≤ p ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc ‖(L_low.map (secondDiffKernel p h)).sum‖
        ≤ (L_low.map (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum :=
          norm_list_map_sum_le_sum_norm L_low _
      _ ≤ (L_low.length : ℝ) * (4 * Real.sqrt p) :=
          list_map_sum_le_length_mul L_low _ hker_low
      _ ≤ (4 * C₀ * (Real.sqrt p / A) + 4 * C₀ * Real.log p) * (4 * Real.sqrt p) := by gcongr
      _ = 16 * C₀ * ((Real.sqrt p * Real.sqrt p) / A) + 16 * C₀ * Real.sqrt p * Real.log p := by ring
      _ = 16 * C₀ * (p / A) + 16 * C₀ * Real.sqrt p * Real.log p := by
          rw [Real.mul_self_sqrt hp_pos.le]
      _ ≤ 16 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p := by
          gcongr
  have hL_high_bnd :
      ‖(L_high.map (secondDiffKernel p h)).sum‖ ≤ 240 * C₀ * (p / A) := by
    let K₀ : ℕ := ⌊U_high⌋₊
    let M : ℕ := ⌊T'⌋₊
    have hK₀_ge : 4000 ≤ K₀ := Nat.le_floor hU_high_ge
    have hK₀_le_U : (K₀ : ℝ) ≤ U_high := Nat.floor_le (by linarith)
    have hp_54_div : p ^ (3 / 2 : ℝ) * (Real.sqrt p)⁻¹ = p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
      norm_num
    have hlog_T'_bound : ∀ k : ℤ, |(k : ℝ)| ≤ T' + 1 →
        Real.log (5 + |(k : ℝ)|) ≤ 5 * Real.log p := by
      intro k hk
      have hp4_ge : (7 : ℝ) ≤ p ^ (4 : ℕ) := by
        have : (2 : ℝ) ≤ p := by linarith
        have : 4 ≤ p ^ 2 := by nlinarith
        nlinarith
      have h5k : 5 + |(k : ℝ)| ≤ 2 * p ^ (4 : ℕ) := by linarith
      calc Real.log (5 + |(k : ℝ)|)
          ≤ Real.log (2 * p ^ (4 : ℕ)) := Real.log_le_log (by linarith [abs_nonneg (k : ℝ)]) h5k
        _ = Real.log 2 + Real.log (p ^ (4 : ℕ)) := Real.log_mul (by norm_num) (pow_ne_zero 4 hp_pos.ne')
        _ = Real.log 2 + 4 * Real.log p := by rw [Real.log_pow, Nat.cast_ofNat]
        _ ≤ 5 * Real.log p := by linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ p)]
    let L_high_pos : List ℂ := L_high.filter (fun ρ ↦ decide (0 ≤ ρ.im))
    let L_high_neg : List ℂ := L_high.filter (fun ρ ↦ !decide (0 ≤ ρ.im))
    have hhigh_split :
        (L_high.map (secondDiffKernel p h)).sum =
          (L_high_pos.map (secondDiffKernel p h)).sum +
            (L_high_neg.map (secondDiffKernel p h)).sum :=
      list_map_sum_eq_filter_add_not L_high (fun ρ ↦ decide (0 ≤ ρ.im)) (secondDiffKernel p h)
    have hL_high_mem : ∀ ρ ∈ L_high,
        ρ ∈ L ∧ |ρ.im| < T' ∧ U_high < |ρ.im| := by
      intro ρ hρ
      have h1 := List.mem_filter.mp hρ
      have h2 := List.mem_filter.mp h1.1
      have h3 := List.mem_filter.mp h2.1
      refine ⟨h3.1, of_decide_eq_true h3.2, ?_⟩
      have hnot : ¬ (|ρ.im| ≤ U_high) := by
        intro hle
        have hd : decide (|ρ.im| ≤ U_high) = true := decide_eq_true hle
        have h4 := h1.2
        simp [hd] at h4
      exact lt_of_not_ge hnot
    have hL_high_sub_L : List.Sublist L_high L :=
      (List.filter_sublist : List.Sublist L_high L_ge_low).trans
        ((List.filter_sublist : List.Sublist L_ge_low L_full).trans List.filter_sublist)
    have hratio : 120 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p / U_high = 120 * C₀ * (p / A) := by
      calc 120 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p / (A * Real.sqrt p * Real.log p)
          = 120 * C₀ * ((p ^ (3 / 2 : ℝ) * (Real.sqrt p)⁻¹) / A) := by
            field_simp [hA, hsqrt_pos.ne', hlogp_pos.ne']
        _ = 120 * C₀ * (p / A) := by rw [hp_54_div]
    have hpos_bnd :
        ‖(L_high_pos.map (secondDiffKernel p h)).sum‖ ≤ 120 * C₀ * (p / A) := by
      refine (high_band_sum_le
        (List.filter_sublist.trans hL_high_sub_L)
        hC₀.le hp hh_pos.le hh2 hU_high_ge hlog_T'_bound
        (fun ρ hρ ↦ (hL_mem ρ hρ).1) hL_cnt
        (fun ρ ↦ ⌊ρ.im⌋₊) (fun m ↦ (m : ℤ))
        ?_ ?_ ?_ ?_).trans_eq hratio
      · intro ρ hρ
        have hρ1 := List.mem_filter.mp hρ
        have ⟨_, him_lt, him_gt⟩ := hL_high_mem ρ hρ1.1
        have hnn : 0 ≤ ρ.im := of_decide_eq_true hρ1.2
        rw [abs_of_nonneg hnn] at him_lt him_gt
        exact Finset.mem_Icc.mpr ⟨Nat.le_floor (hK₀_le_U.trans him_gt.le), Nat.floor_mono him_lt.le⟩
      · intro m ρ hρ hm
        have hnn : 0 ≤ ρ.im := of_decide_eq_true (List.mem_filter.mp hρ).2
        rw [← hm]
        exact ⟨by exact_mod_cast Nat.floor_le hnn, by exact_mod_cast Nat.lt_floor_add_one ρ.im⟩
      · intro m hm
        have hmT : (m : ℝ) ≤ T' :=
          (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hT'_pos.le)
        have hmk : |((m : ℤ) : ℝ)| = (m : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
        linarith
      · intro m ρ hρ hm
        have hnn : 0 ≤ ρ.im := of_decide_eq_true (List.mem_filter.mp hρ).2
        rw [abs_of_nonneg hnn, ← hm]
        exact Nat.floor_le hnn
    have hneg_bnd :
        ‖(L_high_neg.map (secondDiffKernel p h)).sum‖ ≤ 120 * C₀ * (p / A) := by
      let key_neg : ℂ → ℕ := fun ρ ↦ (-(⌊ρ.im⌋ + 1)).toNat
      have hkey_neg : ∀ ρ ∈ L_high_neg, key_neg ρ ∈ Finset.Icc K₀ M := by
        intro ρ hρ
        have hρ1 := List.mem_filter.mp hρ
        have ⟨_, him_lt, him_gt⟩ := hL_high_mem ρ hρ1.1
        have hneg : ρ.im < 0 := by
          by_contra! hnn
          have hd : decide (0 ≤ ρ.im) = true := decide_eq_true hnn
          have h4 := hρ1.2
          simp [hd] at h4
        rw [abs_of_neg hneg] at him_lt him_gt
        have him_lt_K₀ : ρ.im < (-(K₀ : ℤ) : ℝ) := by push_cast; linarith
        have hfl_lt : ⌊ρ.im⌋ < -(K₀ : ℤ) := Int.floor_lt.mpr him_lt_K₀
        have him_gt_M : (-((M : ℤ) + 1) : ℝ) ≤ ρ.im := by
          have hT'_lt : T' < (M : ℝ) + 1 := Nat.lt_floor_add_one T'
          push_cast; linarith
        have hfl_ge : -((M : ℤ) + 1) ≤ ⌊ρ.im⌋ := Int.le_floor.mpr (by push_cast; exact him_gt_M)
        rw [Finset.mem_Icc]
        dsimp [key_neg]
        omega
      refine (high_band_sum_le
        (List.filter_sublist.trans hL_high_sub_L)
        hC₀.le hp hh_pos.le hh2 hU_high_ge hlog_T'_bound
        (fun ρ hρ ↦ (hL_mem ρ hρ).1) hL_cnt
        key_neg (fun m ↦ -(m : ℤ) - 1)
        hkey_neg ?_ ?_ ?_).trans_eq hratio
      · intro m ρ hρ hm
        have hmem := (Finset.mem_Icc.mp (hkey_neg ρ hρ)).1
        have hfl : ⌊ρ.im⌋ = -(m : ℤ) - 1 := by
          dsimp [key_neg] at hm hmem
          omega
        rw [← hfl]
        exact ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      · intro m hm
        have hmT : (m : ℝ) ≤ T' :=
          (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hT'_pos.le)
        have hmk : |((-(m : ℤ) - 1 : ℤ) : ℝ)| = (m : ℝ) + 1 := by
          push_cast
          rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])]
          ring
        linarith
      · intro m ρ hρ hm
        have hρ1 := List.mem_filter.mp hρ
        have hneg : ρ.im < 0 := by
          by_contra! hnn
          have hd : decide (0 ≤ ρ.im) = true := decide_eq_true hnn
          have h4 := hρ1.2
          simp [hd] at h4
        have hmem := (Finset.mem_Icc.mp (hkey_neg ρ hρ)).1
        have hfl : ⌊ρ.im⌋ = -(m : ℤ) - 1 := by
          dsimp [key_neg] at hm hmem
          omega
        have hlt1 := Int.lt_floor_add_one ρ.im
        rw [hfl] at hlt1
        have hlt2 : ρ.im < -(m : ℝ) := by
          have : ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = -(m : ℝ) := by push_cast; ring
          linarith
        rw [abs_of_neg hneg]
        linarith
    rw [hhigh_split]
    exact (norm_add_le _ _).trans ((add_le_add hpos_bnd hneg_bnd).trans_eq (by ring))
  have hG_full_diff : Differentiable ℂ G_full := by
    refine hG_diff.fun_mul ?_
    induction L_out with
    | nil => simp
    | cons ρ L₁ ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (differentiable_id.sub_const ρ).fun_mul ih
  refine ⟨T', L_full, L_res, G_full, hT_le, hT'_le, ?_, ?_,
    hG_full_diff.differentiableOn, ?_, ?_, rfl, ?_⟩
  · intro ρ hρ
    have hρ' := List.mem_filter.mp hρ
    have hρL : ρ ∈ L := hρ'.1
    have hre : ρ.re = 1 / 2 := (hL_mem ρ hρL).1
    have him : |ρ.im| < T' := of_decide_eq_true hρ'.2
    have hzero : entireL (1 : DirichletCharacter ℂ 1) ρ = 0 := by
      rw [hProd ρ]
      have hprod0 : (L.map (fun r ↦ ρ - r)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρL, sub_self ρ⟩)
      rw [hprod0, mul_zero]
    exact ⟨hre, him, hzero⟩
  · intro k
    have hnat : (L_full.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
        (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length :=
      (List.Sublist.filter _ hL_full_sub_L).length_le
    refine (Nat.cast_le.mpr hnat).trans ?_
    convert hL_cnt k
  · intro w hw
    have hw_re : 1 / 4 ≤ w.re ∧ w.re ≤ 2 := hw.1
    have hw_im : -T' ≤ w.im ∧ w.im ≤ T' := hw.2
    have hGw : G w ≠ 0 := hG_nz w hw_re.1 hw_re.2 (by linarith) (by linarith)
    have hOut : (L_out.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
      refine list_prod_sub_ne_zero L_out w fun ρ hρ h0 ↦ ?_
      have hρ' := List.mem_filter.mp hρ
      have hρL : ρ ∈ L := hρ'.1
      have hnot_lt : ¬ (|ρ.im| < T') := by
        intro hlt
        have hd : decide (|ρ.im| < T') = true := decide_eq_true hlt
        have h2 := hρ'.2
        simp [hd] at h2
      have hne_T' := (hL_mem ρ hρL).2.2.1
      have hne_negT' := (hL_mem ρ hρL).2.2.2
      have hgt : T' < |ρ.im| := by
        rcases lt_or_eq_of_le (le_of_not_gt hnot_lt) with hlt | heq
        · exact hlt
        · exfalso
          rcases le_total 0 ρ.im with h0im | h0im
          · exact hne_T' (by linarith [abs_of_nonneg h0im])
          · exact hne_negT' (by linarith [abs_of_nonpos h0im])
      have hw_abs : |w.im| ≤ T' := abs_le.mpr hw_im
      have him_eq : w.im = ρ.im := by
        have := congr_arg Complex.im h0
        simp only [Complex.sub_im, Complex.zero_im] at this
        linarith
      rw [him_eq] at hw_abs
      linarith
    exact mul_ne_zero hGw hOut
  · intro w _
    have hpart := list_prod_filter_partition L (fun ρ ↦ decide (|ρ.im| < T')) (fun ρ ↦ w - ρ)
    rw [hProd w, hpart]
    dsimp [G_full, L_full, L_out]
    ring
  · have hsum_psi :
        ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
            ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m =
          secondDiffPsiOne p h :=
      (psiOne_second_diff_eq_sum_fejerTent hp_pos.le hh_pos).symm
    have hker_eq : fejerTentKernel p h = secondDiffKernel p h := rfl
    rw [hsum_psi, hker_eq]
    have hsum_re :
        (secondDiffPsiOne p h - h ^ 2) + ((L_res.map (secondDiffKernel p h)).sum).re =
          ((secondDiffPsiOne p h - h ^ 2) + ((L_full.map (secondDiffKernel p h)).sum).re) -
            ((L_low.map (secondDiffKernel p h)).sum).re -
            ((L_high.map (secondDiffKernel p h)).sum).re := by
      rw [hL'_split]
      simp only [Complex.add_re]
      ring
    rw [hsum_re]
    have hlow_re := (Complex.abs_re_le_norm ((L_low.map (secondDiffKernel p h)).sum)).trans hL_low_bnd
    have hhigh_re := (Complex.abs_re_le_norm ((L_high.map (secondDiffKernel p h)).sum)).trans hL_high_bnd
    have hpA : 0 ≤ p / A := by positivity
    have hp34 : 0 ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by positivity
    have hc1 : 256 * C₀ ≤ 256 * C₀ + 20027 * C₁ := by linarith [hC₁]
    have hc2 : 16 * C₀ + 20027 * C₁ ≤ 256 * C₀ + 20027 * C₁ := by linarith [hC₀]
    calc |((secondDiffPsiOne p h - h ^ 2) + ((L_full.map (secondDiffKernel p h)).sum).re) -
            ((L_low.map (secondDiffKernel p h)).sum).re -
            ((L_high.map (secondDiffKernel p h)).sum).re|
        ≤ |(secondDiffPsiOne p h - h ^ 2) + ((L_full.map (secondDiffKernel p h)).sum).re| +
            |((L_low.map (secondDiffKernel p h)).sum).re| +
            |((L_high.map (secondDiffKernel p h)).sum).re| :=
          abs_sub_sub_le _ _ _
      _ ≤ 20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) +
            (16 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) +
            240 * C₀ * (p / A) := add_le_add (add_le_add hL'_rem hlow_re) hhigh_re
      _ = (256 * C₀) * (p / A) + (16 * C₀ + 20027 * C₁) * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
          ring
      _ ≤ (256 * C₀ + 20027 * C₁) * (p / A) +
            (256 * C₀ + 20027 * C₁) * (p ^ ((3 : ℝ) / 4) * Real.log p) :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hpA) (mul_le_mul_of_nonneg_right hc2 hp34)
      _ = (256 * C₀ + 20027 * C₁) * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by ring

/-- **T62.2 (Endgame Gateway 1E — Factorized Resonant-Band Zero Cancellation Implies `AndricaAt n`)**:
Because `L_res` is uniquely pinned up to permutation by `entireL 1 w = G w * ∏_{ρ ∈ L_full} (w - ρ)` with
nonvanishing `G`, the antecedent holds on true `ζ`-zeros (`max ≤ 0.1783 p < p / 2` for `p ≥ 10^6`)! -/
theorem exists_factorized_resonant_gateway_of_rh (hRH : RiemannHypothesis) :
    ∃ (C₀ A : ℝ) (N₀ : ℕ), 0 < C₀ ∧ 2 ≤ A ∧
      ∀ n : ℕ, N₀ ≤ n →
        let p : ℝ := (nthPrime n : ℝ)
        let h : ℝ := Real.sqrt p + 1 / 2
        (∀ (T' : ℝ) (L_full : List ℂ) (G : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T' → T' ≤ p ^ (4 : ℕ) + 1 →
          (∀ ρ ∈ L_full, ρ.re = 1 / 2 ∧ |ρ.im| < T' ∧
            entireL (1 : DirichletCharacter ℂ 1) ρ = 0) →
          (∀ k : ℤ,
            ((L_full.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) →
          DifferentiableOn ℂ G (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T') →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T', G w ≠ 0) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T',
            entireL (1 : DirichletCharacter ℂ 1) w =
              G w * (L_full.map (fun ρ ↦ w - ρ)).prod) →
          (((L_full.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ fejerTentKernel p h ρ)).sum).re ≤ p / 2) →
        AndricaAt n := by
  obtain ⟨C₀, B₀, hC₀, hB₀, hMain⟩ := exists_fejerTent_factorized_resonant_zero_sum_of_rh hRH
  let A : ℝ := 8 * B₀ + 2
  have hA2 : 2 ≤ A := by dsimp [A]; linarith
  let N₀ : ℕ := max 1000000 (max (Nat.ceil ((64 * B₀) ^ 8)) (4096 ^ 4))
  refine ⟨C₀, A, N₀, hC₀, hA2, fun n hn hBand ↦ ?_⟩
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  have hn_le_p : n ≤ nthPrime n :=
    Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)
  have hp_1M_nat : 1000000 ≤ nthPrime n :=
    (le_max_left _ _).trans (hn.trans hn_le_p)
  have hp_1M : 1000000 ≤ p := by dsimp [p]; exact_mod_cast hp_1M_nat
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  obtain ⟨T', L_full, L_res, G, hT'_lo, hT'_hi, hL_full, hL_cnt, hG_diff, hG_nz, hProd,
    hL_res_eq, hL_err⟩ := hMain hA2 hp_1M
  have hsum_le : ((L_res.map (fun ρ ↦ fejerTentKernel p h ρ)).sum).re ≤ p / 2 := by
    have hBand' := hBand T' L_full G hT'_lo hT'_hi hL_full hL_cnt hG_diff hG_nz hProd
    rwa [← hL_res_eq] at hBand'
  have hL_err' :
      |(secondDiffPsiOne p h - h ^ 2) + ((L_res.map (secondDiffKernel p h)).sum).re| ≤
        B₀ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by
    have hsum_psi :
        ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
            ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m =
          secondDiffPsiOne p h :=
      (psiOne_second_diff_eq_sum_fejerTent hp_pos.le hh_pos).symm
    have hker_eq : fejerTentKernel p h = secondDiffKernel p h := rfl
    rwa [← hsum_psi, ← hker_eq]
  have hB₀A : B₀ * (p / A) < p / 8 := by
    have hA_pos : 0 < A := by linarith
    have hlt : 8 * B₀ < A := by dsimp [A]; linarith
    rw [mul_div_assoc', div_lt_div_iff₀ hA_pos (by norm_num)]
    nlinarith
  have hB₀_p34 : B₀ * (p ^ ((3 : ℝ) / 4) * Real.log p) ≤ p / 8 := by
    have hN1 : (Nat.ceil ((64 * B₀) ^ 8) : ℝ) ≤ p := by
      dsimp [p]
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (hn.trans hn_le_p)
    have hp_thresh : (64 * B₀) ^ 8 ≤ p := (Nat.le_ceil _).trans hN1
    have hp18 : 64 * B₀ ≤ p ^ (1 / 8 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hp_thresh (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have hlog_bnd := real_log_le_eight_rpow_one_eighth hp_pos
    have hp_prod : p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ) * p ^ (1 / 8 : ℝ) = p := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      norm_num
    calc B₀ * (p ^ ((3 : ℝ) / 4) * Real.log p)
        ≤ B₀ * (p ^ ((3 : ℝ) / 4) * (8 * p ^ (1 / 8 : ℝ))) := by gcongr
      _ = (64 * B₀) * (p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ)) / 8 := by ring
      _ ≤ p ^ (1 / 8 : ℝ) * (p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ)) / 8 := by gcongr
      _ = (p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ) * p ^ (1 / 8 : ℝ)) / 8 := by ring
      _ = p / 8 := by rw [hp_prod]
  have h_prime_pow :
      2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 ≤ p / 4 := by
    have hN2 : ((4096 ^ 4 : ℕ) : ℝ) ≤ p := by
      dsimp [p]
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans (hn.trans hn_le_p)
    have hp_thresh : (4096 : ℝ) ^ 4 ≤ p := by exact_mod_cast hN2
    have hp14 : 4096 ≤ p ^ (1 / 4 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hp_thresh (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have hsq1 : Real.sqrt p + 1 ≤ 2 * Real.sqrt p := by linarith
    have hb_ge1 : 1 ≤ (Real.sqrt p + 1) ^ 2 := by nlinarith
    have hb_le_p2 : (Real.sqrt p + 1) ^ 2 ≤ p ^ 2 := by
      have : (Real.sqrt p + 1) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by gcongr
      have : (2 * Real.sqrt p) ^ 2 = 4 * p := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]; ring
      nlinarith
    have hlog_b_le : Real.log ((Real.sqrt p + 1) ^ 2) ≤ 2 * Real.log p := by
      calc Real.log ((Real.sqrt p + 1) ^ 2)
          ≤ Real.log (p ^ 2) := Real.log_le_log (by positivity) hb_le_p2
        _ = 2 * Real.log p := by rw [Real.log_pow, Nat.cast_ofNat]
    have hlog_b_nn : 0 ≤ Real.log ((Real.sqrt p + 1) ^ 2) := Real.log_nonneg hb_ge1
    have hlog_sq : (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 ≤ 256 * p ^ (1 / 4 : ℝ) := by
      have h1 := real_log_le_eight_rpow_one_eighth hp_pos
      have h2_le : 2 * Real.log p ≤ 16 * p ^ (1 / 8 : ℝ) := by linarith
      have h2 : (2 * Real.log p) ^ 2 ≤ (16 * p ^ (1 / 8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2_le 2
      have h3 : (p ^ (1 / 8 : ℝ)) ^ 2 = p ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Nat.cast_ofNat]
        congr 1; norm_num
      calc (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2
          ≤ (2 * Real.log p) ^ 2 := by gcongr
        _ ≤ (16 * p ^ (1 / 8 : ℝ)) ^ 2 := h2
        _ = 256 * p ^ (1 / 4 : ℝ) := by rw [mul_pow, h3]; norm_num
    have hh_le_2sqrt : h ≤ 2 * Real.sqrt p := by dsimp [h]; linarith
    have hp_34_14 : p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) = p := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      norm_num
    calc 2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2
        ≤ 2 * (2 * Real.sqrt p) * (256 * p ^ (1 / 4 : ℝ)) := by gcongr
      _ = 4096 * (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ)) / 4 := by
          rw [Real.sqrt_eq_rpow]; ring
      _ ≤ p ^ (1 / 4 : ℝ) * (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ)) / 4 := by gcongr
      _ = (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ)) / 4 := by ring
      _ = p / 4 := by rw [hp_34_14]
  have hh_sq_gt : p < h ^ 2 := by
    dsimp [h]
    have : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith
  set D : ℝ := h * p ^ (1 / 4 : ℝ) * Real.log p + h ^ (3 / 4 : ℝ) * Real.sqrt p
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set C_rem : ℝ := B₀ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) / D
  have hC_rem_mul : C_rem * D = B₀ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) :=
    div_mul_cancel₀ _ hD_pos.ne'
  refine andricaAt_of_criticalLine_zeroSum_lt hp_1M_nat (C_rem := C_rem) (L' := L_res) ?_ ?_
  · rw [hC_rem_mul]
    exact hL_err'
  · change ((L_res.map (secondDiffKernel p h)).sum).re <
      h ^ 2 - 2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 - C_rem * D
    rw [hC_rem_mul]
    have hker_eq : fejerTentKernel p h = secondDiffKernel p h := rfl
    have hsum_le' : ((L_res.map (secondDiffKernel p h)).sum).re ≤ p / 2 := by
      rw [← hker_eq]
      exact hsum_le
    have hrem_lt : B₀ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) < p / 4 := by
      have : B₀ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) =
          B₀ * (p / A) + B₀ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by ring
      linarith
    linarith

/-- **T62.3**: Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem exists_factorized_resonant_gateway_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ (C₀ A : ℝ) (N₀ : ℕ), 0 < C₀ ∧ 2 ≤ A ∧
      ∀ n : ℕ, N₀ ≤ n →
        let p : ℝ := (nthPrime n : ℝ)
        let h : ℝ := Real.sqrt p + 1 / 2
        (∀ (T' : ℝ) (L_full : List ℂ) (G : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T' → T' ≤ p ^ (4 : ℕ) + 1 →
          (∀ ρ ∈ L_full, ρ.re = 1 / 2 ∧ |ρ.im| < T' ∧
            entireL (1 : DirichletCharacter ℂ 1) ρ = 0) →
          (∀ k : ℤ,
            ((L_full.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) →
          DifferentiableOn ℂ G (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T') →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T', G w ≠ 0) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T') T',
            entireL (1 : DirichletCharacter ℂ 1) w =
              G w * (L_full.map (fun ρ ↦ w - ρ)).prod) →
          (((L_full.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ fejerTentKernel p h ρ)).sum).re ≤ p / 2) →
        AndricaAt n := by
  exact exists_factorized_resonant_gateway_of_rh riemannHypothesis

end Andrica
