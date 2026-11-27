import VonKoch.ZetaZeroDecomposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# von Koch's (1901) Prime Error Theorem Under `RiemannHypothesis`

Standalone Mathlib-only proof of Helge von Koch's classical 1901 theorem
(*Sur la distribution des nombres premiers*, Acta Math. 24, 159–182):

Under Mathlib's `RiemannHypothesis`, both Chebyshev prime-counting functions `ψ(x)` and `θ(x)`
satisfy the square-root error bound `O(√x (log x)^2)`:

* `VonKoch.exists_abs_psi_sub_self_le`:
  `∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2`
* `VonKoch.isBigO_psi_sub_id`:
  `(fun x : ℝ ↦ Chebyshev.psi x - x) =O[Filter.atTop] (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2)`
* `VonKoch.exists_abs_theta_sub_self_le`:
  `∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2`
* `VonKoch.isBigO_theta_sub_id`:
  `(fun x : ℝ ↦ Chebyshev.theta x - x) =O[Filter.atTop] (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2)`

## Proof Architecture (Residue-Free `dslope` Rectangle Method)
1. Express first differences of `ψ₁(x) - (x - 1)^2 / 2` along the optimal line
   `σ = 1 / 2 + (log x)⁻¹` via `tendsto_intervalIntegral_smoothedPerron_of_rh`.
2. Decompose `-logDeriv entireZeta` into local critical-line poles `|ρ.im - t| ≤ 9 / 8` plus an
   `O(log (5 + |t|))` holomorphic background (`exists_criticalLine_zero_decomp_of_rh`).
3. For each interior zero `ρ = 1 / 2 + i γ`, split `K_h(s) / (s - ρ) = K_h(ρ) / (s - ρ) + dslope K_h ρ s`:
   - The singular integral `∫_{γ - 9/8}^{γ + 9/8} (δ + i u)⁻¹ du` cancels its odd imaginary part
     identically and evaluates its real part to `2 arctan((9/8)/δ) ≤ π` (zero `log x` blowup!).
   - The removable quotient `dslope K_h ρ` is holomorphic on `Re s > 0`, so Cauchy–Goursat deforms
     `[γ - 9/8, γ + 9/8]` onto `[1/4, σ] ×ℂ [γ - 9/8, γ + 9/8]` at distance `≥ 1/4` from `ρ`.
4. Sum over unit vertical zero buckets (`≤ x / h` harmonic sum `O(log x)` + `> x / h` `O((h/x))` tail)
   and unsmooth via `psi_le_psiOne_forward_diff` & `psiOne_backward_diff_le_psi` at `h = √x (log x)^2`.
-/

namespace VonKoch

private lemma log_sq_lt_half_sqrt_of_ge_250k {x : ℝ} (hx : 250000 ≤ x) :
    (Real.log x) ^ 2 < Real.sqrt x / 2 ∧ 4.8 < Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
  have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
    Real.le_log_of_pow_le (by norm_num) hpow
  have hlog_gt : 4.8 < Real.log x := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  set y : ℝ := x / 250000
  have hy_ge : 1 ≤ y := by dsimp [y]; linarith
  set z : ℝ := y ^ (1 / 4 : ℝ)
  have hz_ge : 1 ≤ z := Real.one_le_rpow hy_ge (by norm_num)
  have hz_pos : 0 < z := by linarith
  have hz4 : z ^ 4 = y := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hsqrt_x : Real.sqrt x = 500 * z ^ 2 := by
    have h1 : (500 * z ^ 2) ^ 2 = x := by
      calc (500 * z ^ 2) ^ 2 = 250000 * z ^ 4 := by ring
        _ = 250000 * (x / 250000) := by rw [hz4]
        _ = x := by ring
    rw [← h1, Real.sqrt_sq (by positivity)]
  have hlog_x_eq : Real.log x = 4 * Real.log z + Real.log 250000 := by
    have hx_eq : x = z ^ 4 * 250000 := by rw [hz4]; dsimp [y]; ring
    conv_lhs => rw [hx_eq]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have hlog_z_le : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
  have hlog_250k_lt : Real.log 250000 < 12.5 := by
    have h1 : (250000 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
    have h2 : Real.log 250000 ≤ ((18 : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_le_log (by norm_num) h1
      rwa [Real.log_pow] at this
    have h3 := Real.log_two_lt_d9
    norm_num at h2
    linarith
  have hlog_x_lt : Real.log x < 12.5 * z := by
    have h1 : 4 * (z - 1) + 12.5 = 4 * z + 8.5 := by ring
    have h2 : 4 * z + 8.5 ≤ 4 * z + 8.5 * z := by linarith
    linarith
  have hsq_lt : (Real.log x) ^ 2 < Real.sqrt x / 2 := by
    calc (Real.log x) ^ 2 < (12.5 * z) ^ 2 := by nlinarith
      _ = 156.25 * z ^ 2 := by ring
      _ < 250 * z ^ 2 := by nlinarith
      _ = Real.sqrt x / 2 := by rw [hsqrt_x]; ring
  exact ⟨hsq_lt, hlog_gt⟩

private lemma one_add_abs_im_le_of_re_ge {r : ℝ} (hr : 0 < r) {s : ℂ} (hre : r ≤ s.re) :
    1 + |s.im| ≤ (r⁻¹ + 1) * ‖s‖ := by
  have hre_norm : s.re ≤ ‖s‖ := (le_abs_self s.re).trans (Complex.abs_re_le_norm s)
  have him_norm : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h1 : 1 ≤ r⁻¹ * ‖s‖ := by
    have := mul_le_mul_of_nonneg_left (hre.trans hre_norm) (inv_nonneg.mpr hr.le)
    rwa [inv_mul_cancel₀ hr.ne'] at this
  linarith

private lemma norm_le_norm_add_one_of_re_nonneg {s : ℂ} (hre : 0 ≤ s.re) :
    ‖s‖ ≤ ‖s + 1‖ := by
  refine (sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1))).mp ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  nlinarith

private noncomputable def smoothedDiffKernel (a b : ℝ) (s : ℂ) : ℂ :=
  (((b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)) / (s * (s + 1)))

private lemma differentiableOn_smoothedDiffKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (smoothedDiffKernel a b) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_re : (0 : ℝ) < s.re := hs
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hs_re; linarith
  have hs1 : s + 1 ≠ 0 := fun h0 ↦ by
    have hre : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre; linarith
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  exact ((((differentiableAt_id.add_const 1).const_cpow (Or.inl hb_ne)).sub
    ((differentiableAt_id.add_const 1).const_cpow (Or.inl ha_ne))).div
    (differentiableAt_id.mul (differentiableAt_id.add_const 1))
    (mul_ne_zero hs0 hs1)).differentiableWithinAt

private lemma continuous_smoothedDiffKernel_vertical {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
  (differentiableOn_smoothedDiffKernel ha hb).continuousOn.comp_continuous
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ ↦ by simpa using hσ

private lemma b_rpow_sigma_le {b x σ : ℝ} (_hb1 : 1 ≤ b) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹) :
    b ^ σ ≤ 6 * Real.sqrt x ∧ b ^ (σ + 1) ≤ 12 * x * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hx_gt1 : 1 < x := by linarith
  have hlog_gt := (log_sq_lt_half_sqrt_of_ge_250k hx).2
  have hσ_pos : 0 < σ := by
    rw [hσ_eq]; have : 0 < Real.log x := by linarith
    positivity
  have hσ_le_one : σ ≤ 1 := by
    rw [hσ_eq]
    have : (Real.log x)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    linarith
  have hxσ : x ^ σ = Real.exp 1 * Real.sqrt x := by rw [hσ_eq]; exact rpow_half_add_inv_log hx_gt1
  have h2σ : (2 : ℝ) ^ σ ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_le_one).trans_eq (Real.rpow_one 2)
  have hbσ : b ^ σ ≤ 6 * Real.sqrt x := by
    calc b ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow (by linarith) hbx hσ_pos.le
      _ = (2 : ℝ) ^ σ * x ^ σ := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ 2 * (Real.exp 1 * Real.sqrt x) := by rw [hxσ]; gcongr
      _ ≤ 2 * (3 * Real.sqrt x) := by
          have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          gcongr
      _ = 6 * Real.sqrt x := by ring
  have hbσ1 : b ^ (σ + 1) ≤ 12 * x * Real.sqrt x := by
    have hb_pos : 0 < b := by linarith
    calc b ^ (σ + 1) = b ^ σ * b := by rw [Real.rpow_add hb_pos, Real.rpow_one]
      _ ≤ (6 * Real.sqrt x) * (2 * x) := by gcongr
      _ = 12 * x * Real.sqrt x := by ring
  exact ⟨hbσ, hbσ1⟩

private lemma norm_smoothedDiffKernel_bound {a h b x σ : ℝ} {s : ℂ}
    (ha1 : 1 ≤ a) (hh0 : 0 ≤ h) (hb_eq : b = a + h) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ σ) :
    ‖smoothedDiffKernel a b s‖ ≤
      min (30 * h * Real.sqrt x / (1 + |s.im|)) (600 * x * Real.sqrt x / (1 + |s.im|) ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hre0 : 0 ≤ s.re := by linarith
  obtain ⟨hbσ, hbσ1⟩ := b_rpow_sigma_le hb1 hbx hx hσ_eq
  have hbs_le : b ^ s.re ≤ 6 * Real.sqrt x :=
    (Real.rpow_le_rpow_of_exponent_le hb1 hre_hi).trans hbσ
  have hbs1_le : b ^ (s.re + 1) ≤ 12 * x * Real.sqrt x :=
    (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)).trans hbσ1
  have hmin := norm_smoothedDiffKernel_le_min ha_pos hh0 (s := s) hre0
  rw [← hb_eq] at hmin
  change ‖smoothedDiffKernel a b s‖ ≤ _ at hmin
  have hs_norm_pos : 0 < ‖s‖ :=
    lt_of_lt_of_le (by rw [abs_of_nonneg hre0]; linarith) (Complex.abs_re_le_norm s)
  have him_le : 1 + |s.im| ≤ 5 * ‖s‖ := by
    have h := one_add_abs_im_le_of_re_ge (by norm_num : (0 : ℝ) < 1 / 4) hre_lo
    norm_num at h; exact h
  have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := norm_le_norm_add_one_of_re_nonneg hre0
  refine le_min ?_ ?_
  · refine (hmin.trans (min_le_left _ _)).trans ?_
    calc h * b ^ s.re / ‖s‖ ≤ h * (6 * Real.sqrt x) / ‖s‖ := by gcongr
      _ = (30 * h * Real.sqrt x) / (5 * ‖s‖) := by ring
      _ ≤ (30 * h * Real.sqrt x) / (1 + |s.im|) := by gcongr
  · refine (hmin.trans (min_le_right _ _)).trans ?_
    have hsq : (1 + |s.im|) ^ 2 ≤ 25 * (‖s‖ * ‖s + 1‖) := by
      calc (1 + |s.im|) ^ 2 ≤ (5 * ‖s‖) ^ 2 := by gcongr
        _ = 25 * (‖s‖ * ‖s‖) := by ring
        _ ≤ 25 * (‖s‖ * ‖s + 1‖) := by gcongr
    calc 2 * b ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)
        ≤ 2 * (12 * x * Real.sqrt x) / (‖s‖ * ‖s + 1‖) := by gcongr
      _ = (600 * x * Real.sqrt x) / (25 * (‖s‖ * ‖s + 1‖)) := by ring
      _ ≤ (600 * x * Real.sqrt x) / (1 + |s.im|) ^ 2 := by gcongr

private lemma norm_smoothedDiffKernel_div_im_sq {a h b x σ : ℝ} {s : ℂ}
    (ha1 : 1 ≤ a) (hh0 : 0 ≤ h) (hb_eq : b = a + h) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hre0 : 0 ≤ s.re) (hre_hi : s.re ≤ σ) (him : s.im ≠ 0) :
    ‖smoothedDiffKernel a b s‖ ≤ 24 * x * Real.sqrt x / s.im ^ 2 := by
  have ha_pos : 0 < a := by linarith
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨_, hbσ1⟩ := b_rpow_sigma_le hb1 hbx hx hσ_eq
  have hbs1_le : b ^ (s.re + 1) ≤ 12 * x * Real.sqrt x :=
    (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)).trans hbσ1
  have hmin := norm_smoothedDiffKernel_le_min ha_pos hh0 (s := s) hre0
  rw [← hb_eq] at hmin
  change ‖smoothedDiffKernel a b s‖ ≤ _ at hmin
  have h1 := hmin.trans (min_le_right _ _)
  have him_norm : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have him_pos : 0 < s.im ^ 2 := sq_pos_of_ne_zero him
  have hsq : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have hle1 : |s.im| ≤ ‖s + 1‖ := him_norm.trans (norm_le_norm_add_one_of_re_nonneg hre0)
    calc s.im ^ 2 = |s.im| * |s.im| := by rw [← sq, sq_abs]
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul him_norm hle1 (abs_nonneg _) (norm_nonneg _)
  calc ‖smoothedDiffKernel a b s‖ ≤ 2 * b ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := h1
    _ ≤ 2 * (12 * x * Real.sqrt x) / (‖s‖ * ‖s + 1‖) := by gcongr
    _ ≤ 2 * (12 * x * Real.sqrt x) / s.im ^ 2 := by gcongr
    _ = 24 * x * Real.sqrt x / s.im ^ 2 := by ring

private lemma list_filter_map_sum {α β : Type*} [AddCommMonoid β]
    (L : List α) (P : α → Prop) [DecidablePred P] (g : α → β) :
    ((L.filter P).map g).sum = (L.map (fun a ↦ if P a then g a else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : P a <;> simp [h, ih]

private lemma length_filter_eq_sum_ite {α : Type*}
    (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.filter P).length = (L.map (fun a ↦ if P a then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : P a <;> simp [h, ih, add_comm]

private lemma intervalIntegrable_list_map {α : Type*} (L : List α) (f : α → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ x ∈ L, IntervalIntegrable (f x) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ (L.map (fun x ↦ f x t)).sum) MeasureTheory.volume a b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf x (by simp)).add (ih fun z hz ↦ hf z (by simp [hz]))

private lemma intervalIntegral_list_map {α : Type*} (L : List α) (f : α → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ x ∈ L, IntervalIntegrable (f x) MeasureTheory.volume a b) :
    (∫ t : ℝ in a..b, (L.map (fun x ↦ f x t)).sum) =
      (L.map (fun x ↦ ∫ t : ℝ in a..b, f x t)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : IntervalIntegrable (f x) MeasureTheory.volume a b := hf x (by simp)
    have hL : IntervalIntegrable (fun t ↦ (L.map (fun y ↦ f y t)).sum) MeasureTheory.volume a b :=
      intervalIntegrable_list_map L f a b fun z hz ↦ hf z (by simp [hz])
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add hx hL, ih fun z hz ↦ hf z (by simp [hz])]

private lemma norm_list_map_sum_le {α : Type*} (L : List α) (g : α → ℂ) :
    ‖(L.map g).sum‖ ≤ (L.map (fun x ↦ ‖g x‖)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma sum_Ico_telescope (g : ℕ → ℝ) {K N : ℕ} (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), (g (j - 1) - g j) = g K - g N := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N _ ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]; ring

private lemma sum_inv_add_one_le (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / ((j : ℝ) + 1)) ≤ 1 + Real.log ((K : ℝ) + 1) := by
  rw [Finset.sum_range_succ' (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) K]
  simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
  rw [add_comm]
  refine add_le_add le_rfl ?_
  have hterm : ∀ j ∈ Finset.range K,
      ((1 : ℝ) / (((j : ℝ) + 1) + 1)) ≤ Real.log (((j : ℝ) + 1) + 1) - Real.log ((j : ℝ) + 1) := by
    intro j _
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj1_pos : (0 : ℝ) < ((j : ℝ) + 1) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne', inv_div] at hlog
    have hid : 1 - ((j : ℝ) + 1) / (((j : ℝ) + 1) + 1) = 1 / (((j : ℝ) + 1) + 1) := by
      field_simp [hj1_pos.ne']; ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  have htele :
      ∑ j ∈ Finset.range K, (Real.log (((j : ℝ) + 1) + 1) - Real.log ((j : ℝ) + 1)) =
        Real.log ((K : ℝ) + 1) - Real.log ((0 : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) K
  rw [htele, zero_add, Real.log_one, sub_zero] at hsum
  exact hsum

private lemma sum_inv_sq_le {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), ((1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hterm : ∀ j ∈ Finset.Ico (K + 1) (N + 1),
      ((1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans (Nat.succ_le_succ hK) (Finset.mem_Ico.mp hj).1
    have hj2_real : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have hj_pos : (0 : ℝ) < j := by linarith
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    rw [hcast]
    have hsub_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hid : 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
      field_simp [hsub_pos.ne', hj_pos.ne']; ring
    rw [hid]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hsum := Finset.sum_le_sum hterm
  rw [sum_Ico_telescope (fun n ↦ (1 : ℝ) / (n : ℝ)) hKN] at hsum
  have hN_nonneg : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  linarith

private lemma sum_rpow_neg_three_halves_le {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hterm : ∀ j ∈ Finset.Ico (K + 1) (N + 1),
      (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 * ((j - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans (Nat.succ_le_succ hK) (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    set u : ℝ := Real.sqrt ((j - 1 : ℕ) : ℝ)
    set v : ℝ := Real.sqrt (j : ℝ)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hj1_pos
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hj_pos
    have hu_sq : u ^ 2 = (j : ℝ) - 1 := by
      rw [Real.sq_sqrt hj1_pos.le, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hv_sq : v ^ 2 = (j : ℝ) := Real.sq_sqrt hj_pos.le
    have huv_diff : (v - u) * (v + u) = 1 := by linarith
    have hu_lt_v : u < v := by
      have : u ^ 2 < v ^ 2 := by linarith
      nlinarith
    have hu_rpow : ((j - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [Real.rpow_neg hj1_pos.le, ← Real.sqrt_eq_rpow]
    have hv_rpow : (j : ℝ) ^ (-(1 / 2 : ℝ)) = v⁻¹ := by
      rw [Real.rpow_neg hj_pos.le, ← Real.sqrt_eq_rpow]
    have hj_rpow : (j : ℝ) ^ (-(3 / 2 : ℝ)) = (v ^ 3)⁻¹ := by
      rw [Real.rpow_neg hj_pos.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
        Real.rpow_mul hj_pos.le, ← Real.sqrt_eq_rpow]
      norm_num; rfl
    rw [hu_rpow, hv_rpow, hj_rpow]
    have hid : 2 * u⁻¹ - 2 * v⁻¹ = 2 / ((v + u) * u * v) := by
      have : v - u = 1 / (v + u) := by field_simp [(add_pos hv_pos hu_pos).ne']; linarith
      field_simp [hu_pos.ne', hv_pos.ne', (add_pos hv_pos hu_pos).ne']; linarith
    rw [hid, inv_eq_one_div, show (1 : ℝ) / v ^ 3 = 2 / (2 * v ^ 3) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hsum := Finset.sum_le_sum hterm
  rw [sum_Ico_telescope (fun n ↦ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) hKN] at hsum
  have hN_nonneg : 0 ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  linarith

private lemma integral_inv_one_add_abs_eq {X : ℝ} (hX : 0 ≤ X) :
    ∫ t : ℝ in (-X)..X, (1 + |t|)⁻¹ = 2 * Real.log (1 + X) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|)⁻¹) :=
    Continuous.inv₀ (continuous_const.add continuous_abs) fun t ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-X) 0) (hcont.intervalIntegrable 0 X)]
  have hneg : ∫ t : ℝ in (-X)..0, (1 + |t|)⁻¹ = ∫ t : ℝ in 0..X, (1 + |t|)⁻¹ := by
    simpa [neg_zero, neg_neg, abs_neg] using
      intervalIntegral.integral_comp_neg (fun t : ℝ ↦ (1 + |t|)⁻¹) (a := -X) (b := 0)
  rw [hneg, ← two_mul]
  congr 1
  have hcongr : ∫ t : ℝ in 0..X, (1 + |t|)⁻¹ = ∫ t : ℝ in 0..X, (t + 1)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX] at ht
    rw [abs_of_nonneg ht.1, add_comm 1 t]
  rw [hcongr, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u⁻¹) 1]
  simp only [zero_add, add_comm X 1]
  rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]

private lemma integral_log_five_add_div_sq_le {X T : ℝ} (hX : 2 ≤ X) (hXT : X ≤ T) :
    ∫ t : ℝ in X..T, Real.log (5 + t) / t ^ 2 ≤ (Real.log (5 + X) + 4) / X := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc X T := by
    rw [Set.uIcc_of_le hXT]; exact fun h0 ↦ by linarith [h0.1]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ Real.log (5 + t) / t ^ 2) (Set.uIcc X T) := by
    rw [Set.uIcc_of_le hXT]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
    exact ((Real.continuousAt_log (by change 5 + t ≠ 0; linarith)).comp
      (continuousAt_const.add continuousAt_id)
      |>.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
  have hg_cont : ContinuousOn
      (fun t : ℝ ↦ Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)))
      (Set.uIcc X T) := by
    rw [Set.uIcc_of_le hXT]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
    exact ((continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl ht_pos.ne'))).add
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl ht_pos.ne')))).continuousWithinAt
  have hmono :
      ∫ t : ℝ in X..T, Real.log (5 + t) / t ^ 2 ≤
        ∫ t : ℝ in X..T,
          Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hXT
      hf_cont.intervalIntegrable hg_cont.intervalIntegrable fun t ht ↦ ?_
    have htX : X ≤ t := ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos htX
    have hratio : (5 + t) / (5 + X) ≤ t / X := by rw [div_le_div_iff₀ (by linarith) hX_pos]; nlinarith
    have hlog_le : Real.log (5 + t) ≤ Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (5 + t) = Real.log (5 + X) + Real.log ((5 + t) / (5 + X)) := by
        rw [Real.log_div (by linarith) (by linarith)]; ring
      have h2 := Real.log_le_log (by positivity) hratio
      have h3 : Real.log (t / X) ≤ 2 * Real.sqrt (t / X) := by
        have hsqrt_pos : 0 < Real.sqrt (t / X) := Real.sqrt_pos.mpr (div_pos ht_pos hX_pos)
        have hsq : Real.sqrt (t / X) ^ 2 = t / X := Real.sq_sqrt (div_pos ht_pos hX_pos).le
        have hl := Real.log_le_sub_one_of_pos hsqrt_pos
        calc Real.log (t / X) = Real.log (Real.sqrt (t / X) ^ 2) := by rw [hsq]
          _ = 2 * Real.log (Real.sqrt (t / X)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * (Real.sqrt (t / X) - 1) := by linarith
          _ ≤ 2 * Real.sqrt (t / X) := by linarith
      have h4 : Real.sqrt (t / X) = X ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_div ht_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          Real.rpow_neg hX_pos.le, div_eq_mul_inv, mul_comm]
      linarith
    have hr1 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg ht_pos.le]; norm_cast
    have hr2 : t ^ (1 / 2 : ℝ) / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]; congr 1; norm_num
    calc Real.log (5 + t) / t ^ 2
        ≤ (Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) / t ^ 2 :=
          div_le_div_of_nonneg_right hlog_le (sq_nonneg t)
      _ = Real.log (5 + X) * (t ^ 2)⁻¹ + 2 * X ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) / t ^ 2) := by ring
      _ = Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
          rw [hr1, hr2]
  have hint_rpow1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) MeasureTheory.volume X T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hXT]
    exact fun t ht ↦ (continuousAt_id.rpow continuousAt_const
      (Or.inl (lt_of_lt_of_le hX_pos ht.1).ne')).continuousWithinAt
  have hint_rpow2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) MeasureTheory.volume X T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hXT]
    exact fun t ht ↦ (continuousAt_id.rpow continuousAt_const
      (Or.inl (lt_of_lt_of_le hX_pos ht.1).ne')).continuousWithinAt
  have heval1 : ∫ t : ℝ in X..T, t ^ (-2 : ℝ) ≤ X⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩)]
    have hT1 : T ^ (-2 + 1 : ℝ) = T⁻¹ := by norm_num; exact Real.rpow_neg_one T
    have hX1 : X ^ (-2 + 1 : ℝ) = X⁻¹ := by norm_num; exact Real.rpow_neg_one X
    rw [hT1, hX1]
    have hT_nonneg : 0 ≤ T⁻¹ := by positivity
    norm_num; linarith
  have heval2 : ∫ t : ℝ in X..T, t ^ (-(3 / 2 : ℝ)) ≤ 2 * X ^ (-(1 / 2 : ℝ)) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩)]
    have hT_nonneg : 0 ≤ T ^ (-(3 / 2 : ℝ) + 1) := Real.rpow_nonneg hT_pos.le _
    have hexp : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp] at hT_nonneg ⊢; linarith
  have hadd :
      ∫ t : ℝ in X..T,
          Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) =
        Real.log (5 + X) * (∫ t : ℝ in X..T, t ^ (-2 : ℝ)) +
          2 * X ^ (-(1 / 2 : ℝ)) * (∫ t : ℝ in X..T, t ^ (-(3 / 2 : ℝ))) := by
    rw [intervalIntegral.integral_add (hint_rpow1.const_mul _) (hint_rpow2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hlog5X : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
  have hXhalf_sq : X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ)) = X⁻¹ := by
    rw [← Real.rpow_add hX_pos]; norm_num; exact Real.rpow_neg_one X
  calc ∫ t : ℝ in X..T, Real.log (5 + t) / t ^ 2
      ≤ Real.log (5 + X) * (∫ t : ℝ in X..T, t ^ (-2 : ℝ)) +
          2 * X ^ (-(1 / 2 : ℝ)) * (∫ t : ℝ in X..T, t ^ (-(3 / 2 : ℝ))) := hmono.trans_eq hadd
    _ ≤ Real.log (5 + X) * X⁻¹ + 2 * X ^ (-(1 / 2 : ℝ)) * (2 * X ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = Real.log (5 + X) * X⁻¹ + 4 * (X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ))) := by ring
    _ = (Real.log (5 + X) + 4) / X := by rw [hXhalf_sq]; ring

private lemma part1_integral_bound {a h b x σ T C₁ : ℝ} {E : ℝ → ℂ}
    (ha1 : 1 ≤ a) (hh1 : 1 ≤ h) (hb_eq : b = a + h) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hX_le : x / h ≤ T) (hX_ge : 2 ≤ x / h) (_hh_gt : h < x / 2)
    (hC₁ : 0 < C₁)
    (hE_int : IntervalIntegrable
      (fun t : ℝ ↦ E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (-T) T)
    (hE_bound : ∀ t : ℝ, -T ≤ t → t ≤ T → ‖E t‖ ≤ C₁ * Real.log (5 + |t|)) :
    ‖∫ t : ℝ in (-T)..T, E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      384 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by
  have hh0 : 0 ≤ h := by linarith
  set X : ℝ := x / h
  have hX_pos : 0 < X := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog_gt := (log_sq_lt_half_sqrt_of_ge_250k hx).2
  have hlog_pos : 0 < Real.log x := by linarith
  have hσ_lo : 1 / 4 ≤ σ := by
    rw [hσ_eq]; have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog_pos
    linarith
  have hσ_re0 : 0 ≤ σ := by linarith
  have hnorm_int := hE_int.norm
  have hsub1 : -T ≤ -X := by linarith
  have hsub2 : -X ≤ X := by linarith
  have hsub3 : X ≤ T := hX_le
  have hint_TX := hnorm_int.mono_set
    (by rw [Set.uIcc_of_le hsub1, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right (by linarith))
  have hint_XX := hnorm_int.mono_set
    (by rw [Set.uIcc_of_le hsub2, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc hsub1 hsub3)
  have hint_XT := hnorm_int.mono_set
    (by rw [Set.uIcc_of_le hsub3, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_left (by linarith))
  have hsplit :
      ∫ t : ℝ in (-T)..T, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
        (∫ t : ℝ in (-T)..(-X), ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖) +
        (∫ t : ℝ in (-X)..X, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖) +
        (∫ t : ℝ in X..T, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_TX.trans hint_XX) hint_XT,
      ← intervalIntegral.integral_add_adjacent_intervals hint_TX hint_XX]
  have hX_le_x : X ≤ x := div_le_self hx_pos.le hh1
  have hlog6_lt : Real.log 6 < Real.log x := Real.log_lt_log (by norm_num) (by linarith)
  have hlog_5X : Real.log (5 + X) ≤ 2 * Real.log x := by
    have h2 := Real.log_le_log (by linarith) (show 5 + X ≤ 6 * x by linarith)
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2; linarith
  have hlog_1X : Real.log (1 + X) ≤ 2 * Real.log x := by
    have h2 := Real.log_le_log (by linarith) (show 1 + X ≤ 6 * x by linarith)
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2; linarith
  have hbound_XX :
      ∫ t : ℝ in (-X)..X, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        240 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by
    let M : ℝ := 2 * C₁ * Real.log x * (30 * h * Real.sqrt x)
    have hcont_inv : Continuous (fun t : ℝ ↦ (1 + |t|)⁻¹) :=
      Continuous.inv₀ (continuous_const.add continuous_abs) fun t ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne'
    have hmono :
        ∫ t : ℝ in (-X)..X, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ in (-X)..X, M * (1 + |t|)⁻¹ := by
      refine intervalIntegral.integral_mono_on hsub2 hint_XX
        ((hcont_inv.const_mul M).intervalIntegrable _ _) fun t ht ↦ ?_
      have ht_abs : |t| ≤ X := abs_le.mpr ht
      have hE_t : ‖E t‖ ≤ 2 * C₁ * Real.log x := by
        have h1 := hE_bound t (by linarith [ht.1]) (by linarith [ht.2])
        have h2 := (Real.log_le_log (by positivity) (show 5 + |t| ≤ 5 + X by linarith)).trans hlog_5X
        nlinarith
      have hK_t : ‖smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          30 * h * Real.sqrt x * (1 + |t|)⁻¹ := by
        have hmin := norm_smoothedDiffKernel_bound ha1 hh0 hb_eq hbx hx hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_lo) (by simp)
        simpa [div_eq_mul_inv] using hmin.trans (min_le_left _ _)
      rw [norm_mul]
      calc ‖E t‖ * ‖smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (2 * C₁ * Real.log x) * (30 * h * Real.sqrt x * (1 + |t|)⁻¹) :=
              mul_le_mul hE_t hK_t (norm_nonneg _) (by positivity)
        _ = M * (1 + |t|)⁻¹ := by dsimp [M]; ring
    rw [intervalIntegral.integral_const_mul, integral_inv_one_add_abs_eq hX_pos.le] at hmono
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    calc ∫ t : ℝ in (-X)..X, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ M * (2 * Real.log (1 + X)) := hmono
      _ ≤ M * (2 * (2 * Real.log x)) := by gcongr
      _ = 240 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by dsimp [M]; ring
  have hcont_log_div : ContinuousOn (fun t : ℝ ↦ Real.log (5 + t) / t ^ 2) (Set.Icc X T) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
    exact ((Real.continuousAt_log (by change 5 + t ≠ 0; linarith)).comp
      (continuousAt_const.add continuousAt_id)
      |>.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
  have hbound_XT :
      ∫ t : ℝ in X..T, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        72 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by
    let M : ℝ := C₁ * 24 * x * Real.sqrt x
    have hmono :
        ∫ t : ℝ in X..T, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ in X..T, M * (Real.log (5 + t) / t ^ 2) := by
      refine intervalIntegral.integral_mono_on hsub3 hint_XT
        ((hcont_log_div.const_mul M).mono (by rw [Set.uIcc_of_le hsub3]) |>.intervalIntegrable)
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
      have hE_t : ‖E t‖ ≤ C₁ * Real.log (5 + t) := by
        simpa [abs_of_pos ht_pos] using hE_bound t (by linarith [ht.1]) ht.2
      have hK_t : ‖smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          24 * x * Real.sqrt x / t ^ 2 := by
        simpa using norm_smoothedDiffKernel_div_im_sq ha1 hh0 hb_eq hbx hx hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_re0) (by simp)
          (by simpa using ht_pos.ne')
      rw [norm_mul]
      calc ‖E t‖ * ‖smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C₁ * Real.log (5 + t)) * (24 * x * Real.sqrt x / t ^ 2) :=
              mul_le_mul hE_t hK_t (norm_nonneg _) (mul_nonneg hC₁.le (Real.log_nonneg (by linarith)))
        _ = M * (Real.log (5 + t) / t ^ 2) := by dsimp [M]; ring
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_log := integral_log_five_add_div_sq_le hX_ge hX_le
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    have hxX : x / X = h := by dsimp [X]; field_simp [hh0]
    have hnum : Real.log (5 + X) + 4 ≤ 3 * Real.log x := by linarith
    calc ∫ t : ℝ in X..T, ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ M * ((Real.log (5 + X) + 4) / X) := hmono.trans (mul_le_mul_of_nonneg_left hint_log hM_nonneg)
      _ ≤ M * ((3 * Real.log x) / X) := by gcongr
      _ = 72 * C₁ * (x / X) * Real.sqrt x * Real.log x := by dsimp [M]; ring
      _ = 72 * C₁ * h * Real.sqrt x * Real.log x := by rw [hxX]
      _ ≤ 72 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by
          have : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
          gcongr
  have hbound_TX :
      ∫ t : ℝ in (-T)..(-X), ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        72 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by
    let M : ℝ := C₁ * 24 * x * Real.sqrt x
    have hcont_neg : ContinuousOn (fun t : ℝ ↦ Real.log (5 + (-t)) / (-t) ^ 2) (Set.Icc (-T) (-X)) := by
      intro t ht
      have ht_neg : 0 < -t := by linarith [ht.2]
      exact (((Real.continuousAt_log (by change 5 + -t ≠ 0; linarith)).comp
        (continuousAt_const.add continuousAt_id.neg)).div
        (continuousAt_id.neg.pow 2) (pow_ne_zero 2 ht_neg.ne')).continuousWithinAt
    have hmono :
        ∫ t : ℝ in (-T)..(-X), ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ in (-T)..(-X), M * (Real.log (5 + (-t)) / (-t) ^ 2) := by
      refine intervalIntegral.integral_mono_on hsub1 hint_TX
        ((hcont_neg.const_mul M).mono (by rw [Set.uIcc_of_le hsub1]) |>.intervalIntegrable)
        fun t ht ↦ ?_
      have ht_neg : t < 0 := by linarith [ht.2]
      have hE_t : ‖E t‖ ≤ C₁ * Real.log (5 + (-t)) := by
        simpa [abs_of_neg ht_neg] using hE_bound t ht.1 (by linarith [ht.2])
      have hK_t : ‖smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          24 * x * Real.sqrt x / (-t) ^ 2 := by
        simpa [neg_sq] using norm_smoothedDiffKernel_div_im_sq ha1 hh0 hb_eq hbx hx hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_re0) (by simp)
          (by simpa using ht_neg.ne)
      rw [norm_mul]
      calc ‖E t‖ * ‖smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C₁ * Real.log (5 + (-t))) * (24 * x * Real.sqrt x / (-t) ^ 2) :=
              mul_le_mul hE_t hK_t (norm_nonneg _) (mul_nonneg hC₁.le (Real.log_nonneg (by linarith)))
        _ = M * (Real.log (5 + (-t)) / (-t) ^ 2) := by dsimp [M]; ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun u : ℝ ↦ Real.log (5 + u) / u ^ 2) (a := -T) (b := -X),
      neg_neg, neg_neg] at hmono
    have hint_log := integral_log_five_add_div_sq_le hX_ge hX_le
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    have hxX : x / X = h := by dsimp [X]; field_simp [hh0]
    have hnum : Real.log (5 + X) + 4 ≤ 3 * Real.log x := by linarith
    calc ∫ t : ℝ in (-T)..(-X), ‖E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ M * ((Real.log (5 + X) + 4) / X) := hmono.trans (mul_le_mul_of_nonneg_left hint_log hM_nonneg)
      _ ≤ M * ((3 * Real.log x) / X) := by gcongr
      _ = 72 * C₁ * (x / X) * Real.sqrt x * Real.log x := by dsimp [M]; ring
      _ = 72 * C₁ * h * Real.sqrt x * Real.log x := by rw [hxX]
      _ ≤ 72 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by
          have : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
          gcongr
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (by linarith : -T ≤ T)
    (f := fun t : ℝ ↦ E t * smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I))
  linarith

private lemma integral_inv_vertical_symm_le {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    ‖∫ t : ℝ in (γ - 9 / 8)..(γ + 9 / 8),
        (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹‖ ≤ Real.pi := by
  have hshift :
      (∫ t : ℝ in (γ - 9 / 8)..(γ + 9 / 8),
        (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹) =
      ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((δ : ℂ) + (u : ℂ) * Complex.I)⁻¹ := by
    have h := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
        ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹) γ (a := -9 / 8) (b := 9 / 8)
    rw [show (-9 / 8 : ℝ) + γ = γ - 9 / 8 by ring,
      show (9 / 8 : ℝ) + γ = γ + 9 / 8 by ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun u _ ↦ by congr 1; push_cast; ring
  rw [hshift]
  let f₁ : ℝ → ℝ := fun u ↦ δ * (δ ^ 2 + u ^ 2)⁻¹
  let f₂ : ℝ → ℝ := fun u ↦ u * (δ ^ 2 + u ^ 2)⁻¹
  have hf₁_cont : Continuous f₁ :=
    continuous_const.mul (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2)) fun u ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg u)).ne')
  have hf₂_cont : Continuous f₂ :=
    continuous_id.mul (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2)) fun u ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg u)).ne')
  have hsplit : ∀ u : ℝ, ((δ : ℂ) + (u : ℂ) * Complex.I)⁻¹ =
      ((f₁ u : ℝ) : ℂ) - ((f₂ u : ℝ) : ℂ) * Complex.I := by
    intro u
    have hreal_ne : δ ^ 2 + u ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg u)).ne'
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [f₁, f₂]
    have hcomplex_ne : (δ : ℂ) ^ 2 + (u : ℂ) ^ 2 ≠ 0 := by
      simpa using (Complex.ofReal_ne_zero.mpr hreal_ne)
    push_cast
    field_simp [hcomplex_ne]
    calc ((δ : ℂ) + (u : ℂ) * Complex.I) * ((δ : ℂ) - (u : ℂ) * Complex.I)
        = (δ : ℂ) ^ 2 - (u : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (δ : ℂ) ^ 2 + (u : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [intervalIntegral.integral_congr fun u _ ↦ hsplit u]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ ((f₁ u : ℝ) : ℂ)) MeasureTheory.volume (-9 / 8) (9 / 8) :=
    (Complex.continuous_ofReal.comp hf₁_cont).intervalIntegrable (-9 / 8) (9 / 8)
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ ((f₂ u : ℝ) : ℂ) * Complex.I)
      MeasureTheory.volume (-9 / 8) (9 / 8) :=
    ((Complex.continuous_ofReal.comp hf₂_cont).mul continuous_const).intervalIntegrable (-9 / 8) (9 / 8)
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hofReal1 :
      ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((f₁ u : ℝ) : ℂ) =
        ((∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₁ u : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm (hf₁_cont.intervalIntegrable (-9 / 8) (9 / 8))
  have hofReal2 :
      ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((f₂ u : ℝ) : ℂ) * Complex.I =
        ((∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₂ u : ℝ) : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    exact Complex.ofRealCLM.intervalIntegral_comp_comm (hf₂_cont.intervalIntegrable (-9 / 8) (9 / 8))
  have hf₂_zero : ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₂ u = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg f₂ (a := -9 / 8) (b := 9 / 8)
    have hneg_eq : (fun u : ℝ ↦ f₂ (-u)) = fun u : ℝ ↦ -f₂ u := by ext u; dsimp [f₂]; ring
    rw [hneg_eq, intervalIntegral.integral_neg] at hcomp
    simp only [neg_neg, neg_div] at hcomp
    linarith
  rw [hofReal1, hofReal2, hf₂_zero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.norm_real]
  have hf₁_eval : ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₁ u =
      Real.arctan ((9 / 8) / δ) - Real.arctan ((-9 / 8) / δ) := by
    dsimp [f₁]
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hδ.ne']
    field_simp [hδ.ne']
  rw [hf₁_eval, Real.norm_of_nonneg (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by norm_num) hδ.le)))]
  linarith [Real.arctan_lt_pi_div_two ((9 / 8) / δ), Real.neg_pi_div_two_lt_arctan ((-9 / 8) / δ)]

private lemma dslope_smoothedDiffKernel_rect_bound {a h b x σ : ℝ} {ρ : ℂ}
    (ha1 : 1 ≤ a) (hh0 : 0 ≤ h) (hb_eq : b = a + h) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hρ_re : ρ.re = 1 / 2) :
    ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope (smoothedDiffKernel a b) ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      min (1320 * h * Real.sqrt x / (1 + |ρ.im|))
        (66000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_gt := (log_sq_lt_half_sqrt_of_ge_250k hx).2
  have hσ_lo : 1 / 2 < σ := by
    rw [hσ_eq]; have : 0 < (Real.log x)⁻¹ := inv_pos.mpr (by linarith); linarith
  have hσ_hi : σ ≤ 3 / 4 := by
    rw [hσ_eq]
    have : (Real.log x)⁻¹ ≤ 1 / 4 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    linarith
  let K := smoothedDiffKernel a b
  have hnhds : {s : ℂ | 0 < s.re} ∈ nhds ρ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0 : ℝ) < ρ.re by linarith)
  have hdslope_diff : DifferentiableOn ℂ (dslope K ρ) {s : ℂ | 0 < s.re} :=
    (Complex.differentiableOn_dslope hnhds).mpr (differentiableOn_smoothedDiffKernel ha_pos hb_pos)
  let z₀ : ℂ := ((1 / 4 : ℝ) : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := (σ : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I
  have hz_re : z₀.re = 1 / 4 := by simp [z₀]
  have hw_re : w₀.re = σ := by simp [w₀]
  have hz_im : z₀.im = ρ.im - 9 / 8 := by simp [z₀]
  have hw_im : w₀.im = ρ.im + 9 / 8 := by simp [w₀]
  have hrect_sub : Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le (by linarith)] at hs
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hs.1.1
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope K ρ) z₀ w₀
    (hdslope_diff.mono hrect_sub)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  have hright_eq :
      Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)) -
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I)) := by
    linear_combination hrect
  have hnorm_right :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)‖ +
        ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I)‖ := by
    have hnormI : ‖Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [← hnormI, hright_eq]
    have h1 := norm_sub_le
      (Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)))
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I))
    have h2 := norm_add_le
      (Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I))
    rw [norm_smul, Complex.norm_I, one_mul] at h2
    linarith
  let M : ℝ := min (120 * h * Real.sqrt x / (1 + |ρ.im|))
    (6000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2)
  have hM_nonneg : 0 ≤ M := le_min (by positivity) (by positivity)
  have hK_ρ := norm_smoothedDiffKernel_bound ha1 hh0 hb_eq hbx hx hσ_eq
    (s := ρ) (by linarith) (by linarith)
  have hKw_add_ρ : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ σ → |s.im - ρ.im| ≤ 9 / 8 →
      ‖K s‖ + ‖K ρ‖ ≤ M := by
    intro s hs_lo hs_hi hsim
    have hs_bound := norm_smoothedDiffKernel_bound ha1 hh0 hb_eq hbx hx hσ_eq hs_lo hs_hi
    have him_comp : 1 + |ρ.im| ≤ 3 * (1 + |s.im|) := by
      have h1 : |ρ.im| ≤ |s.im| + |ρ.im - s.im| := by
        simpa [sub_eq_add_neg] using abs_add_le s.im (ρ.im - s.im)
      rw [abs_sub_comm] at h1; linarith [abs_nonneg s.im]
    have him_pos : 0 < 1 + |ρ.im| := by positivity
    have hsim_pos : 0 < 1 + |s.im| := by positivity
    have hK_s_le : ‖K s‖ ≤ min (90 * h * Real.sqrt x / (1 + |ρ.im|))
        (5400 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
      refine le_min ?_ ?_
      · calc ‖K s‖ ≤ 30 * h * Real.sqrt x / (1 + |s.im|) := hs_bound.trans (min_le_left _ _)
          _ = 90 * h * Real.sqrt x / (3 * (1 + |s.im|)) := by field_simp [hsim_pos.ne']; ring
          _ ≤ 90 * h * Real.sqrt x / (1 + |ρ.im|) := by gcongr
      · have hsq : (1 + |ρ.im|) ^ 2 ≤ 9 * (1 + |s.im|) ^ 2 := by nlinarith
        calc ‖K s‖ ≤ 600 * x * Real.sqrt x / (1 + |s.im|) ^ 2 := hs_bound.trans (min_le_right _ _)
          _ = 5400 * x * Real.sqrt x / (9 * (1 + |s.im|) ^ 2) := by field_simp [hsim_pos.ne']; ring
          _ ≤ 5400 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by gcongr
    refine le_min ?_ ?_
    · calc ‖K s‖ + ‖K ρ‖
        ≤ 90 * h * Real.sqrt x / (1 + |ρ.im|) + 30 * h * Real.sqrt x / (1 + |ρ.im|) :=
            add_le_add (hK_s_le.trans (min_le_left _ _)) (hK_ρ.trans (min_le_left _ _))
        _ = 120 * h * Real.sqrt x / (1 + |ρ.im|) := by ring
    · calc ‖K s‖ + ‖K ρ‖
        ≤ 5400 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 + 600 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 :=
            add_le_add (hK_s_le.trans (min_le_right _ _)) (hK_ρ.trans (min_le_right _ _))
        _ = 6000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by ring
  have hdslope_bound : ∀ {s : ℂ} {d : ℝ}, 0 < d → d ≤ ‖s - ρ‖ →
      1 / 4 ≤ s.re → s.re ≤ σ → |s.im - ρ.im| ≤ 9 / 8 → ‖dslope K ρ s‖ ≤ M / d := by
    intro s d hd hdist hs_lo hs_hi hsim
    have hs_ne : s ≠ ρ := fun h0 ↦ by rw [h0, sub_self, norm_zero] at hdist; linarith
    rw [dslope_of_ne K hs_ne, slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    calc ‖K s - K ρ‖ / ‖s - ρ‖
        ≤ M / ‖s - ρ‖ := div_le_div_of_nonneg_right
            ((norm_sub_le _ _).trans (hKw_add_ρ s hs_lo hs_hi hsim)) (norm_nonneg _)
      _ ≤ M / d := div_le_div_of_nonneg_left hM_nonneg hd hdist
  have hleft :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 9 * M := by
    have hle_direct := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ.im - 9 / 8)
      (b := ρ.im + 9 / 8) (C := 4 * M)
      (f := fun t : ℝ ↦ dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) fun t ht ↦ ?_
    · have habs : |ρ.im + 9 / 8 - (ρ.im - 9 / 8)| = 9 / 4 := by norm_num
      rw [habs] at hle_direct; linarith
    · rw [Set.uIoc_of_le (by linarith)] at ht
      have hdist : (1 / 4 : ℝ) ≤ ‖(((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := by
        have hre : ((((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ).re = -1 / 4 := by
          simp [hρ_re]; norm_num
        calc (1 / 4 : ℝ) = |(-1 / 4 : ℝ)| := by norm_num
          _ = |((((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ).re| := by rw [hre]
          _ ≤ ‖(((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := Complex.abs_re_le_norm _
      have him : |((((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I).im - ρ.im)| ≤ 9 / 8 := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith [hdslope_bound (by norm_num : (0 : ℝ) < 1 / 4) hdist (by simp) (by simp; linarith) him]
  have htop :
      ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)‖ ≤ M := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 4) (b := σ)
      (C := M) (f := fun u : ℝ ↦ dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I))
      fun u hu ↦ ?_
    · have habs : |σ - 1 / 4| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith
    · rw [Set.uIoc_of_le (by linarith)] at hu
      have hdist : (1 : ℝ) ≤ ‖((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := by
        have him : (((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im = 9 / 8 := by simp
        calc (1 : ℝ) ≤ |(9 / 8 : ℝ)| := by norm_num
          _ = |(((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im| := by rw [him]
          _ ≤ ‖((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := Complex.abs_im_le_norm _
      have him : |(((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I).im - ρ.im)| ≤ 9 / 8 := by
        simp; norm_num
      simpa using hdslope_bound (by norm_num : (0 : ℝ) < 1) hdist (by simp; linarith [hu.1])
        (by simp; linarith [hu.2]) him
  have hbot :
      ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I)‖ ≤ M := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 4) (b := σ)
      (C := M) (f := fun u : ℝ ↦ dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I))
      fun u hu ↦ ?_
    · have habs : |σ - 1 / 4| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith
    · rw [Set.uIoc_of_le (by linarith)] at hu
      have hdist : (1 : ℝ) ≤ ‖((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := by
        have him : (((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im = -(9 / 8) := by simp
        calc (1 : ℝ) ≤ |(-(9 / 8) : ℝ)| := by norm_num
          _ = |(((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im| := by rw [him]
          _ ≤ ‖((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := Complex.abs_im_le_norm _
      have him : |(((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I).im - ρ.im)| ≤ 9 / 8 := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]; norm_num
      simpa using hdslope_bound (by norm_num : (0 : ℝ) < 1) hdist (by simp; linarith [hu.1])
        (by simp; linarith [hu.2]) him
  have h11 :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11 * M := by linarith
  refine le_min ?_ ?_
  · exact (h11.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))).trans_eq (by ring)
  · exact (h11.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))).trans_eq (by ring)

private lemma interior_zero_integral_bound {a h b x σ T : ℝ} {ρ : ℂ}
    (ha1 : 1 ≤ a) (hh0 : 0 ≤ h) (hb_eq : b = a + h) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hρ_re : ρ.re = 1 / 2) (hρ_im : |ρ.im| ≤ T - 2) :
    ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖ ≤
      min (1500 * h * Real.sqrt x / (1 + |ρ.im|))
        (68000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_gt := (log_sq_lt_half_sqrt_of_ge_250k hx).2
  set δ : ℝ := (Real.log x)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by linarith)
  have hσ_val : σ = 1 / 2 + δ := hσ_eq
  have hσ_pos : 0 < σ := by linarith
  let g : ℝ → ℂ := fun t ↦
    smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
      (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
  have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
    intro t h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hρ_re,
      Complex.zero_re] at hre
    rw [hσ_val] at hre; linarith
  have hind_eq :
      (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0) =
        (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator g := by
    ext t
    have hmem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
      rw [Set.mem_Icc, abs_sub_comm, abs_le]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
             fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    by_cases ht : |ρ.im - t| ≤ 9 / 8
    · simp [ht, hmem.mpr ht]
    · simp [ht, mt hmem.mp ht]
  have hinter :
      ∫ t : ℝ in (-T)..T, (if |ρ.im - t| ≤ 9 / 8 then g t else 0) =
        ∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8), g t := by
    have _ : 0 ≤ T := by linarith [abs_nonneg ρ.im]
    rw [hind_eq, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have him_bounds := abs_le.mp hρ_im
    have hinter_eq :
        Set.Ioc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) =
          Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) :=
      Set.inter_eq_right.mpr fun t ht ↦ ⟨by linarith [ht.1, him_bounds.1], by linarith [ht.2, him_bounds.2]⟩
    rw [hinter_eq]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
  rw [hinter]
  let K := smoothedDiffKernel a b
  have hsplit : ∀ t : ℝ,
      g t = K ρ * (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹ +
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    dsimp [g]
    have hsub := sub_smul_dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)
    rw [smul_eq_mul] at hsub
    have hd : dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        (K ((σ : ℂ) + (t : ℂ) * Complex.I) - K ρ) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ) := by
      field_simp [hden_ne t]; rw [mul_comm]; exact hsub
    rw [hd]; ring
  have hint_inv : IntervalIntegrable
      (fun t : ℝ ↦ K ρ * (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
      MeasureTheory.volume (ρ.im - 9 / 8) (ρ.im + 9 / 8) :=
    ((Continuous.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
      hden_ne).const_mul _).intervalIntegrable _ _
  have hint_dslope : IntervalIntegrable
      (fun t : ℝ ↦ dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
    have hnhds : {s : ℂ | 0 < s.re} ∈ nhds ρ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0 : ℝ) < ρ.re by linarith)
    exact (((Complex.differentiableOn_dslope hnhds).mpr
      (differentiableOn_smoothedDiffKernel ha_pos hb_pos)).continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      fun _ ↦ by simpa using hσ_pos).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun t _ ↦ hsplit t,
    intervalIntegral.integral_add hint_inv hint_dslope,
    intervalIntegral.integral_const_mul]
  have hnorm_sum :
      ‖K ρ * (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹) +
        ∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ +
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [← norm_mul]; exact norm_add_le _ _
  have hinv_le :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ ≤ Real.pi := by
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hρ_re]
    have hcongr :
        (fun t : ℝ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹) =
          fun t : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
            ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))⁻¹ := by
      ext t; rw [hσ_val, ← hρ_eq]
    rw [hcongr]
    exact integral_inv_vertical_symm_le hδ ρ.im
  have hKρ := norm_smoothedDiffKernel_bound ha1 hh0 hb_eq hbx hx hσ_eq
    (s := ρ) (by linarith) (by linarith)
  have hdslope_le := dslope_smoothedDiffKernel_rect_bound ha1 hh0 hb_eq hbx hx hσ_eq hρ_re
  have hpi_le : Real.pi ≤ 3.2 := Real.pi_lt_d2.le.trans (by norm_num)
  refine hnorm_sum.trans (le_min ?_ ?_)
  · have h1 := mul_le_mul (hKρ.trans (min_le_left _ _)) (hinv_le.trans hpi_le)
      (norm_nonneg _) (by positivity)
    have h2 := hdslope_le.trans (min_le_left _ _)
    have hnn : 0 ≤ h * Real.sqrt x / (1 + |ρ.im|) := by positivity
    calc ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
            (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ +
          ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
            dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (30 * h * Real.sqrt x / (1 + |ρ.im|)) * 3.2 +
            1320 * h * Real.sqrt x / (1 + |ρ.im|) := add_le_add h1 h2
      _ = 1416 * (h * Real.sqrt x / (1 + |ρ.im|)) := by ring
      _ ≤ 1500 * (h * Real.sqrt x / (1 + |ρ.im|)) := by linarith
      _ = 1500 * h * Real.sqrt x / (1 + |ρ.im|) := by ring
  · have h1 := mul_le_mul (hKρ.trans (min_le_right _ _)) (hinv_le.trans hpi_le)
      (norm_nonneg _) (by positivity)
    have h2 := hdslope_le.trans (min_le_right _ _)
    have hnn : 0 ≤ x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by positivity
    calc ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
            (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ +
          ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
            dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (600 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) * 3.2 +
            66000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := add_le_add h1 h2
      _ = 67920 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by ring
      _ ≤ 68000 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by linarith
      _ = 68000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by ring

private lemma one_add_abs_ge_half_of_floor {k : ℤ} {γ : ℝ}
    (hk1 : (k : ℝ) ≤ γ) (hk2 : γ < (k : ℝ) + 1) :
    (1 + |(k : ℝ)|) / 2 ≤ 1 + |γ| := by
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonneg hk_nonneg, abs_of_nonneg (by linarith)]; linarith
  · have hk_neg : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [abs_of_nonpos (by linarith : (k : ℝ) ≤ 0), abs_of_neg (by linarith : γ < 0)]; linarith

private lemma length_filter_filter_le {α : Type*} (L : List α) (P Q : α → Bool) :
    ((L.filter Q).filter P).length ≤ (L.filter P).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases hq : Q a <;> by_cases hp : P a <;>
      simp only [List.filter_cons, hq, hp, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
      omega

private lemma interior_zero_sum_bound {a h b x σ T C₀ : ℝ} {L : List ℂ}
    (ha1 : 1 ≤ a) (hh0 : 0 ≤ h) (hb_eq : b = a + h) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hX_ge : 2 ≤ x / h) (hX_le_x : x / h ≤ x) (_hT : 4 ≤ T)
    (hC₀ : 0 < C₀)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    ((L.filter (fun ρ ↦ |ρ.im| ≤ T - 2)).map (fun ρ ↦
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖)).sum ≤
      4500000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 := by
  set L_int := L.filter (fun ρ ↦ |ρ.im| ≤ T - 2)
  set N : ℕ := Nat.ceil T + 2
  set K : ℕ := Nat.ceil (x / h)
  have hK_ge : 2 ≤ K := by exact_mod_cast (Nat.lt_ceil.mpr (show (1 : ℝ) < x / h by linarith))
  have hK_pos : 0 < K := by omega
  have hlog_gt := (log_sq_lt_half_sqrt_of_ge_250k hx).2
  have hlog_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith
  have hK_le_x1 : (K : ℝ) ≤ x + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / h); linarith
  have hlog6_lt : Real.log 6 < Real.log x := Real.log_lt_log (by norm_num) (by linarith)
  have hlog_K5 : Real.log (5 + (K : ℝ)) ≤ 2 * Real.log x := by
    have h2 := Real.log_le_log (by linarith) (show 5 + (K : ℝ) ≤ 6 * x by linarith)
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2; linarith
  have hlog_K1 : 1 + Real.log ((K : ℝ) + 1) ≤ 3 * Real.log x := by
    have h2 := Real.log_le_log (by positivity) (show (K : ℝ) + 1 ≤ 6 * x by linarith)
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2; linarith
  let f : ℂ → ℝ := fun ρ ↦
    ‖∫ t : ℝ in (-T)..T,
      if |ρ.im - t| ≤ 9 / 8
      then smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
      else 0‖
  have hf_le : ∀ ρ ∈ L_int,
      f ρ ≤ min (1500 * h * Real.sqrt x / (1 + |ρ.im|))
        (68000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
    intro ρ hρ
    have hmem := List.mem_filter.mp hρ
    exact interior_zero_integral_bound ha1 hh0 hb_eq hbx hx hσ_eq
      (hL_mem ρ hmem.1).1 (of_decide_eq_true hmem.2)
  let M_fin : ℕ := max N K
  have hbuckets :
      (L_int.map f).sum ≤
        ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
          ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum := by
    have hswap :
        ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
            ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum =
          (L_int.map (fun ρ ↦
            ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
              if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)).sum := by
      have h1 : ∀ k : ℤ,
          ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum =
            (L_int.map (fun ρ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)).sum :=
        fun k ↦ list_filter_map_sum L_int (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) f
      simp_rw [h1]
      clear h1 hf_le
      induction L_int with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [hswap]; clear hswap
    have hterm : ∀ ρ ∈ L_int,
        f ρ ≤ ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
          if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0 := by
      intro ρ hρ
      have hρ_im : |ρ.im| ≤ T - 2 := of_decide_eq_true (List.mem_filter.mp hρ).2
      let k₀ : ℤ := ⌊ρ.im⌋
      have hk₀_mem : k₀ ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
        rw [Finset.mem_Icc]
        have hT_le_N : T ≤ (N : ℝ) := by have := Nat.le_ceil T; dsimp [N]; push_cast; linarith
        have hNM : (N : ℝ) ≤ (M_fin : ℝ) := by exact_mod_cast le_max_left N K
        have h1 : -(M_fin : ℝ) ≤ ρ.im := by linarith [(abs_le.mp hρ_im).1]
        have h2 : ρ.im ≤ (M_fin : ℝ) := by linarith [(abs_le.mp hρ_im).2]
        exact ⟨Int.le_floor.mpr (by exact_mod_cast h1),
          Int.cast_le.mp ((Int.floor_le ρ.im).trans h2)⟩
      have hk₀_cond : (k₀ : ℝ) ≤ ρ.im ∧ ρ.im < (k₀ : ℝ) + 1 :=
        ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      have hsingle := Finset.single_le_sum
        (f := fun k : ℤ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) hk₀_mem
      simpa [hk₀_cond] using hsingle
    clear hf_le; revert hterm
    induction L_int with
    | nil => intro _; simp
    | cons ρ _ ih =>
      intro hterm
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hterm ρ (by simp)) (ih fun r hr ↦ hterm r (by simp [hr]))
  have hbucket_bound : ∀ k : ℤ,
      ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum ≤
        C₀ * Real.log (5 + |(k : ℝ)|) *
          min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
            (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) := by
    intro k
    set Bk := L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)
    let Mk : ℝ := min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
      (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
    have hMk_each : ∀ ρ ∈ Bk, f ρ ≤ Mk := by
      intro ρ hρ
      have hmem := List.mem_filter.mp hρ
      have hk_cond : (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 := of_decide_eq_true hmem.2
      have h1 := hf_le ρ hmem.1
      have hden := one_add_abs_ge_half_of_floor hk_cond.1 hk_cond.2
      have hk_pos : 0 < 1 + |(k : ℝ)| := by positivity
      refine le_min ?_ ?_
      · calc f ρ ≤ 1500 * h * Real.sqrt x / (1 + |ρ.im|) := h1.trans (min_le_left _ _)
          _ ≤ 1500 * h * Real.sqrt x / ((1 + |(k : ℝ)|) / 2) := by gcongr
          _ = 3000 * h * Real.sqrt x / (1 + |(k : ℝ)|) := by field_simp [hk_pos.ne']; ring
      · have hsq : ((1 + |(k : ℝ)|) / 2) ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by nlinarith
        calc f ρ ≤ 68000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := h1.trans (min_le_right _ _)
          _ ≤ 68000 * x * Real.sqrt x / ((1 + |(k : ℝ)|) / 2) ^ 2 := by gcongr
          _ = 272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2 := by field_simp [hk_pos.ne']; ring
    have hMk_nn : 0 ≤ Mk := le_min (by positivity) (by positivity)
    have hsum_le : (Bk.map f).sum ≤ (Bk.length : ℝ) * Mk := by
      clear hL_cnt hbuckets; revert hMk_each
      induction Bk with
      | nil => intro _; simp
      | cons ρ _ ih =>
        intro hMk_each
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        linarith [hMk_each ρ (by simp), ih (fun r hr ↦ hMk_each r (by simp [hr]))]
    have hlen_le : (Bk.length : ℝ) ≤ C₀ * Real.log (5 + |(k : ℝ)|) := by
      have hsub : Bk.length ≤ (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length :=
        length_filter_filter_le L _ _
      exact (Nat.cast_le.mpr hsub).trans (hL_cnt k)
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hlen_le hMk_nn)
  have hsum_buckets := hbuckets.trans (Finset.sum_le_sum fun k _ ↦ hbucket_bound k)
  let S_small : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsub_small : S_small ⊆ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢
    have hKM : (K : ℤ) ≤ (M_fin : ℤ) := by exact_mod_cast le_max_right N K
    exact ⟨by omega, by omega⟩
  rw [← Finset.sum_sdiff hsub_small] at hsum_buckets
  have hsmall_bound :
      ∑ k ∈ S_small,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
              (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤
        36000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 := by
    have hterm_small : ∀ k ∈ S_small,
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
              (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤
          (6000 * C₀ * h * Real.sqrt x * Real.log x) * (1 / (1 + |(k : ℝ)|)) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ (K : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have hlog_k : Real.log (5 + |(k : ℝ)|) ≤ 2 * Real.log x :=
        (Real.log_le_log (by positivity) (by linarith)).trans hlog_K5
      calc C₀ * Real.log (5 + |(k : ℝ)|) *
            min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
              (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
          ≤ (C₀ * (2 * Real.log x)) * (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_k hC₀.le) (min_le_left _ _)
                (le_min (by positivity) (by positivity)) (by positivity)
        _ = (6000 * C₀ * h * Real.sqrt x * Real.log x) * (1 / (1 + |(k : ℝ)|)) := by ring
    have hsum1 := (Finset.sum_le_sum hterm_small).trans_eq
      (Finset.mul_sum S_small (fun k : ℤ ↦ 1 / (1 + |(k : ℝ)|)) _).symm
    have hIcc_bound :
        ∑ k ∈ S_small, (1 : ℝ) / (1 + |(k : ℝ)|) ≤
          2 * ∑ j ∈ Finset.range (K + 1), (1 : ℝ) / ((j : ℝ) + 1) := by
      have hmap : S_small ⊆ (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
          (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)) := by
        intro k hk; rw [Finset.mem_Icc] at hk
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        rcases le_or_gt 0 k with hk0 | hk0
        · left; exact ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · right; exact ⟨(-k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k : ℤ ↦ (1 : ℝ) / (1 + |(k : ℝ)|)) hmap (fun _ _ _ ↦ by positivity)
      have hui := Finset.sum_union_inter
        (f := fun k : ℤ ↦ (1 : ℝ) / (1 + |(k : ℝ)|))
        (s₁ := (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)))
        (s₂ := (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)))
      have hinter_nn : 0 ≤ ∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∩
          (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)), (1 : ℝ) / (1 + |(k : ℝ)|) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hpos_img :
          ∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)), (1 : ℝ) / (1 + |(k : ℝ)|) ≤
            ∑ j ∈ Finset.range (K + 1), (1 : ℝ) / ((j : ℝ) + 1) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast h)]
        exact Finset.sum_le_sum fun j _ ↦ le_of_eq (by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j), add_comm])
      have hneg_img :
          ∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)), (1 : ℝ) / (1 + |(k : ℝ)|) ≤
            ∑ j ∈ Finset.range (K + 1), (1 : ℝ) / ((j : ℝ) + 1) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast neg_inj.mp h)]
        exact Finset.sum_le_sum fun j _ ↦ le_of_eq (by simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j), add_comm])
      linarith
    have hharm := sum_inv_add_one_le K
    calc ∑ k ∈ S_small, _
        ≤ (6000 * C₀ * h * Real.sqrt x * Real.log x) * ∑ k ∈ S_small, (1 : ℝ) / (1 + |(k : ℝ)|) := hsum1
      _ ≤ (6000 * C₀ * h * Real.sqrt x * Real.log x) * (2 * (1 + Real.log ((K : ℝ) + 1))) := by
          gcongr; linarith
      _ ≤ (6000 * C₀ * h * Real.sqrt x * Real.log x) * (2 * (3 * Real.log x)) := by gcongr
      _ = 36000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hlarge_bound :
      ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
              (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤
        4400000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 := by
    set X : ℝ := x / h
    have hX_pos : 0 < X := by linarith
    have hX_le_K : X ≤ (K : ℝ) := Nat.le_ceil X
    have hlog_5X : Real.log (5 + X) ≤ 2 * Real.log x := by
      have h2 := Real.log_le_log (by linarith) (show 5 + X ≤ 6 * x by linarith)
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2; linarith
    have hterm_large : ∀ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
              (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤
          (272000 * C₀ * x * Real.sqrt x) *
            ((Real.log (5 + X) / |(k : ℝ)| ^ 2) +
              2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
      have hk_gt : (K : ℝ) < |(k : ℝ)| := by
        have hnot : ¬ (-(K : ℤ) ≤ k ∧ k ≤ (K : ℤ)) := hk.2
        rcases le_or_gt 0 k with hk0 | hk0
        · have hk_gt_int : (K : ℤ) < k := by omega
          have h1 : (K : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt_int
          rwa [abs_of_nonneg (by exact_mod_cast hk0)]
        · have hk_lt_int : k < -(K : ℤ) := by omega
          have h1 : (k : ℝ) < -(K : ℝ) := by exact_mod_cast hk_lt_int
          rw [abs_of_neg (by exact_mod_cast hk0)]; linarith
      have hk_gt_X : X < |(k : ℝ)| := hX_le_K.trans_lt hk_gt
      have hk_pos : 0 < |(k : ℝ)| := hX_pos.trans hk_gt_X
      have hratio : (5 + |(k : ℝ)|) / (5 + X) ≤ |(k : ℝ)| / X := by
        rw [div_le_div_iff₀ (by linarith) hX_pos]; nlinarith
      have hlog_k : Real.log (5 + |(k : ℝ)|) ≤
          Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (5 + |(k : ℝ)|) =
            Real.log (5 + X) + Real.log ((5 + |(k : ℝ)|) / (5 + X)) := by
          rw [Real.log_div (by linarith) (by linarith)]; ring
        have h2 := Real.log_le_log (by positivity) hratio
        have h3 : Real.log (|(k : ℝ)| / X) ≤ 2 * Real.sqrt (|(k : ℝ)| / X) := by
          have hsqrt_pos : 0 < Real.sqrt (|(k : ℝ)| / X) := Real.sqrt_pos.mpr (div_pos hk_pos hX_pos)
          have hsq : Real.sqrt (|(k : ℝ)| / X) ^ 2 = |(k : ℝ)| / X :=
            Real.sq_sqrt (div_pos hk_pos hX_pos).le
          have hl := Real.log_le_sub_one_of_pos hsqrt_pos
          calc Real.log (|(k : ℝ)| / X) = Real.log (Real.sqrt (|(k : ℝ)| / X) ^ 2) := by rw [hsq]
            _ = 2 * Real.log (Real.sqrt (|(k : ℝ)| / X)) := by rw [Real.log_pow]; norm_num
            _ ≤ 2 * (Real.sqrt (|(k : ℝ)| / X) - 1) := by linarith
            _ ≤ 2 * Real.sqrt (|(k : ℝ)| / X) := by linarith
        have h4 : Real.sqrt (|(k : ℝ)| / X) = X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_div hk_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            Real.rpow_neg hX_pos.le, div_eq_mul_inv, mul_comm]
        linarith
      have hden_k : 272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2 ≤
          272000 * x * Real.sqrt x / |(k : ℝ)| ^ 2 := by
        have hsq : |(k : ℝ)| ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith
        gcongr
      have hdiv_rpow : |(k : ℝ)| ^ (1 / 2 : ℝ) / |(k : ℝ)| ^ 2 = |(k : ℝ)| ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast |(k : ℝ)| 2, ← Real.rpow_sub hk_pos]; congr 1; norm_num
      calc C₀ * Real.log (5 + |(k : ℝ)|) *
            min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
              (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
          ≤ (C₀ * (Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ))) *
              (272000 * x * Real.sqrt x / |(k : ℝ)| ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_k hC₀.le)
                ((min_le_right _ _).trans hden_k) (le_min (by positivity) (by positivity))
                (mul_nonneg hC₀.le (add_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
        _ = (272000 * C₀ * x * Real.sqrt x) *
              (Real.log (5 + X) / |(k : ℝ)| ^ 2 +
                2 * X ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (1 / 2 : ℝ) / |(k : ℝ)| ^ 2)) := by ring
        _ = (272000 * C₀ * x * Real.sqrt x) *
              (Real.log (5 + X) / |(k : ℝ)| ^ 2 +
                2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by rw [hdiv_rpow]
    have hIco_map :
        Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small ⊆
          (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
            (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_or_gt 0 k with hk0 | hk0
      · left; exact ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨(-k).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    let g_tail : ℤ → ℝ := fun k ↦
      Real.log (5 + X) / |(k : ℝ)| ^ 2 + 2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))
    have hg_nn : ∀ k : ℤ, 0 ≤ g_tail k := fun k ↦ by
      dsimp [g_tail]
      exact add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg _)) (by positivity)
    have hK_le_M : K ≤ M_fin := le_max_right N K
    have hsum_tail_pos :
        ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), g_tail k ≤
          Real.log (5 + X) * (1 / (K : ℝ)) +
            2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast h)]
      have hcongr : ∀ j ∈ Finset.Ico (K + 1) (M_fin + 1),
          g_tail (j : ℤ) = Real.log (5 + X) * ((1 : ℝ) / (j : ℝ) ^ 2) +
            2 * X ^ (-(1 / 2 : ℝ)) * ((j : ℝ) ^ (-(3 / 2 : ℝ))) := by
        intro j _; dsimp [g_tail]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j), div_eq_mul_inv, ← one_div]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs1 := sum_inv_sq_le hK_pos hK_le_M
      have hs2 := sum_rpow_neg_three_halves_le hK_pos hK_le_M
      have hlog5X_nn : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
      gcongr
    have hsum_tail_neg :
        ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k ≤
          Real.log (5 + X) * (1 / (K : ℝ)) +
            2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast neg_inj.mp h)]
      have heq : ∀ j : ℕ, g_tail (-(j : ℤ)) = g_tail (j : ℤ) := fun j ↦ by dsimp [g_tail]; simp [abs_neg]
      simp_rw [heq]
      have hcongr : ∀ j ∈ Finset.Ico (K + 1) (M_fin + 1),
          g_tail (j : ℤ) = Real.log (5 + X) * ((1 : ℝ) / (j : ℝ) ^ 2) +
            2 * X ^ (-(1 / 2 : ℝ)) * ((j : ℝ) ^ (-(3 / 2 : ℝ))) := by
        intro j _; dsimp [g_tail]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j), div_eq_mul_inv, ← one_div]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs1 := sum_inv_sq_le hK_pos hK_le_M
      have hs2 := sum_rpow_neg_three_halves_le hK_pos hK_le_M
      have hlog5X_nn : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
      gcongr
    have hK_inv_le : (1 : ℝ) / (K : ℝ) ≤ 1 / X := div_le_div_of_nonneg_left zero_le_one hX_pos hX_le_K
    have hK_half_le : (K : ℝ) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg K), Real.rpow_neg hX_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) (Real.rpow_le_rpow hX_pos.le hX_le_K (by norm_num))
    have hXhalf_sq : X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ)) = X⁻¹ := by
      rw [← Real.rpow_add hX_pos]; norm_num; exact Real.rpow_neg_one X
    have hg_sum :
        ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, g_tail k ≤ (6 * Real.log x) / X := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hIco_map (fun k _ _ ↦ hg_nn k)
      have hui := Finset.sum_union_inter (f := g_tail)
        (s₁ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)))
        (s₂ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)))
      have hinter_nn : 0 ≤ ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∩
          (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k :=
        Finset.sum_nonneg fun k _ ↦ hg_nn k
      have hbound_one :
          Real.log (5 + X) * (1 / (K : ℝ)) +
              2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ≤ (3 * Real.log x) / X := by
        have ht1 := mul_le_mul_of_nonneg_left hK_inv_le (Real.log_nonneg (show (1 : ℝ) ≤ 5 + X by linarith))
        have ht2 : 2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ≤
            2 * X ^ (-(1 / 2 : ℝ)) * (2 * X ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_half_le (by norm_num)) (by positivity)
        calc Real.log (5 + X) * (1 / (K : ℝ)) +
              2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ)))
            ≤ Real.log (5 + X) * (1 / X) + 2 * X ^ (-(1 / 2 : ℝ)) * (2 * X ^ (-(1 / 2 : ℝ))) :=
              add_le_add ht1 ht2
          _ = Real.log (5 + X) * (1 / X) + 4 * (X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ))) := by ring
          _ = (Real.log (5 + X) + 4) / X := by rw [hXhalf_sq]; ring
          _ ≤ (3 * Real.log x) / X := div_le_div_of_nonneg_right (by linarith) hX_pos.le
      calc ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, g_tail k
          ≤ (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), g_tail k) +
              (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k) := by
              linarith
        _ ≤ (3 * Real.log x) / X + (3 * Real.log x) / X :=
              add_le_add (hsum_tail_pos.trans hbound_one) (hsum_tail_neg.trans hbound_one)
        _ = (6 * Real.log x) / X := by ring
    have hsum_all := (Finset.sum_le_sum hterm_large).trans_eq (Finset.mul_sum _ g_tail _).symm
    have hxX : x / X = h := by
      dsimp [X]
      have hh_ne : h ≠ 0 := fun h0 ↦ by simp [X, h0] at hX_ge; norm_num at hX_ge
      field_simp [hh_ne]
    have hlog_le_sq : Real.log x ≤ (Real.log x) ^ 2 := by
      simpa [one_mul, sq] using mul_le_mul_of_nonneg_right
        (le_trans (by norm_num : (1 : ℝ) ≤ 4.8) hlog_gt.le) hlog_pos.le
    calc (Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small).sum
            (fun k ↦ C₀ * Real.log (5 + |(k : ℝ)|) *
              min (3000 * h * Real.sqrt x / (1 + |(k : ℝ)|))
                (272000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2))
        ≤ (272000 * C₀ * x * Real.sqrt x) * ((6 * Real.log x) / X) :=
            hsum_all.trans (mul_le_mul_of_nonneg_left hg_sum (by positivity))
      _ = (1632000 * C₀ * (x / X) * Real.sqrt x) * Real.log x := by ring
      _ = (1632000 * C₀ * h * Real.sqrt x) * Real.log x := by rw [hxX]
      _ ≤ (1632000 * C₀ * h * Real.sqrt x) * (Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
      _ = 1632000 * (C₀ * h * Real.sqrt x * (Real.log x) ^ 2) := by ring
      _ ≤ 4400000 * (C₀ * h * Real.sqrt x * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 4400000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 := by ring
  calc (L_int.map f).sum
      ≤ 4400000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 +
          36000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 :=
          hsum_buckets.trans (add_le_add hlarge_bound hsmall_bound)
    _ = 4436000 * (C₀ * h * Real.sqrt x * (Real.log x) ^ 2) := by ring
    _ ≤ 4500000 * (C₀ * h * Real.sqrt x * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 4500000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2 := by ring

private lemma boundary_zero_sum_bound {a h b x σ T C₀ : ℝ} {L : List ℂ}
    (ha1 : 1 ≤ a) (hh0 : 0 ≤ h) (hb_eq : b = a + h) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hT : 9 ≤ T) (hC₀ : 0 < C₀)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    ((L.filter (fun ρ ↦ T - 2 < |ρ.im|)).map (fun ρ ↦
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖)).sum ≤
      ((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
        (288 * x * Real.sqrt x * Real.log x / T ^ 2) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog_gt := (log_sq_lt_half_sqrt_of_ge_250k hx).2
  have hlog_pos : 0 < Real.log x := by linarith
  set δ : ℝ := (Real.log x)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hlog_pos
  have hσ_pos : 0 < σ := by rw [hσ_eq]; linarith
  have hσ_re0 : 0 ≤ σ := hσ_pos.le
  set N : ℕ := Nat.ceil T + 2
  have hL_len : (L.length : ℝ) ≤ (2 * (N : ℝ) + 1) * C₀ * Real.log (5 + (N : ℝ)) := by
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
              (L.map (fun ρ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)).sum :=
          fun k ↦ length_filter_eq_sum_ite L (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)
        simp_rw [h1]; clear h1 hL_mem hL_cnt
        induction L with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hswap]; clear hswap
      have hterm : ∀ ρ ∈ L,
          1 ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0 := by
        intro ρ hρ
        have hρ_im := (hL_mem ρ hρ).2
        let k₀ : ℤ := ⌊ρ.im⌋
        have hk₀_mem : k₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          rw [Finset.mem_Icc]
          have hT_le_N : T + 2 ≤ (N : ℝ) := by have := Nat.le_ceil T; dsimp [N]; push_cast; linarith
          have h1 : -(N : ℝ) ≤ ρ.im := by linarith [(abs_le.mp hρ_im).1]
          have h2 : ρ.im ≤ (N : ℝ) := by linarith [(abs_le.mp hρ_im).2]
          exact ⟨Int.le_floor.mpr (by exact_mod_cast h1),
            Int.cast_le.mp ((Int.floor_le ρ.im).trans h2)⟩
        have hk₀_cond : (k₀ : ℝ) ≤ ρ.im ∧ ρ.im < (k₀ : ℝ) + 1 :=
          ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
        simpa [hk₀_cond] using Finset.single_le_sum
          (f := fun k : ℤ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) hk₀_mem
      clear hL_mem hL_cnt; revert hterm
      induction L with
      | nil => intro _; simp
      | cons ρ _ ih =>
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
      intro k hk; rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC₀.le
    have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    calc (L.length : ℝ)
        ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C₀ * Real.log (5 + (N : ℝ)) :=
            hcast.trans (Finset.sum_le_sum hterm_max)
      _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * (C₀ * Real.log (5 + (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N : ℝ) + 1) * C₀ * Real.log (5 + (N : ℝ)) := by rw [hcard]; push_cast; ring
  let M_b : ℝ := 288 * x * Real.sqrt x * Real.log x / T ^ 2
  have hM_nn : 0 ≤ M_b := by dsimp [M_b]; positivity
  have heach : ∀ ρ ∈ L.filter (fun ρ ↦ T - 2 < |ρ.im|),
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖ ≤ M_b := by
    intro ρ hρ
    have hmem := List.mem_filter.mp hρ
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hmem.1).1
    have hρ_gt : T - 2 < |ρ.im| := of_decide_eq_true hmem.2
    let g : ℝ → ℂ := fun t ↦
      smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
    have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
      intro t h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hρ_re,
        Complex.zero_re] at hre
      rw [hσ_eq] at hre; linarith
    have hg_cont : Continuous g :=
      (continuous_smoothedDiffKernel_vertical ha_pos hb_pos hσ_pos).div₀
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        hden_ne
    have hind_eq :
        (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0) =
          (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator g := by
      ext t
      have hmem' : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
        rw [Set.mem_Icc, abs_sub_comm, abs_le]
        exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
               fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · simp [ht, hmem'.mpr ht]
      · simp [ht, mt hmem'.mp ht]
    have hinter_int : IntervalIntegrable (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0)
        MeasureTheory.volume (-T) T := by
      rw [hind_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact hg_cont.integrableOn_Ioc.indicator measurableSet_Icc
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) (by linarith : -T ≤ T)
      (f := fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0)
    let C_pt : ℝ := 96 * x * Real.sqrt x * Real.log x / T ^ 2
    have hC_pt_nn : 0 ≤ C_pt := by dsimp [C_pt]; positivity
    have hpt_le : ∀ t : ℝ, ‖if |ρ.im - t| ≤ 9 / 8 then g t else 0‖ ≤
        (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt) t := by
      intro t
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · have ht_mem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
          have := abs_le.mp ht; exact ⟨by linarith, by linarith⟩
        simp [ht, ht_mem]
        have ht_ge : T / 2 ≤ |t| := by
          have htri : |ρ.im| ≤ |t| + |ρ.im - t| := by
            simpa [sub_eq_add_neg] using abs_add_le t (ρ.im - t)
          linarith
        have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht_ge; linarith
        have hK := norm_smoothedDiffKernel_div_im_sq ha1 hh0 hb_eq hbx hx hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_re0)
          (by simp) (by simpa using ht_ne)
        have hKim : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        rw [hKim] at hK
        have hden_ge : δ ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := by
          have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ).re = δ := by simp [hρ_re, hσ_eq, δ]
          calc δ = |δ| := (abs_of_pos hδ).symm
            _ = |(((σ : ℂ) + (t : ℂ) * Complex.I) - ρ).re| := by rw [hre]
            _ ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := Complex.abs_re_le_norm _
        have htsq : (T / 2) ^ 2 ≤ t ^ 2 := by
          have : (T / 2) ^ 2 ≤ |t| ^ 2 := by gcongr
          simpa [sq_abs] using this
        dsimp [g, C_pt]; rw [norm_div]
        calc ‖smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ /
              ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖
            ≤ (24 * x * Real.sqrt x / t ^ 2) / δ := by gcongr
          _ = 24 * x * Real.sqrt x * Real.log x / t ^ 2 := by dsimp [δ]; rw [div_inv_eq_mul]; ring
          _ ≤ 24 * x * Real.sqrt x * Real.log x / (T / 2) ^ 2 := by gcongr
          _ = 96 * x * Real.sqrt x * Real.log x / T ^ 2 := by ring
      · have ht_nmem : t ∉ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := fun h ↦
          ht (abs_le.mpr ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩)
        simp [ht, ht_nmem]
    have hint_ind : IntervalIntegrable
        ((Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt))
        MeasureTheory.volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact continuous_const.integrableOn_Ioc.indicator measurableSet_Icc
    have hmono := intervalIntegral.integral_mono (by linarith : -T ≤ T) hinter_int.norm hint_ind hpt_le
    have hind_val :
        ∫ t : ℝ in (-T)..T,
            (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt) t ≤ C_pt * (9 / 4) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_indicator measurableSet_Icc,
        MeasureTheory.setIntegral_const, smul_eq_mul]
      have hmeas : MeasureTheory.volume.real
          (Set.Ioc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)) ≤ 9 / 4 := by
        have hsub : Set.Ioc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ⊆
            Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := Set.inter_subset_right
        have hm := MeasureTheory.measureReal_mono hsub
          (measure_Icc_lt_top (μ := MeasureTheory.volume)).ne
        rw [Real.volume_real_Icc] at hm
        have hlen : max ((ρ.im + 9 / 8) - (ρ.im - 9 / 8)) 0 = 9 / 4 := by norm_num
        linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hmeas hC_pt_nn
    have h94 : C_pt * (9 / 4) ≤ M_b := by
      dsimp [C_pt, M_b]
      have hpos : 0 ≤ x * Real.sqrt x * Real.log x / T ^ 2 := by positivity
      calc 96 * x * Real.sqrt x * Real.log x / T ^ 2 * (9 / 4)
          = 216 * (x * Real.sqrt x * Real.log x / T ^ 2) := by ring
        _ ≤ 288 * (x * Real.sqrt x * Real.log x / T ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 288 * x * Real.sqrt x * Real.log x / T ^ 2 := by ring
    exact hnorm_le.trans (hmono.trans (hind_val.trans h94))
  set L_b := L.filter (fun ρ ↦ T - 2 < |ρ.im|)
  have hsum_b : (L_b.map (fun ρ ↦
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖)).sum ≤ (L_b.length : ℝ) * M_b := by
    clear hL_len hL_mem hL_cnt; revert heach
    induction L_b with
    | nil => intro _; simp
    | cons ρ _ ih =>
      intro heach
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      linarith [heach ρ (by simp), ih (fun r hr ↦ heach r (by simp [hr]))]
  have hlen_sub : (L_b.length : ℝ) ≤ (L.length : ℝ) := by
    exact_mod_cast List.Sublist.length_le List.filter_sublist
  exact hsum_b.trans (mul_le_mul_of_nonneg_right (hlen_sub.trans hL_len) hM_nn)

private lemma smoothed_diff_bound_of_rh
    (hRH : RiemannHypothesis)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hL : ∀ T : ℝ, 2 ≤ T →
      ∃ L : List ℂ,
        (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 2) ∧
        (∀ k : ℤ,
          ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
            C₀ * Real.log (5 + |(k : ℝ)|)) ∧
        (∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → -T ≤ t → t ≤ T →
          ‖-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I) +
              ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
                (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum‖ ≤
            C₁ * Real.log (5 + |t|)))
    {x a b : ℝ} (hx : 250000 ≤ x) (ha1 : 1 ≤ a)
    (hb_eq : b = a + Real.sqrt x * (Real.log x) ^ 2) (hbx : b ≤ 2 * x) :
    |(psiOne b - (b - 1) ^ 2 / 2) - (psiOne a - (a - 1) ^ 2 / 2)| ≤
      (65 * C₁ + 750000 * C₀) * (Real.sqrt x * (Real.log x) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 := by
  set h : ℝ := Real.sqrt x * (Real.log x) ^ 2
  have hlog_info := log_sq_lt_half_sqrt_of_ge_250k hx
  have hlog_gt : 4.8 < Real.log x := hlog_info.2
  have hlog_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hh0 : 0 ≤ h := by dsimp [h]; positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_lt : h < x / 2 := by
    have h1 := mul_lt_mul_of_pos_left hlog_info.1 hsqrt_pos
    rw [← mul_div_assoc, Real.mul_self_sqrt hx_pos.le] at h1
    exact h1
  set σ : ℝ := 1 / 2 + (Real.log x)⁻¹
  have hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹ := rfl
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hσ_lo : 1 / 2 < σ := by dsimp [σ]; have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog_pos; linarith
  have hσ_hi : σ ≤ 2 := by
    dsimp [σ]
    have : (Real.log x)⁻¹ ≤ 1 / 4 := by rw [inv_eq_one_div, div_le_iff₀ hlog_pos]; linarith
    linarith
  have hb1 : 1 ≤ b := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have htend_diff := (tendsto_intervalIntegral_smoothedPerron_of_rh hRH hb1 hσ_lo hσ_hi).sub
    (tendsto_intervalIntegral_smoothedPerron_of_rh hRH ha1 hσ_lo hσ_hi)
  have htend_norm := continuous_norm.continuousAt.tendsto.comp htend_diff
  have hlim_norm :
      ‖(((psiOne b - (b - 1) ^ 2 / 2 : ℝ) : ℂ) - ((psiOne a - (a - 1) ^ 2 / 2 : ℝ) : ℂ))‖ =
        |(psiOne b - (b - 1) ^ 2 / 2) - (psiOne a - (a - 1) ^ 2 / 2)| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hlim_norm] at htend_norm
  have hh1 : 1 ≤ h := by
    have h500 : 500 ≤ Real.sqrt x := by
      have : (500 : ℝ) ^ 2 ≤ x := by linarith
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt this
    dsimp [h]; nlinarith
  set X : ℝ := x / h
  have hX_ge : 2 ≤ X := by dsimp [X]; rw [le_div_iff₀ hh_pos]; linarith
  have hX_le_x : X ≤ x := div_le_self hx_pos.le hh1
  let B_tail : ℝ → ℝ := fun T ↦
    (1 / (2 * Real.pi)) *
      (((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
        (288 * x * Real.sqrt x * Real.log x / T ^ 2))
  let M_main : ℝ := (65 * C₁ + 750000 * C₀) * h * Real.sqrt x * (Real.log x) ^ 2
  have htend_tail : Filter.Tendsto (fun T : ℝ ↦ M_main + B_tail T) Filter.atTop (nhds M_main) := by
    have hB_tend : Filter.Tendsto B_tail Filter.atTop (nhds 0) := by
      have hB_nonneg : ∀ᶠ T : ℝ in Filter.atTop, 0 ≤ B_tail T := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
        dsimp [B_tail]
        have hnat : (0 : ℝ) ≤ ((Nat.ceil T + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hlog_nn : 0 ≤ Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
        positivity
      have hsqrt_tend : Filter.Tendsto (fun T : ℝ ↦ 1 / Real.sqrt T) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_atTop.mpr fun R ↦ ⟨R ^ 2, fun T hT ↦ by
            by_cases hR : R ≤ 0
            · exact hR.trans (Real.sqrt_nonneg T)
            · push Not at hR; exact Real.le_sqrt_of_sq_le hT⟩)
      set C_tail : ℝ := (1 / (2 * Real.pi)) * (16 * C₀ * (288 * x * Real.sqrt x * Real.log x))
      have h_upper : Filter.Tendsto (fun T : ℝ ↦ C_tail * (1 / Real.sqrt T)) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hsqrt_tend.const_mul C_tail
      refine squeeze_zero' hB_nonneg ?_ h_upper
      filter_upwards [Filter.eventually_ge_atTop (9 : ℝ)] with T hT
      have hceil_le : (Nat.ceil T : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have h2N1 : 2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1 ≤ 4 * T := by push_cast; linarith
      have hlog_N : Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) ≤ 4 * Real.sqrt T := by
        have h2 := Real.log_le_log (by positivity)
          (show 5 + ((Nat.ceil T + 2 : ℕ) : ℝ) ≤ 4 * T by push_cast; linarith)
        have hs_pos : 0 < Real.sqrt (4 * T) := Real.sqrt_pos.mpr (by linarith)
        have hsq : Real.sqrt (4 * T) ^ 2 = 4 * T := Real.sq_sqrt (by linarith)
        have h3 : Real.log (4 * T) ≤ 2 * Real.sqrt (4 * T) := by
          calc Real.log (4 * T) = Real.log (Real.sqrt (4 * T) ^ 2) := by rw [hsq]
            _ = 2 * Real.log (Real.sqrt (4 * T)) := by rw [Real.log_pow]; norm_num
            _ ≤ 2 * (Real.sqrt (4 * T) - 1) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
            _ ≤ 2 * Real.sqrt (4 * T) := by linarith
        have h4 : Real.sqrt (4 * T) = 2 * Real.sqrt T := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hprod :
          (2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) ≤
            16 * C₀ * T * Real.sqrt T := by
        have hnat : (0 : ℝ) ≤ ((Nat.ceil T + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hlog_nn : 0 ≤ Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
        calc (2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))
            ≤ (4 * T) * C₀ * (4 * Real.sqrt T) := by gcongr
          _ = 16 * C₀ * T * Real.sqrt T := by ring
      have hdiv_sqrt : T * Real.sqrt T / T ^ 2 = 1 / Real.sqrt T := by
        have hsqrt_T_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
        have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
        field_simp [hsqrt_T_pos.ne']; nlinarith [hsq]
      dsimp [B_tail, C_tail]
      calc (1 / (2 * Real.pi)) *
            (((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
              (288 * x * Real.sqrt x * Real.log x / T ^ 2))
          ≤ (1 / (2 * Real.pi)) *
              ((16 * C₀ * T * Real.sqrt T) * (288 * x * Real.sqrt x * Real.log x / T ^ 2)) := by gcongr
        _ = (1 / (2 * Real.pi)) *
              (16 * C₀ * (288 * x * Real.sqrt x * Real.log x)) * (T * Real.sqrt T / T ^ 2) := by ring
        _ = (1 / (2 * Real.pi)) *
              (16 * C₀ * (288 * x * Real.sqrt x * Real.log x)) * (1 / Real.sqrt T) := by rw [hdiv_sqrt]
    simpa [add_zero] using tendsto_const_nhds.add hB_tend
  refine le_of_tendsto_of_tendsto htend_norm htend_tail ?_
  filter_upwards [Filter.eventually_ge_atTop (max 9 X)] with T hT_max
  have hT9 : 9 ≤ T := le_trans (le_max_left _ _) hT_max
  have hT_ge_X : X ≤ T := le_trans (le_max_right _ _) hT_max
  obtain ⟨L, hL_mem, hL_cnt, hL_err⟩ := hL T (by linarith)
  have hcont_integrand : ∀ y : ℝ, 0 < y →
      Continuous (fun t : ℝ ↦ smoothedPerronIntegrand y ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    fun y hy ↦ (differentiableOn_smoothedPerronIntegrand_rightOfHalf_of_rh hRH hy).continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ ↦ by simpa using hσ_lo
  have hint_b : IntervalIntegrable
      (fun t : ℝ ↦ smoothedPerronIntegrand b ((σ : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (-T) T :=
    (hcont_integrand b hb_pos).intervalIntegrable (-T) T
  have hint_a : IntervalIntegrable
      (fun t : ℝ ↦ smoothedPerronIntegrand a ((σ : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (-T) T :=
    (hcont_integrand a ha_pos).intervalIntegrable (-T) T
  have hdiff_int_eq :
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ in (-T)..T, smoothedPerronIntegrand b ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ in (-T)..T, smoothedPerronIntegrand a ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    have hint_sub :
        (∫ t : ℝ in (-T)..T, smoothedPerronIntegrand b ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ in (-T)..T, smoothedPerronIntegrand a ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ in (-T)..T,
            (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              smoothedDiffKernel a b ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_sub hint_b hint_a]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      unfold smoothedPerronIntegrand smoothedDiffKernel
      ring
    rw [← mul_sub, hint_sub]
  dsimp only [Function.comp_apply]
  rw [hdiff_int_eq, norm_mul]
  have hnorm_pi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    have hcast : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm_pi]
  let K := smoothedDiffKernel a b
  let E : ℝ → ℂ := fun t ↦
    -logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I) +
      ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
        (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum
  let zterm : ℂ → ℝ → ℂ := fun ρ t ↦
    if |ρ.im - t| ≤ 9 / 8
    then K ((σ : ℂ) + (t : ℂ) * Complex.I) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
    else 0
  have hzterm_int : ∀ ρ ∈ L, IntervalIntegrable (zterm ρ) MeasureTheory.volume (-T) T := by
    intro ρ hρ
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
      intro t h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hρ_re,
        Complex.zero_re] at hre; linarith
    have hg_cont : Continuous (fun t : ℝ ↦
        K ((σ : ℂ) + (t : ℂ) * Complex.I) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)) :=
      (continuous_smoothedDiffKernel_vertical ha_pos hb_pos hσ_pos).div₀
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        hden_ne
    have hind_eq :
        zterm ρ = (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator
          (fun t : ℝ ↦ K ((σ : ℂ) + (t : ℂ) * Complex.I) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)) := by
      ext t
      have hmem' : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
        rw [Set.mem_Icc, abs_sub_comm, abs_le]
        exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
               fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      dsimp [zterm]
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · simp [ht, hmem'.mpr ht]
      · simp [ht, mt hmem'.mp ht]
    rw [hind_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hg_cont.integrableOn_Ioc.indicator measurableSet_Icc
  have hsum_int := intervalIntegrable_list_map L zterm (-T) T hzterm_int
  have hmain_int : IntervalIntegrable
      (fun t : ℝ ↦ (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        K ((σ : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume (-T) T := by
    have heq : (fun t : ℝ ↦ (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          K ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ smoothedPerronIntegrand b ((σ : ℂ) + (t : ℂ) * Complex.I) -
          smoothedPerronIntegrand a ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      ext t; unfold smoothedPerronIntegrand; dsimp [K, smoothedDiffKernel]; ring
    rw [heq]; exact hint_b.sub hint_a
  have hmul_sum_eq : ∀ t : ℝ,
      ((L.map (fun ρ ↦ if |ρ.im - t| ≤ 9 / 8 then (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹ else 0)).sum) *
          K ((σ : ℂ) + (t : ℂ) * Complex.I) =
        (L.map (fun ρ ↦ zterm ρ t)).sum := by
    intro t
    clear hL_mem hL_cnt hL_err hmain_int hsum_int hzterm_int E
    induction L with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]; rw [ih]; congr 1
      dsimp [zterm]; split_ifs <;> ring
  have hE_int : IntervalIntegrable
      (fun t : ℝ ↦ E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume (-T) T := by
    have heq : (fun t : ℝ ↦ E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            K ((σ : ℂ) + (t : ℂ) * Complex.I) + (L.map (fun ρ ↦ zterm ρ t)).sum := by
      ext t; dsimp [E]; rw [add_mul]; congr 1
      rw [list_filter_map_sum L (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
        (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹), hmul_sum_eq t]
    rw [heq]; exact hmain_int.add hsum_int
  have hsplit_main :
      (∫ t : ℝ in (-T)..T,
        (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          K ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ in (-T)..T, E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ in (-T)..T, (L.map (fun ρ ↦ zterm ρ t)).sum) := by
    rw [← intervalIntegral.integral_sub hE_int hsum_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hf := list_filter_map_sum L (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
      (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
    dsimp [E]; rw [add_mul, hf, hmul_sum_eq t, add_sub_cancel_right]
  have hnorm_split :
      ‖∫ t : ℝ in (-T)..T,
        (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖∫ t : ℝ in (-T)..T, E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
      (L.map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum := by
    rw [hsplit_main, intervalIntegral_list_map L zterm (-T) T hzterm_int]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_list_map_sum_le L _))
  have hp1 := part1_integral_bound ha1 hh1 hb_eq hbx hx hσ_eq hT_ge_X hX_ge hh_lt hC₁ hE_int
    (fun t ht1 ht2 ↦ hL_err σ t hσ_lo hσ_hi ht1 ht2)
  have hp2_split :
      (L.map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum ≤
        ((L.filter (fun ρ ↦ |ρ.im| ≤ T - 2)).map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum +
        ((L.filter (fun ρ ↦ T - 2 < |ρ.im|)).map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum := by
    let g_z : ℂ → ℝ := fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖
    have h1 := list_filter_map_sum L (fun ρ ↦ |ρ.im| ≤ T - 2) g_z
    have h2 := list_filter_map_sum L (fun ρ ↦ T - 2 < |ρ.im|) g_z
    change (L.map g_z).sum ≤ _
    rw [h1, h2]
    clear h1 h2 hL_mem hL_cnt hL_err hmain_int hE_int hsum_int hzterm_int hsplit_main hnorm_split hp1
      hmul_sum_eq E
    induction L with
    | nil => simp
    | cons ρ _ ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hcond : |ρ.im| ≤ T - 2
      · have hnot : ¬ T - 2 < |ρ.im| := not_lt.mpr hcond
        simp only [hcond, ↓reduceIte, hnot]
        linarith
      · have hgt : T - 2 < |ρ.im| := lt_of_not_ge hcond
        simp only [hcond, ↓reduceIte, hgt]
        linarith
  have hp2_int := interior_zero_sum_bound ha1 hh0 hb_eq hbx hx hσ_eq hX_ge hX_le_x (by linarith) hC₀
    hL_mem hL_cnt
  have hp2_bdry := boundary_zero_sum_bound ha1 hh0 hb_eq hbx hx hσ_eq hT9 hC₀ hL_mem hL_cnt
  have hinv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have htotal_main :
      (1 / (2 * Real.pi)) *
        (384 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 +
          4500000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2) ≤ M_main := by
    calc (1 / (2 * Real.pi)) *
          (384 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 +
            4500000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2)
        ≤ (1 / 6) *
            (384 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 +
              4500000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_pi (by positivity)
      _ = (64 * C₁ + 750000 * C₀) * h * Real.sqrt x * (Real.log x) ^ 2 := by ring
      _ ≤ M_main := by
          dsimp [M_main]
          have : 0 ≤ C₁ * h * Real.sqrt x * (Real.log x) ^ 2 := by positivity
          linarith
  dsimp [B_tail]
  have hsum_inner :
      ‖∫ t : ℝ in (-T)..T,
        (-logDeriv entireZeta ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (384 * C₁ * h * Real.sqrt x * (Real.log x) ^ 2 +
          4500000 * C₀ * h * Real.sqrt x * (Real.log x) ^ 2) +
        ((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
          (288 * x * Real.sqrt x * Real.log x / T ^ 2) := by
    linarith [hnorm_split, hp1, hp2_split, hp2_int, hp2_bdry]
  have hmul := mul_le_mul_of_nonneg_left hsum_inner (by positivity : 0 ≤ 1 / (2 * Real.pi))
  rw [mul_add] at hmul
  linarith [htotal_main]

/-- Unconditional prime-power transfer `0 ≤ ψ(x) - θ(x) ≤ 18 * √x` for all `x : ℝ`. -/
theorem psi_sub_theta_le_eighteen_sqrt (x : ℝ) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 18 * Real.sqrt x := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hconst : 3 * (Real.log 4 + 4) ≤ 18 := by linarith
  have h3 : Chebyshev.psi x - Chebyshev.theta x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by
    rcases le_total x 1 with h | h
    · rw [Chebyshev.theta_eq_zero_of_le_one h, Chebyshev.psi_eq_zero_of_le_one h, sub_self]
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    · have hbound (n : ℕ) (hn : 2 ≤ n) :
          Chebyshev.psi (x ^ (1 / (n : ℝ))) ≤ (Real.log 4 + 4) * Real.sqrt x := by
        grw [Chebyshev.psi_le_const_mul_self (by positivity), Real.sqrt_eq_rpow x]
        gcongr; norm_cast
      linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,
        hbound 2 (le_refl _), hbound 3 (by simp), hbound 5 (by simp)]
  exact h3.trans (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg x))

/-- Large-`x` (`x ≥ 250,000`) von Koch bound for `Chebyshev.psi` under `RiemannHypothesis`. -/
theorem exists_abs_psi_sub_self_le_ge_250k (hRH : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 250000 ≤ x →
      |Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hL⟩ := exists_criticalLine_zero_decomp_of_rh hRH
  set A : ℝ := 65 * C₁ + 750000 * C₀ + 2
  refine ⟨A, by positivity, fun x hx ↦ ?_⟩
  set h : ℝ := Real.sqrt x * (Real.log x) ^ 2
  have hlog_info := log_sq_lt_half_sqrt_of_ge_250k hx
  have hlog_gt : 4.8 < Real.log x := hlog_info.2
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_lt : h < x / 2 := by
    have h1 := mul_lt_mul_of_pos_left hlog_info.1 hsqrt_pos
    rw [← mul_div_assoc, Real.mul_self_sqrt hx_pos.le] at h1
    exact h1
  have hfwd_shift := smoothed_diff_bound_of_rh hRH hC₀ hC₁ hL
    (x := x) (a := x) (b := x + h) hx (by linarith) rfl (by linarith)
  have hbwd_shift := smoothed_diff_bound_of_rh hRH hC₀ hC₁ hL
    (x := x) (a := x - h) (b := x) hx (by linarith) (by ring) (by linarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ x by linarith)
  have hlog_sq_ge1 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
  have hh_le_mul : h ≤ h * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : 1 ≤ Real.sqrt x * (Real.log x) ^ 2 := by nlinarith
    calc h = h * 1 := by ring
      _ ≤ h * (Real.sqrt x * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left h1 hh_pos.le
      _ = h * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hfwd_abs :
      |(psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)| ≤
        (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 := by
    have hid : (psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2) =
        ((psiOne (x + h) - (x + h - 1) ^ 2 / 2) - (psiOne x - (x - 1) ^ 2 / 2)) - h := by ring
    rw [hid]
    have htri : |((psiOne (x + h) - (x + h - 1) ^ 2 / 2) - (psiOne x - (x - 1) ^ 2 / 2)) - h| ≤
        |(psiOne (x + h) - (x + h - 1) ^ 2 / 2) - (psiOne x - (x - 1) ^ 2 / 2)| + |h| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le ((psiOne (x + h) - (x + h - 1) ^ 2 / 2) - (psiOne x - (x - 1) ^ 2 / 2)) h
    rw [abs_of_pos hh_pos] at htri
    have hA_eq : (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 =
        (65 * C₁ + 750000 * C₀) * h * Real.sqrt x * (Real.log x) ^ 2 +
          h * Real.sqrt x * (Real.log x) ^ 2 := by dsimp [A]; ring
    rw [hA_eq]; linarith
  have hbwd_abs :
      |(psiOne x - x ^ 2 / 2) - (psiOne (x - h) - (x - h) ^ 2 / 2)| ≤
        (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 := by
    have hid : (psiOne x - x ^ 2 / 2) - (psiOne (x - h) - (x - h) ^ 2 / 2) =
        ((psiOne x - (x - 1) ^ 2 / 2) - (psiOne (x - h) - (x - h - 1) ^ 2 / 2)) - h := by ring
    rw [hid]
    have htri : |((psiOne x - (x - 1) ^ 2 / 2) - (psiOne (x - h) - (x - h - 1) ^ 2 / 2)) - h| ≤
        |(psiOne x - (x - 1) ^ 2 / 2) - (psiOne (x - h) - (x - h - 1) ^ 2 / 2)| + |h| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le ((psiOne x - (x - 1) ^ 2 / 2) - (psiOne (x - h) - (x - h - 1) ^ 2 / 2)) h
    rw [abs_of_pos hh_pos] at htri
    have hA_eq : (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 =
        (65 * C₁ + 750000 * C₀) * h * Real.sqrt x * (Real.log x) ^ 2 +
          h * Real.sqrt x * (Real.log x) ^ 2 := by dsimp [A]; ring
    rw [hA_eq]; linarith
  have hfwd_bound := (abs_le.mp hfwd_abs).2
  have hbwd_bound := (abs_le.mp hbwd_abs).1
  have hfwd := psi_le_psiOne_forward_diff x hh_pos
  have hbwd := psiOne_backward_diff_le_psi x hh_pos
  have hh_half : h / 2 ≤ Real.sqrt x * (Real.log x) ^ 2 := by dsimp [h]; linarith [hh_pos]
  have hA_split :
      Real.sqrt x * (Real.log x) ^ 2 + (A - 1) * Real.sqrt x * (Real.log x) ^ 2 =
        A * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have h_upper : Chebyshev.psi x - x ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : (psiOne (x + h) - psiOne x) / h - x =
        h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      field_simp [hh_pos.ne']; ring
    have h2 : ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        (A - 1) * Real.sqrt x * (Real.log x) ^ 2 := by
      rw [div_le_iff₀ hh_pos]
      refine hfwd_bound.trans_eq (by ring)
    linarith
  have h_lower : x - Chebyshev.psi x ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : x - (psiOne x - psiOne (x - h)) / h =
        h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      field_simp [hh_pos.ne']; ring
    have h2 : ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        (A - 1) * Real.sqrt x * (Real.log x) ^ 2 := by
      rw [div_le_iff₀ hh_pos]
      have hneg : (psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2) ≤
          (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 := by linarith
      exact hneg.trans_eq (by ring)
    linarith
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

private lemma quarter_le_log_sq_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    (1 / 4 : ℝ) ≤ (Real.log x) ^ 2 ∧ 1 ≤ Real.sqrt x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x := hlog2.trans (Real.log_le_log (by norm_num) hx)
  have hsqrt : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ x by linarith)
  exact ⟨by nlinarith, hsqrt⟩

/-- **von Koch's (1901) Prime Error Theorem for `Chebyshev.psi` (All `x ≥ 2`)**:
Under `RiemannHypothesis`, `|ψ(x) - x| ≤ C * √x * (log x)^2` for every real `x ≥ 2`. -/
theorem exists_abs_psi_sub_self_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨A, hA, hlarge⟩ := exists_abs_psi_sub_self_le_ge_250k hRH
  set C : ℝ := max A 7000000
  have hC : 0 < C := lt_of_lt_of_le hA (le_max_left _ _)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rcases le_or_gt 250000 x with hge | hlt
  · exact (hlarge x hge).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x)) (sq_nonneg _))
  · obtain ⟨hlog_sq, hsqrt_ge1⟩ := quarter_le_log_sq_of_two_le hx
    have hx_nn : 0 ≤ x := by linarith
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi_ub : Chebyshev.psi x ≤ 6 * x := by
      have h1 := Chebyshev.psi_le_const_mul_self hx_nn
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      nlinarith
    have habs_le : |Chebyshev.psi x - x| ≤ 1750000 := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hquarter : (1 / 4 : ℝ) ≤ Real.sqrt x * (Real.log x) ^ 2 := by
      calc (1 / 4 : ℝ) = 1 * (1 / 4) := by ring
        _ ≤ Real.sqrt x * (Real.log x) ^ 2 :=
            mul_le_mul hsqrt_ge1 hlog_sq (by norm_num) (by positivity)
    have hC_ge : (7000000 : ℝ) ≤ C := le_max_right _ _
    calc |Chebyshev.psi x - x| ≤ 1750000 := habs_le
      _ = 7000000 * (1 / 4) := by norm_num
      _ ≤ C * (Real.sqrt x * (Real.log x) ^ 2) :=
          mul_le_mul hC_ge hquarter (by norm_num) hC.le
      _ = C * Real.sqrt x * (Real.log x) ^ 2 := by ring

/-- **von Koch's (1901) Prime Error Theorem for `Chebyshev.psi` (`=O[Filter.atTop]` Form)**:
Under `RiemannHypothesis`, `ψ(x) - x = O(√x (log x)^2)` as `x → ∞`. -/
theorem isBigO_psi_sub_id (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[Filter.atTop]
      (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_psi_sub_self_le hRH
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg _)), ← mul_assoc]
  exact hbound x hx

/-- **von Koch's (1901) Prime Error Theorem for `Chebyshev.theta` (All `x ≥ 2`)**:
Under `RiemannHypothesis`, `|θ(x) - x| ≤ C * √x * (log x)^2` for every real `x ≥ 2`. -/
theorem exists_abs_theta_sub_self_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C₀, hC₀, hpsi⟩ := exists_abs_psi_sub_self_le hRH
  refine ⟨C₀ + 72, by positivity, fun x hx ↦ ?_⟩
  have h1 := abs_le.mp (hpsi x hx)
  have h2 := Chebyshev.theta_le_psi x
  have h3 := psi_sub_theta_le_eighteen_sqrt x
  obtain ⟨hlog_sq, _⟩ := quarter_le_log_sq_of_two_le hx
  have h18 : 18 * Real.sqrt x ≤ 72 * Real.sqrt x * (Real.log x) ^ 2 := by
    calc 18 * Real.sqrt x = (72 * Real.sqrt x) * (1 / 4) := by ring
      _ ≤ (72 * Real.sqrt x) * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = 72 * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hsplit : (C₀ + 72) * Real.sqrt x * (Real.log x) ^ 2 =
      C₀ * Real.sqrt x * (Real.log x) ^ 2 + 72 * Real.sqrt x * (Real.log x) ^ 2 := by ring
  rw [hsplit]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **von Koch's (1901) Prime Error Theorem for `Chebyshev.theta` (`=O[Filter.atTop]` Form)**:
Under `RiemannHypothesis`, `θ(x) - x = O(√x (log x)^2)` as `x → ∞`. -/
theorem isBigO_theta_sub_id (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[Filter.atTop]
      (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_theta_sub_self_le hRH
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg _)), ← mul_assoc]
  exact hbound x hx

end VonKoch
