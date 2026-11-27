import Andrica.FactorizedResonantGateway

/-!
# Task `T66` — Centered Bochner–Fejér `sinc²` Kernel Approximation & Trigonometric Zero-Sum Gateway (`Gateway 1F`)

Isolated Neon proof task (`Andrica/Tasks/T66_CenteredSincResonantKernel.lean`).
Read `Andrica/SecondDiffKernel.lean` (`secondDiffKernel_eq_iterated_integral`),
`Andrica/GuinandWeil.lean`, and `Andrica/FactorizedResonantGateway.lean` (`T62`) first!

Replaces the asymmetric Mellin difference quotient `fejerTentKernel p h (1/2 + t * I)` on the
resonant band by the **pure real trigonometric series with strictly nonnegative Bochner–Fejér weights**:
  `bochnerFejerTrigTerm p h t = 4 * (p + h)^(3/2) * (sin(h * t / (2 * (p + h))) / t)^2 * cos(t * log(p + h))`!

Proof blueprint for `T66.1` (`abs_fejerTentKernel_re_sub_bochnerFejerTrigTerm_le`):
1. By `secondDiffKernel_eq_iterated_integral` (`fejerTentKernel p h = secondDiffKernel p h`), for `t ≠ 0`,
   `fejerTentKernel p h (1/2 + t * I) = ∫ u in 0..h, ∫ v in 0..h, ((p + u + v : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I)`.
2. Let `y = p + h`. Show that the 1D integral
   `∫ u in (0 : ℝ)..h, Complex.exp (Complex.I * (t : ℂ) * (((u - h / 2) / y : ℝ) : ℂ))`
   equals `(2 * y * Real.sin (h * t / (2 * y)) / t : ℝ)` (using `HasDerivAt` of
   `u ↦ Complex.exp (Complex.I * t * ((u - h / 2) / y)) / (Complex.I * t / y)` and `Complex.exp_sub` / `Complex.sin_ofReal_re` or Euler's formula `exp(i θ) - exp(-i θ) = 2 * I * sin θ`), so the product double integral
   `∫ u in 0..h, ∫ v in 0..h, (y : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I) * Complex.exp (Complex.I * (t : ℂ) * (((u + v - h) / y : ℝ) : ℂ))`
   has `.re` equal to `bochnerFejerTrigTerm p h t`!
3. For `u, v ∈ [0, h]` and `h ≤ p / 4`, set `z = (u + v - h) / y`, so `|z| ≤ h / y ≤ 1 / 5 ≤ 1 / 2` and
   `p + u + v = y * (1 + z)`. Bound the integrand difference by factoring out `(y : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I)`
   (norm `y ^ (-1 / 2 : ℝ)`):
   `‖((1 + z : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + (t : ℂ) * I) - Complex.exp (Complex.I * (t : ℂ) * z)‖`
   `≤ |(1 + z) ^ (-1 / 2 : ℝ) - 1| + ‖Complex.exp (Complex.I * t * Real.log (1 + z)) - Complex.exp (Complex.I * t * z)‖`
   `≤ 2 * |z| + |t| * |Real.log (1 + z) - z| ≤ 2 * (h / y) + |t| * (h / y) ^ 2`!
   Integrate over `[0, h] × [0, h]` (measure `h ^ 2`) to get
   `2 * h ^ 3 / (p + h) ^ (3 / 2 : ℝ) + |t| * h ^ 4 / (p + h) ^ (5 / 2 : ℝ)`.

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Centered Bochner–Fejér `sinc²` trigonometric term at critical-line ordinate `t : ℝ`:
strictly nonnegative weight `4 * (p + h)^(3/2) * (sin(h * t / (2 * (p + h))) / t)^2 ≥ 0`
times pure logarithmic phase `cos(t * log(p + h))`. -/
noncomputable def bochnerFejerTrigTerm (p h t : ℝ) : ℝ :=
  if t = 0 then 0
  else
    4 * (p + h) ^ ((3 : ℝ) / 2) *
      (Real.sin (h * t / (2 * (p + h))) / t) ^ 2 *
      Real.cos (t * Real.log (p + h))

section Helpers

private lemma abs_one_add_rpow_neg_half_sub_one_le {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |(1 + z) ^ (-(1 / 2 : ℝ)) - 1| ≤ 2 * |z| := by
  have hz_bounds : -(1 / 2 : ℝ) ≤ z ∧ z ≤ 1 / 2 := abs_le.mp hz
  have h1z_ge : (1 / 2 : ℝ) ≤ 1 + z := by linarith
  have h1z_pos : 0 < 1 + z := by linarith
  set u : ℝ := (1 + z) ^ (-(1 / 2 : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos h1z_pos _
  have hu_sq : u ^ 2 = (1 + z)⁻¹ := by
    dsimp [u]
    rw [sq, ← Real.rpow_add h1z_pos]
    norm_num
    rw [Real.rpow_neg h1z_pos.le, Real.rpow_one]
  have hdiff : (u - 1) * (u + 1) = -z / (1 + z) := by
    calc (u - 1) * (u + 1) = u ^ 2 - 1 := by ring
      _ = (1 + z)⁻¹ - 1 := by rw [hu_sq]
      _ = -z / (1 + z) := by field_simp [h1z_pos.ne']; ring
  have habs : |u - 1| * (u + 1) = |z| / (1 + z) := by
    have hu1_pos : 0 < u + 1 := by linarith
    calc |u - 1| * (u + 1) = |u - 1| * |u + 1| := by rw [abs_of_pos hu1_pos]
      _ = |(u - 1) * (u + 1)| := (abs_mul _ _).symm
      _ = |-z / (1 + z)| := by rw [hdiff]
      _ = |z| / (1 + z) := by rw [abs_div, abs_neg, abs_of_pos h1z_pos]
  have hu1_ge : 1 ≤ u + 1 := by linarith
  calc |u - 1| ≤ |u - 1| * (u + 1) := le_mul_of_one_le_right (abs_nonneg _) hu1_ge
    _ = |z| / (1 + z) := habs
    _ ≤ |z| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg z) (by norm_num) h1z_ge
    _ = 2 * |z| := by ring

private lemma abs_log_one_add_sub_le_sq {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z) - z| ≤ z ^ 2 := by
  have hz_bounds : -(1 / 2 : ℝ) ≤ z ∧ z ≤ 1 / 2 := abs_le.mp hz
  have h1z_pos : 0 < 1 + z := by linarith
  have h_upper : Real.log (1 + z) ≤ z := by
    linarith [Real.log_le_sub_one_of_pos h1z_pos]
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  have hf_cont : ContinuousOn f (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.log ?_ ?_) continuousOn_id)
      (continuousOn_id.pow 2)
    · exact (continuous_const.add continuous_id).continuousOn
    · intro x hx
      have : -(1 / 2 : ℝ) ≤ x := hx.1
      linarith
  have hf_deriv : ∀ x : ℝ, -(1 / 2 : ℝ) < x → x < 1 / 2 →
      HasDerivAt f (x * (2 * x + 1) / (1 + x)) x := by
    intro x hx1 hx2
    have hx_pos : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + x)) x := by
      simpa using h1.log hx_pos.ne'
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    refine ((h2.sub (hasDerivAt_id x)).add h3).congr_deriv ?_
    field_simp [hx_pos.ne']
    ring
  have h_lower : z - z ^ 2 ≤ Real.log (1 + z) := by
    have hf_nonneg : 0 ≤ f z := by
      rcases le_total 0 z with hz0 | hz0
      · have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ x * (2 * x + 1) / (1 + x))
            (convex_Icc 0 (1 / 2))
            (hf_cont.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_ ?_
          · intro x hx
            rw [interior_Icc] at hx
            exact (hf_deriv x (by linarith [hx.1]) hx.2).hasDerivWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            have hx1 : 0 < x := hx.1
            have hx2 : 0 < 1 + x := by linarith
            positivity
        simpa [hf0] using hmono (by norm_num) ⟨hz0, hz_bounds.2⟩ hz0
      · have hanti : AntitoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ x * (2 * x + 1) / (1 + x))
            (convex_Icc (-(1 / 2 : ℝ)) 0)
            (hf_cont.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_ ?_
          · intro x hx
            rw [interior_Icc] at hx
            exact (hf_deriv x hx.1 (by linarith [hx.2])).hasDerivWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            have hx1 : -(1 / 2 : ℝ) < x := hx.1
            have hx2 : x < 0 := hx.2
            have hnum : x * (2 * x + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx2.le (by linarith)
            exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
        simpa [hf0] using hanti ⟨hz_bounds.1, hz0⟩ (by norm_num) hz0
    dsimp [f] at hf_nonneg
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg z]⟩

private lemma real_log_le_eight_rpow_one_eighth_t66 {p : ℝ} (hp : 0 < p) :
    Real.log p ≤ 8 * p ^ (1 / 8 : ℝ) := by
  have h1 : Real.log p = 8 * Real.log (p ^ (1 / 8 : ℝ)) := by
    rw [Real.log_rpow hp]; ring
  have h2 : Real.log (p ^ (1 / 8 : ℝ)) ≤ p ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp _)
  linarith

private lemma list_length_eq_sum_filter_int_t66 {α : Type*} [DecidableEq ℤ]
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

private lemma list_length_filter_le_of_imp_t66 {α : Type*} (L : List α) (P Q : α → Bool)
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

private lemma abs_list_map_re_sub_sum_le {α : Type*} (L : List α) (f : α → ℂ) (g : α → ℝ)
    {B : ℝ} (hfg : ∀ a ∈ L, |(f a).re - g a| ≤ B) :
    |((L.map f).sum).re - (L.map g).sum| ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hfg a (List.mem_cons_self ..)
    have ih' := ih fun x hx ↦ hfg x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, Complex.add_re, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have htri : |((f a).re + ((L.map f).sum).re) - (g a + (L.map g).sum)| ≤
        |(f a).re - g a| + |((L.map f).sum).re - (L.map g).sum| := by
      have heq : ((f a).re + ((L.map f).sum).re) - (g a + (L.map g).sum) =
          ((f a).re - g a) + (((L.map f).sum).re - (L.map g).sum) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith

end Helpers

/-- **T66.1 (Uniform Critical-Line `fejerTentKernel` to Bochner–Fejér `sinc²` Approximation)**:
For `16 ≤ p`, `0 < h ≤ p / 4`, and `t ≠ 0`, replacing `(fejerTentKernel p h (1/2 + t * I)).re` by
`bochnerFejerTrigTerm p h t` incurs error at most
`2 * h ^ 3 / (p + h) ^ (3 / 2) + |t| * h ^ 4 / (p + h) ^ (5 / 2)` (`O(1 + |t| / √p)` when `h ≍ √p`). -/
theorem abs_fejerTentKernel_re_sub_bochnerFejerTrigTerm_le
    {p h t : ℝ} (hp : 16 ≤ p) (hh0 : 0 < h) (hhp : h ≤ p / 4) (ht : t ≠ 0) :
    |(fejerTentKernel p h ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re -
        bochnerFejerTrigTerm p h t| ≤
      2 * h ^ 3 / (p + h) ^ ((3 : ℝ) / 2) +
        |t| * h ^ 4 / (p + h) ^ ((5 : ℝ) / 2) := by
  have hp_pos : 0 < p := by linarith
  let y : ℝ := p + h
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : (s - 1).re = -(1 / 2 : ℝ) := by simp [s]; norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    have := congr_arg Complex.im h0
    simp [s, ht] at this
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congr_arg Complex.im h0
    simp [s, ht] at this
  have hker_eq : fejerTentKernel p h s = secondDiffKernel p h s := rfl
  rw [hker_eq, secondDiffKernel_eq_iterated_integral hp_pos hh0.le hs0 hs1]
  let g₁ : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (t : ℂ) * (((u - h / 2) / y : ℝ) : ℂ))
  let θ : ℝ := h * t / (2 * y)
  let I₁ : ℂ := ((2 * y * Real.sin θ / t : ℝ) : ℂ)
  have hg₁_int_eq : (∫ u : ℝ in (0 : ℝ)..h, g₁ u) = I₁ := by
    let c : ℂ := Complex.I * (t : ℂ) / (y : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)) hy_ne
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun u : ℝ ↦ g₁ u / c) (g₁ u) u := by
      intro u _
      have harg : (fun u : ℝ ↦ Complex.I * (t : ℂ) * (((u - h / 2) / y : ℝ) : ℂ)) =
          fun u : ℝ ↦ c * ((u : ℂ) - ((h / 2 : ℝ) : ℂ)) := by
        ext v
        dsimp [c]
        push_cast
        ring
      have hlin : HasDerivAt (fun u : ℝ ↦ c * ((u : ℂ) - ((h / 2 : ℝ) : ℂ))) c u := by
        have h_ofReal : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) u :=
          (hasDerivAt_id u).ofReal_comp
        simpa using (h_ofReal.sub_const ((h / 2 : ℝ) : ℂ)).const_mul c
      have hexp : HasDerivAt g₁ (g₁ u * c) u := by
        have heq_fn : g₁ = fun u : ℝ ↦ Complex.exp (c * ((u : ℂ) - ((h / 2 : ℝ) : ℂ))) := by
          ext v
          dsimp [g₁]
          congr 1
          dsimp [c]
          push_cast
          ring
        rw [heq_fn]
        exact hlin.cexp
      simpa [mul_div_cancel_right₀ _ hc_ne] using hexp.div_const c
    have hg₁_cont : Continuous g₁ := by
      dsimp [g₁]
      refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact (continuous_id.sub continuous_const).div_const y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg₁_cont.intervalIntegrable 0 h)]
    have hg₁_h : g₁ h = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      dsimp [g₁, θ]
      have harg : Complex.I * (t : ℂ) * (((h - h / 2) / y : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
        dsimp [θ]; push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I]
    have hg₁_0 : g₁ 0 = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      dsimp [g₁, θ]
      have harg : Complex.I * (t : ℂ) * (((0 - h / 2) / y : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
        dsimp [θ]; push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [← sub_div, hg₁_h, hg₁_0]
    dsimp [c, I₁]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Complex.I_ne_zero, ht, hy_pos.ne']
    ring
  let f₁ : ℝ → ℝ → ℂ := fun u v ↦ ((p + u + v : ℝ) : ℂ) ^ (s - 1)
  let f₂ : ℝ → ℝ → ℂ := fun u v ↦ (y : ℂ) ^ (s - 1) * (g₁ u * g₁ v)
  have hf₂_eq :
      (∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, f₂ u v) =
        (y : ℂ) ^ (s - 1) * (I₁ * I₁) := by
    have hinner : ∀ u : ℝ,
        (∫ v : ℝ in (0 : ℝ)..h, f₂ u v) = (y : ℂ) ^ (s - 1) * (g₁ u * I₁) := by
      intro u
      have heq : (fun v : ℝ ↦ f₂ u v) = fun v : ℝ ↦ ((y : ℂ) ^ (s - 1) * g₁ u) * g₁ v := by
        ext v; dsimp [f₂]; ring
      rw [heq, intervalIntegral.integral_const_mul, hg₁_int_eq]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hg₁_int_eq]
  have hf₂_re :
      (∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, f₂ u v).re =
        bochnerFejerTrigTerm p h t := by
    rw [hf₂_eq]
    have hy_cpow : (y : ℂ) ^ (s - 1) =
        ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (((t * Real.log y : ℝ) : ℂ) * Complex.I) := by
      have hs_split : s - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((t : ℂ) * Complex.I) := by
        dsimp [s]; push_cast; ring
      rw [hs_split, Complex.cpow_add _ _ hy_ne, ← Complex.ofReal_cpow hy_pos.le]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hy_ne, ← Complex.ofReal_log hy_pos.le]
      congr 1
      push_cast; ring
    have hI_sq : I₁ * I₁ = ((4 * y ^ 2 * (Real.sin θ / t) ^ 2 : ℝ) : ℂ) := by
      dsimp [I₁]
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    rw [hy_cpow, hI_sq]
    have hcomb :
        (((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (((t * Real.log y : ℝ) : ℂ) * Complex.I)) *
            ((4 * y ^ 2 * (Real.sin θ / t) ^ 2 : ℝ) : ℂ) =
          ((y ^ (-(1 / 2 : ℝ)) * (4 * y ^ 2 * (Real.sin θ / t) ^ 2) : ℝ) : ℂ) *
            Complex.exp (((t * Real.log y : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul (y ^ (-(1 / 2 : ℝ)))]
      ring
    rw [hcomb, Complex.exp_ofReal_mul_I]
    have hre :
        (((y ^ (-(1 / 2 : ℝ)) * (4 * y ^ 2 * (Real.sin θ / t) ^ 2) : ℝ) : ℂ) *
            ((Real.cos (t * Real.log y) : ℂ) + (Real.sin (t * Real.log y) : ℂ) * Complex.I)).re =
          y ^ (-(1 / 2 : ℝ)) * (4 * y ^ 2 * (Real.sin θ / t) ^ 2) * Real.cos (t * Real.log y) := by
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre]
    have hy_pow : y ^ (-(1 / 2 : ℝ)) * y ^ 2 = y ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy_pos]
      norm_num
    unfold bochnerFejerTrigTerm
    simp only [ht, ↓reduceIte]
    dsimp [y, θ] at hy_pow ⊢
    calc y ^ (-(1 / 2 : ℝ)) * (4 * y ^ 2 * (Real.sin θ / t) ^ 2) * Real.cos (t * Real.log y)
        = 4 * (y ^ (-(1 / 2 : ℝ)) * y ^ 2) * (Real.sin θ / t) ^ 2 * Real.cos (t * Real.log y) := by
          ring
      _ = 4 * (p + h) ^ ((3 : ℝ) / 2) * (Real.sin (h * t / (2 * (p + h))) / t) ^ 2 *
            Real.cos (t * Real.log (p + h)) := by
          rw [hy_pow]
  rw [← hf₂_re]
  have hf₁_outer_int :
      IntervalIntegrable (fun u : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..h, f₁ u v) MeasureTheory.volume 0 h := by
    have heq_on : Set.EqOn (fun u : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..h, f₁ u v)
        (fun u : ℝ ↦ (((p + u + h : ℝ) : ℂ) ^ s - ((p + u : ℝ) : ℂ) ^ s) / s) (Set.uIcc 0 h) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le hh0.le] at hu
      have hxu : 0 < p + u := by linarith [hu.1]
      have hshift :
          (∫ v : ℝ in (0 : ℝ)..h, f₁ u v) = ∫ w : ℝ in (p + u)..(p + u + h), (w : ℂ) ^ (s - 1) := by
        have hcomp := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h)
          (fun w : ℝ ↦ (w : ℂ) ^ (s - 1)) (p + u)
        simpa [f₁, add_assoc] using hcomp
      rw [hshift, div_cpow_add_sub_cpow_eq_integral hxu hh0.le hs0]
    have hcont : ContinuousOn
        (fun u : ℝ ↦ (((p + u + h : ℝ) : ℂ) ^ s - ((p + u : ℝ) : ℂ) ^ s) / s) (Set.uIcc 0 h) := by
      refine (ContinuousOn.sub ?_ ?_).div_const s
      · refine ContinuousOn.cpow_const ?_ ?_
        · exact (Complex.continuous_ofReal.comp
            ((continuous_const.add continuous_id).add continuous_const)).continuousOn
        · intro u hu
          rw [Set.uIcc_of_le hh0.le] at hu
          exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hu.1])
      · refine ContinuousOn.cpow_const ?_ ?_
        · exact (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
        · intro u hu
          rw [Set.uIcc_of_le hh0.le] at hu
          exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hu.1])
    exact hcont.intervalIntegrable.congr fun u hu ↦ by
      rw [Set.uIoc_of_le hh0.le] at hu
      exact (heq_on (by rw [Set.uIcc_of_le hh0.le]; exact Set.Ioc_subset_Icc_self hu)).symm
  have hf₂_outer_int :
      IntervalIntegrable (fun u : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..h, f₂ u v) MeasureTheory.volume 0 h := by
    have hinner : (fun u : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..h, f₂ u v) =
        fun u : ℝ ↦ (y : ℂ) ^ (s - 1) * (g₁ u * I₁) := by
      ext u
      have heq : (fun v : ℝ ↦ f₂ u v) = fun v : ℝ ↦ ((y : ℂ) ^ (s - 1) * g₁ u) * g₁ v := by
        ext v; dsimp [f₂]; ring
      rw [heq, intervalIntegral.integral_const_mul, hg₁_int_eq]
      ring
    rw [hinner]
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul ((Complex.continuous_exp.comp ?_).mul continuous_const)
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_id.sub continuous_const).div_const y))
  have hsub_outer :
      (∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, f₁ u v) -
          (∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, f₂ u v) =
        ∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, (f₁ u v - f₂ u v) := by
    rw [← intervalIntegral.integral_sub hf₁_outer_int hf₂_outer_int]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hh0.le] at hu
    have hf₁_in : IntervalIntegrable (fun v : ℝ ↦ f₁ u v) MeasureTheory.volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hh0.le]
      refine ContinuousOn.cpow_const ?_ ?_
      · exact (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
      · intro v hv
        exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hu.1, hv.1])
    have hf₂_in : IntervalIntegrable (fun v : ℝ ↦ f₂ u v) MeasureTheory.volume 0 h := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp ?_))
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_id.sub continuous_const).div_const y))
    exact (intervalIntegral.integral_sub hf₁_in hf₂_in).symm
  have hre_le :
      |(∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, f₁ u v).re -
          (∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, f₂ u v).re| ≤
        ‖∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, (f₁ u v - f₂ u v)‖ := by
    rw [← Complex.sub_re, hsub_outer]
    exact Complex.abs_re_le_norm _
  refine hre_le.trans ?_
  have hpt_norm : ∀ u ∈ Set.uIcc (0 : ℝ) h, ∀ v ∈ Set.uIcc (0 : ℝ) h,
      ‖f₁ u v - f₂ u v‖ ≤
        2 * h / (p + h) ^ ((3 : ℝ) / 2) + |t| * h ^ 2 / (p + h) ^ ((5 : ℝ) / 2) := by
    intro u hu v hv
    rw [Set.uIcc_of_le hh0.le] at hu hv
    let z : ℝ := (u + v - h) / y
    have hz_abs : |z| ≤ h / y := by
      dsimp [z]
      rw [abs_div, abs_of_pos hy_pos]
      refine div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩)
        hy_pos.le
    have hhy_le : h / y ≤ 1 / 2 := by
      have hy_ge_5h : 5 * h ≤ y := by dsimp [y]; linarith
      rw [div_le_iff₀ hy_pos]
      linarith
    have hz_half : |z| ≤ 1 / 2 := hz_abs.trans hhy_le
    have h1z_pos : 0 < 1 + z := by linarith [(abs_le.mp hz_half).1]
    have hpuv_eq : p + u + v = y * (1 + z) := by
      dsimp [y, z]
      field_simp [hy_pos.ne']
      ring
    have hf₁_eq : f₁ u v = (y : ℂ) ^ (s - 1) * ((1 + z : ℝ) : ℂ) ^ (s - 1) := by
      dsimp [f₁]
      rw [hpuv_eq, Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hy_pos.le h1z_pos.le (s - 1)
    have hf₂_eq_pt : f₂ u v = (y : ℂ) ^ (s - 1) * Complex.exp (((t * z : ℝ) : ℂ) * Complex.I) := by
      dsimp [f₂, g₁]
      have hg_mul :
          Complex.exp (Complex.I * (t : ℂ) * (((u - h / 2) / y : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (((v - h / 2) / y : ℝ) : ℂ)) =
            Complex.exp (((t * z : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp [z]
        push_cast
        ring
      rw [hg_mul]
    rw [hf₁_eq, hf₂_eq_pt, ← mul_sub, norm_mul]
    have hy_norm : ‖(y : ℂ) ^ (s - 1)‖ = y ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hs_re]
    have h1z_cpow : ((1 + z : ℝ) : ℂ) ^ (s - 1) =
        (((1 + z) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((t * Real.log (1 + z) : ℝ) : ℂ) * Complex.I) := by
      have hs_split : s - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((t : ℂ) * Complex.I) := by
        dsimp [s]; push_cast; ring
      have h1z_ne : ((1 + z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1z_pos.ne'
      rw [hs_split, Complex.cpow_add _ _ h1z_ne, ← Complex.ofReal_cpow h1z_pos.le]
      congr 1
      rw [Complex.cpow_def_of_ne_zero h1z_ne, ← Complex.ofReal_log h1z_pos.le]
      congr 1
      push_cast; ring
    let E₁ : ℂ := Complex.exp (((t * Real.log (1 + z) : ℝ) : ℂ) * Complex.I)
    let E₂ : ℂ := Complex.exp (((t * z : ℝ) : ℂ) * Complex.I)
    have hE₁_norm : ‖E₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hE₂_norm : ‖E₂‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hdiff_split :
        ((1 + z : ℝ) : ℂ) ^ (s - 1) - E₂ =
          ((((1 + z) ^ (-(1 / 2 : ℝ)) - 1 : ℝ) : ℂ) * E₁) + (E₁ - E₂) := by
      rw [h1z_cpow]
      change (((1 + z) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E₁ - E₂ =
        ((((1 + z) ^ (-(1 / 2 : ℝ)) - 1 : ℝ) : ℂ) * E₁) + (E₁ - E₂)
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hE_diff : ‖E₁ - E₂‖ ≤ |t| * z ^ 2 := by
      have hfac : E₁ - E₂ = E₂ * (Complex.exp (Complex.I * ((t * (Real.log (1 + z) - z) : ℝ) : ℂ)) - 1) := by
        dsimp [E₁, E₂]
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hfac, norm_mul, hE₂_norm, one_mul]
      calc ‖Complex.exp (Complex.I * ((t * (Real.log (1 + z) - z) : ℝ) : ℂ)) - 1‖
          ≤ ‖t * (Real.log (1 + z) - z)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = |t| * |Real.log (1 + z) - z| := by rw [Real.norm_eq_abs, abs_mul]
        _ ≤ |t| * z ^ 2 := mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le_sq hz_half) (abs_nonneg t)
    have hbracket :
        ‖((1 + z : ℝ) : ℂ) ^ (s - 1) - E₂‖ ≤ 2 * (h / y) + |t| * (h / y) ^ 2 := by
      have hz_sq : z ^ 2 ≤ (h / y) ^ 2 := by
        calc z ^ 2 = |z| ^ 2 := (sq_abs z).symm
          _ ≤ (h / y) ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hz_abs 2
      calc ‖((1 + z : ℝ) : ℂ) ^ (s - 1) - E₂‖
          ≤ ‖((((1 + z) ^ (-(1 / 2 : ℝ)) - 1 : ℝ) : ℂ) * E₁)‖ + ‖E₁ - E₂‖ := by
            rw [hdiff_split]; exact norm_add_le _ _
        _ = |(1 + z) ^ (-(1 / 2 : ℝ)) - 1| * 1 + ‖E₁ - E₂‖ := by
            rw [norm_mul, hE₁_norm, Complex.norm_real, Real.norm_eq_abs]
        _ = |(1 + z) ^ (-(1 / 2 : ℝ)) - 1| + ‖E₁ - E₂‖ := by ring
        _ ≤ 2 * |z| + |t| * z ^ 2 := add_le_add (abs_one_add_rpow_neg_half_sub_one_le hz_half) hE_diff
        _ ≤ 2 * (h / y) + |t| * (h / y) ^ 2 := by gcongr
    have hy32 : y ^ (-(1 / 2 : ℝ)) * y⁻¹ = (y ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_add hy_pos, ← Real.rpow_neg hy_pos.le]
      congr 1; norm_num
    have hy52 : y ^ (-(1 / 2 : ℝ)) * (y ^ 2)⁻¹ = (y ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le, ← Real.rpow_add hy_pos,
        ← Real.rpow_neg hy_pos.le]
      congr 1; norm_num
    calc ‖(y : ℂ) ^ (s - 1)‖ * ‖((1 + z : ℝ) : ℂ) ^ (s - 1) - E₂‖
        ≤ y ^ (-(1 / 2 : ℝ)) * (2 * (h / y) + |t| * (h / y) ^ 2) := by
          rw [hy_norm]
          exact mul_le_mul_of_nonneg_left hbracket (Real.rpow_nonneg hy_pos.le _)
      _ = 2 * h * (y ^ (-(1 / 2 : ℝ)) * y⁻¹) + |t| * h ^ 2 * (y ^ (-(1 / 2 : ℝ)) * (y ^ 2)⁻¹) := by
          ring
      _ = 2 * h / (p + h) ^ ((3 : ℝ) / 2) + |t| * h ^ 2 / (p + h) ^ ((5 : ℝ) / 2) := by
          rw [hy32, hy52]
          simp only [← div_eq_mul_inv]
          dsimp [y]
  have houter_bnd : ∀ u ∈ Set.uIoc (0 : ℝ) h,
      ‖∫ v : ℝ in (0 : ℝ)..h, (f₁ u v - f₂ u v)‖ ≤
        (2 * h / (p + h) ^ ((3 : ℝ) / 2) + |t| * h ^ 2 / (p + h) ^ ((5 : ℝ) / 2)) * h := by
    intro u hu
    rw [Set.uIoc_of_le hh0.le] at hu
    have hu' : u ∈ Set.uIcc (0 : ℝ) h := by
      rw [Set.uIcc_of_le hh0.le]
      exact Set.Ioc_subset_Icc_self hu
    have hle :
        ‖∫ v : ℝ in (0 : ℝ)..h, (f₁ u v - f₂ u v)‖ ≤
          (2 * h / (p + h) ^ ((3 : ℝ) / 2) + |t| * h ^ 2 / (p + h) ^ ((5 : ℝ) / 2)) * |h - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_
      rw [Set.uIoc_of_le hh0.le] at hv
      exact hpt_norm u hu' v (by rw [Set.uIcc_of_le hh0.le]; exact Set.Ioc_subset_Icc_self hv)
    simpa [abs_of_pos hh0] using hle
  have hfinal := intervalIntegral.norm_integral_le_of_norm_le_const houter_bnd
  rw [sub_zero, abs_of_pos hh0] at hfinal
  refine hfinal.trans_eq ?_
  ring

/-- **T66.2 (Endgame Gateway 1F — Pure Nonnegative-Weight Bochner–Fejér Trigonometric Zero-Sum Gateway Under `RiemannHypothesis`)**:
Combines `exists_factorized_resonant_gateway_of_rh` (`T62.2`) with `T66.1` and the `C₀ * log(5 + |k|)`
unit-bucket zero count (`O(C₀ * A^2 * √p * (log p)^3) ≤ p / 8` approximation error across `L_res`),
reducing `AndricaAt n` (`n ≥ N₀`) to `∑ ρ ∈ L_res, bochnerFejerTrigTerm p h ρ.im ≤ (3 / 8) * p`! -/
theorem exists_bochner_fejer_trig_gateway_of_rh (hRH : RiemannHypothesis) :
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
          ((L_full.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ bochnerFejerTrigTerm p h ρ.im)).sum ≤ (3 / 8 : ℝ) * p) →
        AndricaAt n := by
  classical
  obtain ⟨C₀, A, N₀₁, hC₀, hA, hGW⟩ := exists_factorized_resonant_gateway_of_rh hRH
  let N₀ : ℕ := max N₀₁ (max 1000000 (max (Nat.ceil (6 + A)) (Nat.ceil ((1179648 * C₀ * A ^ 2) ^ 8))))
  refine ⟨C₀, A, N₀, hC₀, hA, fun n hn hTrig ↦ ?_⟩
  refine hGW n ((le_max_left _ _).trans hn) fun T' L_full G hT_lo hT_hi hL_full hL_cnt hG_diff hG_nz hProd ↦ ?_
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  set L_res : List ℂ := L_full.filter (fun ρ ↦
    Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧ |ρ.im| ≤ A * Real.sqrt p * Real.log p)
  have hn_le_p : n ≤ nthPrime n :=
    Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)
  have hp_1M : (1000000 : ℝ) ≤ p := by
    dsimp [p]
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (hn.trans hn_le_p)
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt p := by linarith
  have hsqrt_le_p : Real.sqrt p ≤ p := by
    nlinarith [Real.sq_sqrt hp_pos.le]
  have hlogp_gt2 : 2 < Real.log p := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ p := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log p := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogp_pos : 0 < Real.log p := by linarith
  have hlogp_le_p : Real.log p ≤ p := by
    linarith [Real.log_le_sub_one_of_pos hp_pos]
  have hh0 : 0 < h := by dsimp [h]; linarith
  have hh_le_2sqrt : h ≤ 2 * Real.sqrt p := by dsimp [h]; linarith
  have hhp : h ≤ p / 4 := by
    have : 2 * Real.sqrt p ≤ p / 4 := by
      have : 8 ≤ Real.sqrt p := by linarith
      nlinarith [Real.sq_sqrt hp_pos.le]
    linarith
  have hp_ge_6A : 6 + A ≤ p := by
    have hN : (Nat.ceil (6 + A) : ℝ) ≤ p := by
      dsimp [p]
      exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (hn.trans hn_le_p)
    exact (Nat.le_ceil _).trans hN
  have hTrig' : (L_res.map (fun ρ ↦ bochnerFejerTrigTerm p h ρ.im)).sum ≤ (3 / 8 : ℝ) * p :=
    hTrig T' L_full G hT_lo hT_hi hL_full hL_cnt hG_diff hG_nz hProd
  have hpt_err : ∀ ρ ∈ L_res,
      |(fejerTentKernel p h ρ).re - bochnerFejerTrigTerm p h ρ.im| ≤ 32 * A * Real.log p := by
    intro ρ hρ
    have hmem := List.mem_filter.mp hρ
    have hρ_full : ρ ∈ L_full := hmem.1
    have hband : Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧ |ρ.im| ≤ A * Real.sqrt p * Real.log p :=
      of_decide_eq_true hmem.2
    have hre : ρ.re = 1 / 2 := (hL_full ρ hρ_full).1
    have him_ne : ρ.im ≠ 0 := by
      have hlo_pos : 0 < Real.sqrt p / (A * Real.log p) := by positivity
      intro h0
      rw [h0, abs_zero] at hband
      linarith
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I :=
      Complex.ext (by simp [hre]) (by simp)
    have hT66 := abs_fejerTentKernel_re_sub_bochnerFejerTrigTerm_le (by linarith) hh0 hhp him_ne
    rw [← hρ_eq] at hT66
    have hy_ge : p ≤ p + h := by linarith
    have hp32_eq : p ^ ((3 : ℝ) / 2) = p * Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    have hp52_eq : p ^ ((5 : ℝ) / 2) = p ^ 2 * Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p 2, ← Real.rpow_add hp_pos]
      norm_num
    have h3_le : h ^ 3 ≤ 8 * p ^ ((3 : ℝ) / 2) := by
      calc h ^ 3 ≤ (2 * Real.sqrt p) ^ 3 := pow_le_pow_left₀ hh0.le hh_le_2sqrt 3
        _ = 8 * (Real.sqrt p ^ 2 * Real.sqrt p) := by ring
        _ = 8 * (p * Real.sqrt p) := by rw [Real.sq_sqrt hp_pos.le]
        _ = 8 * p ^ ((3 : ℝ) / 2) := by rw [hp32_eq]
    have h4_le : h ^ 4 ≤ 16 * p ^ 2 := by
      calc h ^ 4 ≤ (2 * Real.sqrt p) ^ 4 := pow_le_pow_left₀ hh0.le hh_le_2sqrt 4
        _ = 16 * (Real.sqrt p ^ 2) ^ 2 := by ring
        _ = 16 * p ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
    have hterm1 : 2 * h ^ 3 / (p + h) ^ ((3 : ℝ) / 2) ≤ 16 := by
      have hy32 : p ^ ((3 : ℝ) / 2) ≤ (p + h) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hp_pos.le hy_ge (by norm_num)
      calc 2 * h ^ 3 / (p + h) ^ ((3 : ℝ) / 2)
          ≤ 2 * (8 * p ^ ((3 : ℝ) / 2)) / p ^ ((3 : ℝ) / 2) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hy32
        _ = 16 := by field_simp [(Real.rpow_pos_of_pos hp_pos _).ne']; ring
    have hterm2 : |ρ.im| * h ^ 4 / (p + h) ^ ((5 : ℝ) / 2) ≤ 16 * A * Real.log p := by
      have hy52 : p ^ ((5 : ℝ) / 2) ≤ (p + h) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow hp_pos.le hy_ge (by norm_num)
      calc |ρ.im| * h ^ 4 / (p + h) ^ ((5 : ℝ) / 2)
          ≤ (A * Real.sqrt p * Real.log p) * (16 * p ^ 2) / (p ^ 2 * Real.sqrt p) := by
            rw [← hp52_eq]
            exact div_le_div₀ (by positivity) (mul_le_mul hband.2 h4_le (by positivity) (by positivity))
              (by positivity) hy52
        _ = 16 * A * Real.log p := by field_simp [hp_pos.ne', hsqrt_pos.ne']
    have h16_le : 16 ≤ 16 * A * Real.log p := by
      have : 4 ≤ A * Real.log p := by nlinarith
      linarith
    linarith
  let U : ℝ := A * Real.sqrt p * Real.log p
  have hU_ge : 4000 ≤ U := by
    dsimp [U]
    have : 2000 ≤ Real.sqrt p * Real.log p := by nlinarith
    nlinarith
  let K : ℤ := ⌈U⌉
  have hK_ge : U ≤ (K : ℝ) := Int.le_ceil U
  have hK_lt : (K : ℝ) < U + 1 := Int.ceil_lt_add_one U
  have hK_nonneg : 0 ≤ K := by
    exact_mod_cast (by linarith : (0 : ℝ) ≤ K)
  have hL_res_len : (L_res.length : ℝ) ≤ 9 * C₀ * A * Real.sqrt p * (Real.log p) ^ 2 := by
    let S : Finset ℤ := Finset.Icc (-K) K
    have hkey : ∀ ρ ∈ L_res, ⌊ρ.im⌋ ∈ S := by
      intro ρ hρ
      have hband := of_decide_eq_true (List.mem_filter.mp hρ).2
      have him_abs : |ρ.im| ≤ (K : ℝ) := hband.2.trans hK_ge
      have him_bounds := abs_le.mp him_abs
      have hlo : -K ≤ ⌊ρ.im⌋ := Int.le_floor.mpr (by push_cast; exact him_bounds.1)
      have hhi : ⌊ρ.im⌋ ≤ K := by
        have : (⌊ρ.im⌋ : ℝ) ≤ (K : ℝ) := (Int.floor_le ρ.im).trans him_bounds.2
        exact_mod_cast this
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    have hlen_eq : L_res.length =
        ∑ k ∈ S, (L_res.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length :=
      list_length_eq_sum_filter_int_t66 L_res S (fun ρ ↦ ⌊ρ.im⌋) hkey
    have hbucket : ∀ k ∈ S,
        ((L_res.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) ≤
          3 * C₀ * Real.log p := by
      intro k hk
      have hsub1 :
          (L_res.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length ≤
            (L_res.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length := by
        refine list_length_filter_le_of_imp_t66 L_res _ _ fun ρ _ hfl ↦ ?_
        have hfl' : ⌊ρ.im⌋ = k := of_decide_eq_true hfl
        rw [← hfl']
        exact decide_eq_true ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      have hsub2 :
          (L_res.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length ≤
            (L_full.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length :=
        (List.Sublist.filter _ List.filter_sublist).length_le
      have hcnt_k :
          ((L_res.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) ≤
            C₀ * Real.log (5 + |(k : ℝ)|) := by
        have hnat : ((L_res.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) ≤
            ((L_full.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) := by
          exact_mod_cast (hsub1.trans hsub2)
        exact hnat.trans (hL_cnt k)
      have hk_bounds := Finset.mem_Icc.mp hk
      have hk_abs : |(k : ℝ)| ≤ (K : ℝ) := by
        exact abs_le.mpr ⟨by exact_mod_cast hk_bounds.1, by exact_mod_cast hk_bounds.2⟩
      have h5k_le : 5 + |(k : ℝ)| ≤ p ^ 3 := by
        have hU_le : U ≤ A * p ^ 2 := by
          dsimp [U]
          calc A * Real.sqrt p * Real.log p ≤ A * p * p := by
                gcongr
            _ = A * p ^ 2 := by ring
        have hp2_ge1 : 1 ≤ p ^ 2 := by nlinarith
        calc 5 + |(k : ℝ)| ≤ 5 + (K : ℝ) := by linarith
          _ ≤ 6 + U := by linarith
          _ ≤ 6 + A * p ^ 2 := by linarith
          _ ≤ (6 + A) * p ^ 2 := by nlinarith
          _ ≤ p * p ^ 2 := by gcongr
          _ = p ^ 3 := by ring
      have hlog_k : Real.log (5 + |(k : ℝ)|) ≤ 3 * Real.log p := by
        calc Real.log (5 + |(k : ℝ)|)
            ≤ Real.log (p ^ 3) := Real.log_le_log (by positivity) h5k_le
          _ = 3 * Real.log p := by rw [Real.log_pow, Nat.cast_ofNat]
      calc ((L_res.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ)
          ≤ C₀ * Real.log (5 + |(k : ℝ)|) := hcnt_k
        _ ≤ C₀ * (3 * Real.log p) := by gcongr
        _ = 3 * C₀ * Real.log p := by ring
    have hcard_S : (S.card : ℝ) ≤ 3 * U := by
      have hcard_eq : (S.card : ℤ) = 2 * K + 1 := by
        dsimp [S]
        rw [Int.card_Icc]
        omega
      have hcard_real : (S.card : ℝ) = 2 * (K : ℝ) + 1 := by
        exact_mod_cast hcard_eq
      rw [hcard_real]
      linarith
    calc (L_res.length : ℝ)
        = ∑ k ∈ S, ((L_res.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) := by
          exact_mod_cast hlen_eq
      _ ≤ ∑ _k ∈ S, (3 * C₀ * Real.log p) := Finset.sum_le_sum hbucket
      _ = (S.card : ℝ) * (3 * C₀ * Real.log p) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * U) * (3 * C₀ * Real.log p) := by gcongr
      _ = 9 * C₀ * A * Real.sqrt p * (Real.log p) ^ 2 := by dsimp [U]; ring
  have htot_err :
      |((L_res.map (fun ρ ↦ fejerTentKernel p h ρ)).sum).re -
          (L_res.map (fun ρ ↦ bochnerFejerTrigTerm p h ρ.im)).sum| ≤ p / 8 := by
    have h1 := abs_list_map_re_sub_sum_le L_res (fun ρ ↦ fejerTentKernel p h ρ)
      (fun ρ ↦ bochnerFejerTrigTerm p h ρ.im) hpt_err
    have hN : (Nat.ceil ((1179648 * C₀ * A ^ 2) ^ 8) : ℝ) ≤ p := by
      dsimp [p]
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (hn.trans hn_le_p)
    have hp_thresh : (1179648 * C₀ * A ^ 2) ^ 8 ≤ p := (Nat.le_ceil _).trans hN
    have hp18 : 1179648 * C₀ * A ^ 2 ≤ p ^ (1 / 8 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hp_thresh (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have hlog_bnd := real_log_le_eight_rpow_one_eighth_t66 hp_pos
    have hlog3 : (Real.log p) ^ 3 ≤ 512 * p ^ (3 / 8 : ℝ) := by
      have hpow3 : (Real.log p) ^ 3 ≤ (8 * p ^ (1 / 8 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlogp_pos.le hlog_bnd 3
      have hp38 : (p ^ (1 / 8 : ℝ)) ^ 3 = p ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Nat.cast_ofNat]
        congr 1; norm_num
      calc (Real.log p) ^ 3 ≤ (8 * p ^ (1 / 8 : ℝ)) ^ 3 := hpow3
        _ = 512 * (p ^ (1 / 8 : ℝ)) ^ 3 := by ring
        _ = 512 * p ^ (3 / 8 : ℝ) := by rw [hp38]
    have hp_prod : p ^ (1 / 8 : ℝ) * (p ^ (1 / 2 : ℝ) * p ^ (3 / 8 : ℝ)) = p := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      norm_num
    calc |((L_res.map (fun ρ ↦ fejerTentKernel p h ρ)).sum).re -
            (L_res.map (fun ρ ↦ bochnerFejerTrigTerm p h ρ.im)).sum|
        ≤ (L_res.length : ℝ) * (32 * A * Real.log p) := h1
      _ ≤ (9 * C₀ * A * Real.sqrt p * (Real.log p) ^ 2) * (32 * A * Real.log p) := by gcongr
      _ = 288 * C₀ * A ^ 2 * Real.sqrt p * (Real.log p) ^ 3 := by ring
      _ ≤ 288 * C₀ * A ^ 2 * p ^ (1 / 2 : ℝ) * (512 * p ^ (3 / 8 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (1179648 * C₀ * A ^ 2) * (p ^ (1 / 2 : ℝ) * p ^ (3 / 8 : ℝ)) / 8 := by ring
      _ ≤ p ^ (1 / 8 : ℝ) * (p ^ (1 / 2 : ℝ) * p ^ (3 / 8 : ℝ)) / 8 := by gcongr
      _ = p / 8 := by rw [hp_prod]
  have hle_abs := (abs_le.mp htot_err).2
  linarith

/-- **T66.3**: Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem exists_bochner_fejer_trig_gateway_of_solvedGRH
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
          ((L_full.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ bochnerFejerTrigTerm p h ρ.im)).sum ≤ (3 / 8 : ℝ) * p) →
        AndricaAt n := by
  exact exists_bochner_fejer_trig_gateway_of_rh riemannHypothesis

end Andrica
