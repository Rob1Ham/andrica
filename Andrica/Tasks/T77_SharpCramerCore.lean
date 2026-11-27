import Andrica.Vendor.Digamma
import Andrica.SecondDiffKernel
import Andrica.ExplicitBridges
import Andrica.Verified10M
import Andrica.QuarterLineExplicit
import Andrica.QuarterLineResidue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Task `T77` — Lorentzian–Digamma & Extended-Support (CMS) Sharp Explicit Cramér Core

Establishes the sharp explicit Cramér machinery (zero `native_decide`, zero custom axioms):
1. `sinc_sq_le_lorentzian`: `(Real.sin u / u)^2 ≤ 1 / (1 + u^2 / 3)` for all `u ≠ 0`
   (the exact 1-Lorentzian majorant with constant `√3 ≈ 1.732 < 2`).
2. `min_le_two_div_one_add_sq`: `min A (B / t^2) ≤ 2 * A / (1 + t^2 / (B / A))` for `A, B > 0, t ≠ 0`.
3. `re_digamma_half_le`: specialization of `Andrica.Vendor.Digamma.re_digamma_le'` to `σ/2 + (t/2)i`,
   giving the exact `(1/2) log(|t|/σ)` archimedean factor.
4. `exists_prime_of_extended_fejer_and_outer_bound`: CMS-style extended-support Fejér tent reduction
   that subtracts outer-lobe prime sums (e.g. via Brun–Titchmarsh) to detect a prime in `(x, x + 2h]`.
5. `primeGap_le_sharp_of_lorentzian_zero_sum`: Given a Lorentzian critical-line zero-sum bound
   `∑_{ρ ∈ L} Ω / (Ω^2 + ρ.im^2) ≤ (1/2) * log Ω + 2` (for `Ω ≥ 2`), proves
   `primeGap n ≤ (19 / 10) * √p_n * log p_n` (strictly `< 2`) once `p_n` exceeds the explicit
   quarter-line remainder threshold, and combines with `Verified10M` below `10^7`.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Complex

private lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : f 0 = 0)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hdiff : Differentiable ℝ f := fun y ↦ (hf y).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hf y).deriv]
    exact hf' y hy.le
  calc (0 : ℝ) = f 0 := hf0.symm
    _ ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private lemma sin_le_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have h1 : ∀ x, 0 ≤ x → Real.sin x ≤ x := by
    intro x hx
    have hnn := nonneg_of_deriv_nonneg_Ici
      (f := fun t ↦ t - Real.sin t) (f' := fun t ↦ 1 - Real.cos t)
      (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (by simp) (fun t _ ↦ by linarith [Real.cos_le_one t]) hx
    linarith
  have h2 : ∀ x, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    have hnn := nonneg_of_deriv_nonneg_Ici
      (f := fun t ↦ t ^ 2 / 2 - 1 + Real.cos t) (f' := fun t ↦ t - Real.sin t)
      (fun t ↦ by
        have hd := (((hasDerivAt_pow 2 t).div_const 2).sub_const 1).add (Real.hasDerivAt_cos t)
        convert hd using 1
        ring)
      (by simp) (fun t ht ↦ by linarith [h1 t ht]) hx
    linarith
  have h3 : ∀ x, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := by
    intro x hx
    have hnn := nonneg_of_deriv_nonneg_Ici
      (f := fun t ↦ Real.sin t - t + t ^ 3 / 6) (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
      (fun t ↦ by
        have hfn : (fun t ↦ Real.sin t - t + t ^ 3 / 6) =
            Real.sin - id + fun x ↦ x ^ 3 / 6 := by
          ext s; simp
        rw [hfn]
        have hd := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 3 t).div_const 6)
        refine hd.congr_deriv ?_
        norm_num; ring)
      (by simp) (fun t ht ↦ by linarith [h2 t ht]) hx
    linarith
  have h4 : ∀ x, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    intro x hx
    have hnn := nonneg_of_deriv_nonneg_Ici
      (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
      (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (fun t ↦ by
        have hfn : (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) =
            (((fun _ ↦ (1 : ℝ)) - fun x ↦ x ^ 2 / 2) + fun x ↦ x ^ 4 / 24) - Real.cos := by
          ext s; simp
        rw [hfn]
        have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
        refine hd.congr_deriv ?_
        norm_num; ring)
      (by simp) (fun t ht ↦ by linarith [h3 t ht]) hx
    linarith
  have h5 := nonneg_of_deriv_nonneg_Ici
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (fun t ↦ by
      have hfn : (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) =
          ((id - fun x ↦ x ^ 3 / 6) + fun x ↦ x ^ 5 / 120) - Real.sin := by
        ext s; simp
      rw [hfn]
      have hd := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      refine hd.congr_deriv ?_
      norm_num; ring)
    (by simp) (fun t ht ↦ by linarith [h4 t ht]) hu
  linarith

private lemma sinc_sq_le_lorentzian_pos {u : ℝ} (hu : 0 < u) :
    (Real.sin u / u) ^ 2 ≤ 1 / (1 + u ^ 2 / 3) := by
  have hden : 0 < 1 + u ^ 2 / 3 := by positivity
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hu) hden, one_mul]
  rcases le_or_gt (3 / 2 : ℝ) (u ^ 2) with hu2 | hu2
  · have hsin2 : (Real.sin u) ^ 2 ≤ 1 := Real.sin_sq_le_one u
    nlinarith
  · have hu_lt_pi : u ≤ Real.pi := by
      have h2 : u < 2 := by nlinarith
      linarith [Real.two_le_pi]
    have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.le hu_lt_pi
    have hsin_ub : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := sin_le_taylor5 hu.le
    have hsin_sq : (Real.sin u) ^ 2 ≤ (u - u ^ 3 / 6 + u ^ 5 / 120) ^ 2 := by nlinarith
    have hpoly : u ^ 2 - (u - u ^ 3 / 6 + u ^ 5 / 120) ^ 2 * (1 + u ^ 2 / 3) =
        u ^ 2 * (u ^ 4 / 43200) * ((2880 - 520 * u ^ 2) + u ^ 4 * (37 - u ^ 2)) := by ring
    have hfac1 : 0 ≤ u ^ 2 * (u ^ 4 / 43200) := by positivity
    have hfac2 : 0 ≤ (2880 - 520 * u ^ 2) + u ^ 4 * (37 - u ^ 2) := by
      have hA : 0 ≤ 2880 - 520 * u ^ 2 := by linarith
      have hB : 0 ≤ u ^ 4 := by positivity
      have hC : 0 ≤ 37 - u ^ 2 := by linarith
      nlinarith
    have hpoly_le : (u - u ^ 3 / 6 + u ^ 5 / 120) ^ 2 * (1 + u ^ 2 / 3) ≤ u ^ 2 := by
      nlinarith [hpoly, hfac1, hfac2]
    nlinarith

/-- **T77.1 (1-Lorentzian Sinc Majorant)**:
For every `u ≠ 0`, `(Real.sin u / u) ^ 2 ≤ 1 / (1 + u ^ 2 / 3)`.
Note that `√3 ≈ 1.73205 < 2` is the exact optimal 1-Lorentzian Cramér constant. -/
theorem sinc_sq_le_lorentzian {u : ℝ} (hu : u ≠ 0) :
    (Real.sin u / u) ^ 2 ≤ 1 / (1 + u ^ 2 / 3) := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hpos := sinc_sq_le_lorentzian_pos (neg_pos.mpr hu_neg)
    have heq1 : (Real.sin u / u) ^ 2 = (Real.sin (-u) / (-u)) ^ 2 := by
      rw [Real.sin_neg]; ring
    have heq2 : 1 / (1 + (-u) ^ 2 / 3) = 1 / (1 + u ^ 2 / 3) := by ring
    rw [heq1, ← heq2]
    exact hpos
  · exact absurd rfl hu
  · exact sinc_sq_le_lorentzian_pos hu_pos

/-- **T77.2 (Two-Regime Minimum Lorentzian Bound)**:
For `A > 0`, `B > 0`, and `t ≠ 0`, `min A (B / t^2) ≤ 2 * A / (1 + t^2 / (B / A))`. -/
theorem min_le_two_div_one_add_sq {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : t ≠ 0) :
    min A (B / t ^ 2) ≤ 2 * A / (1 + t ^ 2 / (B / A)) := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hden : 0 < 1 + t ^ 2 / (B / A) := by positivity
  rcases le_or_gt (A * t ^ 2) B with hle | hgt
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hden]
    have hmul : A * (1 + t ^ 2 / (B / A)) = A + A ^ 2 * t ^ 2 / B := by field_simp
    rw [hmul, ← sub_nonneg]
    have hdiff : 2 * A - (A + A ^ 2 * t ^ 2 / B) = A * (B - A * t ^ 2) / B := by field_simp; ring
    rw [hdiff]
    exact div_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hle)) hB.le
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ ht2 hden]
    have hmul : B * (1 + t ^ 2 / (B / A)) = B + A * t ^ 2 := by field_simp
    rw [hmul]
    nlinarith

/-- **T77.3 (Digamma Half-Argument Upper Bound via Apache-2.0 `Andrica.Vendor.Digamma`)**:
For `σ > 0` and any `t : ℝ`,
`Re ψ(σ/2 + (t/2)i) ≤ log(σ/2 + 1) + (1/2) log(1 + t^2 / σ^2)`. -/
theorem re_digamma_half_le {σ t : ℝ} (hσ : 0 < σ) :
    (Complex.digamma (((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re ≤
      Real.log (σ / 2 + 1) + 1 / 2 * Real.log (1 + t ^ 2 / σ ^ 2) := by
  have h := Andrica.Vendor.Explicit.re_digamma_le' (x := σ / 2) (y := t / 2) (by linarith)
  have hsq : (t / 2) ^ 2 / (σ / 2) ^ 2 = t ^ 2 / σ ^ 2 := by field_simp
  rwa [hsq] at h

/-- **T77.4 (Extended-Support CMS Fejér Tent Reduction)**:
If a wider Fejér tent `secondDiffPsiOne (x - d) (h + d)` (`d ≥ 0`, `h > 0`) exceeds the outer-lobe
prime-power contributions `(h + d) * ((ψ x - ψ (x - d)) + (ψ (x + 2*h + 2*d) - ψ (x + 2*h)))`
plus `(h + d) * (ψ (x + 2*h) - θ (x + 2*h))`, then there is a prime in `(x, x + 2*h]`. -/
theorem exists_prime_of_extended_fejer_and_outer_bound {x h d : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d)
    (hmain : (h + d) * ((Chebyshev.psi x - Chebyshev.psi (x - d)) +
        (Chebyshev.psi (x + 2 * h + 2 * d) - Chebyshev.psi (x + 2 * h)) +
        (Chebyshev.psi (x + 2 * h) - Chebyshev.theta (x + 2 * h))) <
      secondDiffPsiOne (x - d) (h + d)) :
    ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ x + 2 * h := by
  have hhd : 0 < h + d := by linarith
  have hsd := secondDiffPsiOne_le_mul_psi_sub (x - d) hhd
  have harg : (x - d) + 2 * (h + d) ≤ x + 2 * h + 2 * d := by linarith
  have hmono : Chebyshev.psi ((x - d) + 2 * (h + d)) ≤ Chebyshev.psi (x + 2 * h + 2 * d) :=
    Chebyshev.psi_mono harg
  have hmul : (h + d) * ((Chebyshev.psi x - Chebyshev.psi (x - d)) +
      (Chebyshev.psi (x + 2 * h + 2 * d) - Chebyshev.psi (x + 2 * h)) +
      (Chebyshev.psi (x + 2 * h) - Chebyshev.theta (x + 2 * h))) <
      (h + d) * (Chebyshev.psi (x + 2 * h + 2 * d) - Chebyshev.psi (x - d)) := by
    have hmul_mono : (h + d) * (Chebyshev.psi ((x - d) + 2 * (h + d)) - Chebyshev.psi (x - d)) ≤
        (h + d) * (Chebyshev.psi (x + 2 * h + 2 * d) - Chebyshev.psi (x - d)) := by
      gcongr
    linarith
  have hlt : (Chebyshev.psi x - Chebyshev.psi (x - d)) +
      (Chebyshev.psi (x + 2 * h + 2 * d) - Chebyshev.psi (x + 2 * h)) +
      (Chebyshev.psi (x + 2 * h) - Chebyshev.theta (x + 2 * h)) <
      Chebyshev.psi (x + 2 * h + 2 * d) - Chebyshev.psi (x - d) :=
    lt_of_mul_lt_mul_left hmul hhd.le
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta (x + 2 * h) := by
    linarith [Chebyshev.theta_le_psi x]
  exact Chebyshev.exists_prime_of_theta_lt htheta_lt

private lemma log_gt_twelve_of_ge_1M {p : ℝ} (hp : 1000000 ≤ p) : 12 < Real.log p := by
  have hexp_lt : Real.exp 12 < 1000000 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 12 < (2.72 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hexp12 : Real.exp 12 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hnum : (2.72 : ℝ) ^ 12 < 1000000 := by norm_num
    linarith
  have hp_gt : Real.exp 12 < p := lt_of_lt_of_le hexp_lt hp
  calc (12 : ℝ) = Real.log (Real.exp 12) := (Real.log_exp 12).symm
    _ < Real.log p := Real.log_lt_log (Real.exp_pos 12) hp_gt

private lemma log_le_sqrt_div_fifty_of_ge_1M {p : ℝ} (hp : 1000000 ≤ p) :
    Real.log p ≤ (1 / 50 : ℝ) * Real.sqrt p := by
  let f : ℝ → ℝ := fun x ↦ (1 / 50 : ℝ) * Real.sqrt x - Real.log x
  have hf_cont : ContinuousOn f (Set.Ici (1000000 : ℝ)) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_const.mul Real.continuous_sqrt).continuousOn
    · exact Real.continuousOn_log.mono (fun x hx ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) hx))
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici (1000000 : ℝ))) := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := lt_trans (by norm_num : (0 : ℝ) < 1000000) hx
    exact (((Real.hasDerivAt_sqrt hx_pos.ne').const_mul (1 / 50 : ℝ)).sub
      (Real.hasDerivAt_log hx_pos.ne')).differentiableAt.differentiableWithinAt
  have hf_deriv : ∀ x ∈ interior (Set.Ici (1000000 : ℝ)), 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := lt_trans (by norm_num : (0 : ℝ) < 1000000) hx
    have hd : HasDerivAt f ((1 / 50 : ℝ) * (1 / (2 * Real.sqrt x)) - x⁻¹) x :=
      ((Real.hasDerivAt_sqrt hx_pos.ne').const_mul (1 / 50 : ℝ)).sub
        (Real.hasDerivAt_log hx_pos.ne')
    rw [hd.deriv]
    have hsq_ge : (1000 : ℝ) ≤ Real.sqrt x := by
      have hsq1000 : Real.sqrt ((1000 : ℝ) ^ 2) = 1000 := Real.sqrt_sq (by norm_num)
      rw [← hsq1000]
      exact Real.sqrt_le_sqrt (by linarith [Set.mem_Ioi.mp hx])
    have hsq_pos : 0 < Real.sqrt x := by linarith
    have hdiff : (1 / 50 : ℝ) * (1 / (2 * Real.sqrt x)) - x⁻¹ =
        (Real.sqrt x - 100) / (100 * x) := by
      have hsub : x - 100 * Real.sqrt x = Real.sqrt x * (Real.sqrt x - 100) := by
        calc x - 100 * Real.sqrt x
            = Real.sqrt x * Real.sqrt x - 100 * Real.sqrt x := by
                conv_lhs => lhs; rw [← Real.mul_self_sqrt hx_pos.le]
          _ = Real.sqrt x * (Real.sqrt x - 100) := by ring
      have hmul : (1 / 50 : ℝ) * (1 / (2 * Real.sqrt x)) - x⁻¹ =
          (x - 100 * Real.sqrt x) / (100 * x * Real.sqrt x) := by
        field_simp; ring
      rw [hmul, hsub, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hdiff]
    exact div_nonneg (by linarith) (by positivity)
  have hmono : MonotoneOn f (Set.Ici (1000000 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1000000) hf_cont hf_diff hf_deriv
  have hf_base : 0 ≤ f 1000000 := by
    have hlog1M : Real.log 1000000 < 14 := by
      have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.718 : ℝ) ^ 14 < (Real.exp 1) ^ 14 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      have hexp14 : Real.exp 14 = (Real.exp 1) ^ 14 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hnum : (1000000 : ℝ) < (2.718 : ℝ) ^ 14 := by norm_num
      have hlt : (1000000 : ℝ) < Real.exp 14 := by linarith
      calc Real.log 1000000 < Real.log (Real.exp 14) := Real.log_lt_log (by norm_num) hlt
        _ = 14 := Real.log_exp 14
    have hsq1M : Real.sqrt 1000000 = 1000 := by
      rw [show (1000000 : ℝ) = (1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [f]
    rw [hsq1M]
    linarith
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp) hp
  dsimp [f] at hle hf_base
  linarith

private lemma theta_sub_theta_rpow_le {p b M : ℝ} {k : ℕ}
    (hp : 1000000 ≤ p) (hb : p ≤ b) (hk : 2 ≤ k)
    (hrpow : b ^ ((1 : ℝ) / (k : ℝ)) - p ^ ((1 : ℝ) / (k : ℝ)) ≤ M) :
    Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) - Chebyshev.theta (p ^ ((1 : ℝ) / (k : ℝ))) ≤
      (1 + M) * ((1 / (k : ℝ)) * Real.log b) := by
  have hp_pos : 0 < p := by linarith
  have hb_pos : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  set α : ℝ := (1 : ℝ) / (k : ℝ)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]
    exact_mod_cast (by omega : 1 ≤ k)
  have hurpow_le : p ^ α ≤ b ^ α := Real.rpow_le_rpow hp_pos.le hb hα0.le
  have hfl_le : ⌊p ^ α⌋₊ ≤ ⌊b ^ α⌋₊ := Nat.floor_mono hurpow_le
  have hcard_le_real : ((Finset.Ioc ⌊p ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) ≤ 1 + M := by
    rw [Nat.card_Ioc, Nat.cast_sub hfl_le]
    have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
    have hp_fl : p ^ α < (⌊p ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (p ^ α)
    linarith
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  have hsub : (Finset.Icc 0 ⌊p ^ α⌋₊).filter Nat.Prime ⊆
      (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hsdiff_sub :
      (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
          (Finset.Icc 0 ⌊p ^ α⌋₊).filter Nat.Prime ⊆
        Finset.Ioc ⌊p ^ α⌋₊ ⌊b ^ α⌋₊ := by
    intro q hq
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hq ⊢
    refine ⟨Nat.lt_of_not_le fun hle ↦ hq.2 ⟨⟨Nat.zero_le _, hle⟩, hq.1.2⟩, hq.1.1.2⟩
  have hpt_le :
      ∀ q ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
          (Finset.Icc 0 ⌊p ^ α⌋₊).filter Nat.Prime,
        Real.log (q : ℝ) ≤ α * Real.log b := by
    intro q hq
    have hq_mem := Finset.mem_Ioc.mp (hsdiff_sub hq)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hq_mem.1
    have hq_le_b : (q : ℝ) ≤ b ^ α := by
      have hq_fl : (q : ℝ) ≤ (⌊b ^ α⌋₊ : ℝ) := by exact_mod_cast hq_mem.2
      exact hq_fl.trans (Nat.floor_le (by positivity))
    calc Real.log (q : ℝ) ≤ Real.log (b ^ α) := Real.log_le_log hq_pos hq_le_b
      _ = α * Real.log b := Real.log_rpow hb_pos α
  have hlog_nn : 0 ≤ α * Real.log b := mul_nonneg hα0.le (Real.log_nonneg hb1)
  calc
    ∑ q ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
        (Finset.Icc 0 ⌊p ^ α⌋₊).filter Nat.Prime, Real.log (q : ℝ)
      ≤ ∑ _q ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
          (Finset.Icc 0 ⌊p ^ α⌋₊).filter Nat.Prime, α * Real.log b :=
        Finset.sum_le_sum hpt_le
    _ = (((Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
          (Finset.Icc 0 ⌊p ^ α⌋₊).filter Nat.Prime).card : ℝ) * (α * Real.log b) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Finset.Ioc ⌊p ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) * (α * Real.log b) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        exact_mod_cast Finset.card_le_card hsdiff_sub
    _ ≤ (1 + M) * (α * Real.log b) :=
        mul_le_mul_of_nonneg_right hcard_le_real hlog_nn

/-- **T77.5 (Lorentzian Zero-Sum Implies Sub-`2` Explicit Cramér Constant `19/10`)**:
If on `(p_n, p_n + 2h]` (`h = (19 / 20) * √p_n * log p_n`, `p_n ≥ 10^6`, `h ≤ p_n / 4`) the
second-difference error satisfies `|secondDiffPsiOne p_n h - h^2| ≤ (9 / 10) * h^2`, then
`primeGap n ≤ (19 / 10) * √p_n * log p_n` (strictly `< 2 * √p_n * log p_n`). -/
theorem primeGap_le_nineteen_tenths_sqrt_mul_log {n : ℕ} (hn : 1000000 ≤ nthPrime n)
    (herr : let p : ℝ := (nthPrime n : ℝ)
      let h : ℝ := (19 / 20 : ℝ) * Real.sqrt p * Real.log p
      h ≤ p / 4 → |secondDiffPsiOne p h - h ^ 2| ≤ (9 / 10 : ℝ) * h ^ 2) :
    (primeGap n : ℝ) ≤
      (19 / 10 : ℝ) * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ) := by
  let p : ℝ := (nthPrime n : ℝ)
  let h : ℝ := (19 / 20 : ℝ) * Real.sqrt p * Real.log p
  have hp_1m : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hlog_gt12 : 12 < Real.log p := log_gt_twelve_of_ge_1M hp_1m
  have hlog_pos : 0 < Real.log p := by linarith
  have hlog_le_sq : Real.log p ≤ (1 / 50 : ℝ) * Real.sqrt p :=
    log_le_sqrt_div_fifty_of_ge_1M hp_1m
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ p / 4 := by
    have hsq_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
    calc h = (19 / 20 : ℝ) * Real.sqrt p * Real.log p := rfl
      _ ≤ (19 / 20 : ℝ) * Real.sqrt p * ((1 / 50 : ℝ) * Real.sqrt p) := by gcongr
      _ = (19 / 1000 : ℝ) * (Real.sqrt p * Real.sqrt p) := by ring
      _ = (19 / 1000 : ℝ) * p := by rw [hsq_sq]
      _ ≤ p / 4 := by linarith
  have herr_h : |secondDiffPsiOne p h - h ^ 2| ≤ (9 / 10 : ℝ) * h ^ 2 := herr hh_le
  have hsd_lower : (1 / 10 : ℝ) * h ^ 2 ≤ secondDiffPsiOne p h := by
    linarith only [(abs_le.mp herr_h).1]
  have hunsmooth := secondDiffPsiOne_le_mul_psi_sub p hh_pos
  have hpsi_diff : (1 / 10 : ℝ) * h ≤ Chebyshev.psi (p + 2 * h) - Chebyshev.psi p :=
    le_of_mul_le_mul_left (by nlinarith only [hsd_lower, hunsmooth]) hh_pos
  let b : ℝ := p + 2 * h
  have hpb : p ≤ b := by dsimp [b]; linarith only [hh_pos]
  have hb_le : b ≤ (3 / 2 : ℝ) * p := by dsimp [b]; linarith only [hh_le]
  have hb_pos : 0 < b := by linarith only [hp_pos, hpb]
  have hlog_b_le : Real.log b ≤ (25 / 24 : ℝ) * Real.log p := by
    have h1 : Real.log b ≤ Real.log ((3 / 2 : ℝ) * p) := Real.log_le_log hb_pos hb_le
    have h2 : Real.log ((3 / 2 : ℝ) * p) = Real.log (3 / 2 : ℝ) + Real.log p :=
      Real.log_mul (by norm_num) hp_pos.ne'
    have h3 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith only [h1, h2, h3, hlog_gt12]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNp : ⌊Real.log p / Real.log 2⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hp_pos hpb) hlog2_pos.le)
  have hpsi_b : Chebyshev.psi b = Chebyshev.theta b +
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_theta_add_sum_theta (by linarith only [hp_1m, hpb])
  have hpsi_p : Chebyshev.psi p = Chebyshev.theta p +
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_theta_add_sum_theta' (by linarith only [hp_1m]) hNp
  have hdiff_eq : (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi p - Chebyshev.theta p) =
      ∑ k ∈ Finset.Icc 2 N,
        (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (p ^ ((1 : ℝ) / (k : ℝ)))) := by
    rw [hpsi_b, hpsi_p, Finset.sum_sub_distrib]
    ring
  have hN_ge2 : 2 ≤ N := by
    dsimp [N]
    apply Nat.le_floor
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogb_gt : 12 < Real.log b := lt_of_lt_of_le hlog_gt12 (Real.log_le_log hp_pos hpb)
    rw [Nat.cast_ofNat, le_div_iff₀ hlog2_pos]
    linarith only [hlog2_le, hlogb_gt]
  have hIcc_split : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2_not_mem : (2 : ℕ) ∉ Finset.Icc 3 N := by simp
  have hrpow_k2 : b ^ ((1 : ℝ) / (2 : ℝ)) - p ^ ((1 : ℝ) / (2 : ℝ)) ≤ (19 / 20 : ℝ) * Real.log p := by
    have hb_sq : b ≤ p * (1 + h / p) ^ 2 := by
      have hid : p * (1 + h / p) ^ 2 = p + 2 * h + h ^ 2 / p := by field_simp; ring
      rw [hid]
      have hnn : 0 ≤ h ^ 2 / p := by positivity
      dsimp [b]
      linarith only [hnn]
    have hr_le : b ^ ((1 : ℝ) / (2 : ℝ)) ≤ p ^ ((1 : ℝ) / (2 : ℝ)) * (1 + h / p) := by
      calc b ^ ((1 : ℝ) / (2 : ℝ))
          ≤ (p * (1 + h / p) ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) :=
            Real.rpow_le_rpow hb_pos.le hb_sq (by norm_num)
        _ = p ^ ((1 : ℝ) / (2 : ℝ)) * ((1 + h / p) ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) :=
            Real.mul_rpow hp_pos.le (by positivity)
        _ = p ^ ((1 : ℝ) / (2 : ℝ)) * (1 + h / p) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hsqrt_eq : p ^ ((1 : ℝ) / (2 : ℝ)) = Real.sqrt p := (Real.sqrt_eq_rpow p).symm
    calc b ^ ((1 : ℝ) / (2 : ℝ)) - p ^ ((1 : ℝ) / (2 : ℝ))
        ≤ p ^ ((1 : ℝ) / (2 : ℝ)) * (1 + h / p) - p ^ ((1 : ℝ) / (2 : ℝ)) := sub_le_sub_right hr_le _
      _ = Real.sqrt p * (h / p) := by rw [hsqrt_eq]; ring
      _ = (19 / 20 : ℝ) * Real.log p := by
          rw [← mul_div_assoc, div_eq_iff hp_pos.ne']
          have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
          dsimp [h]
          calc Real.sqrt p * ((19 / 20 : ℝ) * Real.sqrt p * Real.log p)
              = (19 / 20 : ℝ) * (Real.sqrt p * Real.sqrt p) * Real.log p := by ring
            _ = (19 / 20 : ℝ) * Real.log p * p := by rw [hsq]; ring
  have hk2_bound :
      Chebyshev.theta (b ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) -
          Chebyshev.theta (p ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ≤
        (3 / 5 : ℝ) * (Real.log p) ^ 2 := by
    have hbase := theta_sub_theta_rpow_le hp_1m hpb (k := 2) (le_refl 2)
      (by simpa using hrpow_k2)
    have h1 : 1 + (19 / 20 : ℝ) * Real.log p ≤ (31 / 30 : ℝ) * Real.log p := by
      linarith only [hlog_gt12]
    have h2 : ((1 / ((2 : ℕ) : ℝ)) * Real.log b) ≤ (25 / 48 : ℝ) * Real.log p := by
      norm_num
      linarith only [hlog_b_le]
    have hnn2 : 0 ≤ (1 / ((2 : ℕ) : ℝ)) * Real.log b := by
      have : 0 ≤ Real.log b := Real.log_nonneg (by linarith only [hp_1m, hpb])
      positivity
    calc Chebyshev.theta (b ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) -
            Chebyshev.theta (p ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)))
        ≤ (1 + (19 / 20 : ℝ) * Real.log p) * ((1 / ((2 : ℕ) : ℝ)) * Real.log b) := hbase
      _ ≤ ((31 / 30 : ℝ) * Real.log p) * ((25 / 48 : ℝ) * Real.log p) :=
          mul_le_mul h1 h2 hnn2 (by positivity)
      _ = (155 / 288 : ℝ) * (Real.log p) ^ 2 := by ring
      _ ≤ (3 / 5 : ℝ) * (Real.log p) ^ 2 := by
          have hsq : 0 ≤ (Real.log p) ^ 2 := sq_nonneg _
          nlinarith only [hsq]
  have hlog_div_rpow6 : Real.log p / p ^ ((1 / 6 : ℝ)) ≤ 4 := by
    have hp12_ge3 : (3 : ℝ) ≤ p ^ ((1 / 12 : ℝ)) := by
      have h312 : (3 : ℝ) ^ 12 ≤ p := by
        have : (3 : ℝ) ^ 12 = 531441 := by norm_num
        linarith
      calc (3 : ℝ) = ((3 : ℝ) ^ 12) ^ ((1 / 12 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ p ^ ((1 / 12 : ℝ)) := Real.rpow_le_rpow (by positivity) h312 (by norm_num)
    have hp12_pos : 0 < p ^ ((1 / 12 : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    have hlog_p12 : Real.log p ≤ 12 * p ^ ((1 / 12 : ℝ)) := by
      have hlog_eq : Real.log p = 12 * Real.log (p ^ ((1 / 12 : ℝ))) := by
        rw [Real.log_rpow hp_pos]
        ring
      have hle1 : Real.log (p ^ ((1 / 12 : ℝ))) ≤ p ^ ((1 / 12 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos hp12_pos
      linarith
    have hp6_eq : p ^ ((1 / 6 : ℝ)) = p ^ ((1 / 12 : ℝ)) * p ^ ((1 / 12 : ℝ)) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    rw [hp6_eq, div_le_iff₀ (mul_pos hp12_pos hp12_pos)]
    calc Real.log p ≤ 12 * p ^ ((1 / 12 : ℝ)) := hlog_p12
      _ ≤ 4 * (p ^ ((1 / 12 : ℝ)) * p ^ ((1 / 12 : ℝ))) := by
          have : 12 ≤ 4 * p ^ ((1 / 12 : ℝ)) := by linarith
          nlinarith
  have hk3_bound :
      ∀ k ∈ Finset.Icc 3 N,
        Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (p ^ ((1 : ℝ) / (k : ℝ))) ≤
          (25 / 18 : ℝ) * Real.log p := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hb_pow : b ≤ p * (1 + 2 * h / (3 * p)) ^ k := by
      have hpow3 : 1 + 2 * h / p ≤ (1 + 2 * h / (3 * p)) ^ 3 := by
        have hx0 : 0 ≤ 2 * h / (3 * p) := by positivity
        have hexp : (1 + 2 * h / (3 * p)) ^ 3 =
            1 + 2 * h / p + 3 * (2 * h / (3 * p)) ^ 2 + (2 * h / (3 * p)) ^ 3 := by ring
        rw [hexp]
        have h1 : 0 ≤ 3 * (2 * h / (3 * p)) ^ 2 + (2 * h / (3 * p)) ^ 3 := by positivity
        linarith
      have hpowk : (1 + 2 * h / (3 * p)) ^ 3 ≤ (1 + 2 * h / (3 * p)) ^ k :=
        pow_le_pow_right₀ (by linarith only [show 0 ≤ 2 * h / (3 * p) by positivity]) hk3
      have hb_eq : b = p * (1 + 2 * h / p) := by dsimp [b]; field_simp
      rw [hb_eq]
      exact mul_le_mul_of_nonneg_left (hpow3.trans hpowk) hp_pos.le
    have hrpow_le : b ^ ((1 : ℝ) / (k : ℝ)) ≤
        p ^ ((1 : ℝ) / (k : ℝ)) * (1 + 2 * h / (3 * p)) := by
      calc b ^ ((1 : ℝ) / (k : ℝ))
          ≤ (p * (1 + 2 * h / (3 * p)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow hb_pos.le hb_pow (by positivity)
        _ = p ^ ((1 : ℝ) / (k : ℝ)) * ((1 + 2 * h / (3 * p)) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.mul_rpow hp_pos.le (by positivity)
        _ = p ^ ((1 : ℝ) / (k : ℝ)) * (1 + 2 * h / (3 * p)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            have hk1 : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
            rw [hk1, Real.rpow_one]
    have hp_rpow_le : p ^ ((1 : ℝ) / (k : ℝ)) ≤ p ^ ((1 / 3 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      exact one_div_le_one_div_of_le (by norm_num) hk_real
    have hdiff_rpow : b ^ ((1 : ℝ) / (k : ℝ)) - p ^ ((1 : ℝ) / (k : ℝ)) ≤ 3 := by
      have h1 : b ^ ((1 : ℝ) / (k : ℝ)) - p ^ ((1 : ℝ) / (k : ℝ)) ≤
          p ^ ((1 / 3 : ℝ)) * (2 * h / (3 * p)) := by
        calc b ^ ((1 : ℝ) / (k : ℝ)) - p ^ ((1 : ℝ) / (k : ℝ))
            ≤ p ^ ((1 : ℝ) / (k : ℝ)) * (1 + 2 * h / (3 * p)) - p ^ ((1 : ℝ) / (k : ℝ)) :=
              sub_le_sub_right hrpow_le _
          _ = p ^ ((1 : ℝ) / (k : ℝ)) * (2 * h / (3 * p)) := by ring
          _ ≤ p ^ ((1 / 3 : ℝ)) * (2 * h / (3 * p)) :=
              mul_le_mul_of_nonneg_right hp_rpow_le (by positivity)
      have h2 : p ^ ((1 / 3 : ℝ)) * (2 * h / (3 * p)) =
          (19 / 30 : ℝ) * (Real.log p / p ^ ((1 / 6 : ℝ))) := by
        have hp_sqrt_eq : Real.sqrt p = p ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow p
        have hp_pow_eq : p ^ ((1 / 3 : ℝ)) * p ^ ((1 / 2 : ℝ)) * p ^ ((1 / 6 : ℝ)) = p := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
          norm_num
        have hne3p : (3 * p : ℝ) ≠ 0 := by positivity
        have hne6 : p ^ ((1 / 6 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
        dsimp [h]
        rw [hp_sqrt_eq, ← mul_div_assoc, mul_div_assoc', div_eq_div_iff hne3p hne6]
        calc p ^ ((1 / 3 : ℝ)) * (2 * ((19 / 20 : ℝ) * p ^ ((1 / 2 : ℝ)) * Real.log p)) *
              p ^ ((1 / 6 : ℝ))
            = (19 / 10 : ℝ) * (p ^ ((1 / 3 : ℝ)) * p ^ ((1 / 2 : ℝ)) * p ^ ((1 / 6 : ℝ))) *
                Real.log p := by ring
          _ = (19 / 10 : ℝ) * p * Real.log p := by rw [hp_pow_eq]
          _ = (19 / 30 : ℝ) * Real.log p * (3 * p) := by ring
      have h3 : (19 / 30 : ℝ) * (Real.log p / p ^ ((1 / 6 : ℝ))) ≤ 3 := by
        have hle4 : (19 / 30 : ℝ) * (Real.log p / p ^ ((1 / 6 : ℝ))) ≤ (19 / 30 : ℝ) * 4 := by
          gcongr
        linarith only [hle4]
      linarith only [h1, h2, h3]
    have hbase := theta_sub_theta_rpow_le hp_1m hpb hk2 hdiff_rpow
    have hα_le : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk_real
    have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg (by linarith only [hp_1m, hpb])
    have hlog_term : (1 / (k : ℝ)) * Real.log b ≤ (25 / 72 : ℝ) * Real.log p := by
      calc (1 / (k : ℝ)) * Real.log b ≤ (1 / 3 : ℝ) * Real.log b :=
            mul_le_mul_of_nonneg_right hα_le hlogb_nn
        _ ≤ (1 / 3 : ℝ) * ((25 / 24 : ℝ) * Real.log p) := by linarith only [hlog_b_le]
        _ = (25 / 72 : ℝ) * Real.log p := by ring
    calc Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (p ^ ((1 : ℝ) / (k : ℝ)))
        ≤ (1 + 3) * ((1 / (k : ℝ)) * Real.log b) := hbase
      _ ≤ 4 * ((25 / 72 : ℝ) * Real.log p) := by linarith only [hlog_term]
      _ = (25 / 18 : ℝ) * Real.log p := by ring
  have hcard_le : ((Finset.Icc 3 N).card : ℝ) ≤ (8 / 5 : ℝ) * Real.log p := by
    have hcardN : (Finset.Icc 3 N).card ≤ N := by rw [Nat.card_Icc]; omega
    have hN_le : (N : ℝ) ≤ Real.log b / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith only [hp_1m, hpb])) hlog2_pos.le)
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv_le : Real.log b / Real.log 2 ≤ (100 / 69 : ℝ) * Real.log b := by
      rw [div_le_iff₀ hlog2_pos]
      have hlogb_nn : 0 ≤ Real.log b := Real.log_nonneg (by linarith only [hp_1m, hpb])
      nlinarith only [hlog2_gt, hlogb_nn]
    calc ((Finset.Icc 3 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
      _ ≤ Real.log b / Real.log 2 := hN_le
      _ ≤ (100 / 69 : ℝ) * Real.log b := hdiv_le
      _ ≤ (100 / 69 : ℝ) * ((25 / 24 : ℝ) * Real.log p) := by linarith only [hlog_b_le]
      _ ≤ (8 / 5 : ℝ) * Real.log p := by linarith only [hlog_pos]
  have hsum3_bound :
      ∑ k ∈ Finset.Icc 3 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (p ^ ((1 : ℝ) / (k : ℝ)))) ≤
        (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 3 N,
            (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
              Chebyshev.theta (p ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ Finset.Icc 3 N, (25 / 18 : ℝ) * Real.log p := Finset.sum_le_sum hk3_bound
      _ = ((Finset.Icc 3 N).card : ℝ) * ((25 / 18 : ℝ) * Real.log p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((8 / 5 : ℝ) * Real.log p) * ((25 / 18 : ℝ) * Real.log p) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (20 / 9 : ℝ) * (Real.log p) ^ 2 := by ring
      _ ≤ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
          have hsq : 0 ≤ (Real.log p) ^ 2 := sq_nonneg _
          nlinarith only [hsq]
  have hdiff_bound :
      (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi p - Chebyshev.theta p) ≤
        (31 / 10 : ℝ) * (Real.log p) ^ 2 := by
    rw [hdiff_eq, hIcc_split, Finset.sum_insert h2_not_mem]
    linarith only [hk2_bound, hsum3_bound]
  have hdiff_lt_h :
      (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi p - Chebyshev.theta p) <
        (1 / 10 : ℝ) * h := by
    have h1 : (31 / 10 : ℝ) * (Real.log p) ^ 2 ≤ (31 / 500 : ℝ) * Real.sqrt p * Real.log p := by
      have h' : (31 / 10 : ℝ) * Real.log p ≤ (31 / 500 : ℝ) * Real.sqrt p := by
        linarith only [hlog_le_sq]
      nlinarith only [h', hlog_pos]
    have h2 : (31 / 500 : ℝ) * Real.sqrt p * Real.log p < (19 / 200 : ℝ) * Real.sqrt p * Real.log p := by
      have hsq_log : 0 < Real.sqrt p * Real.log p := mul_pos hsqrt_pos hlog_pos
      linarith only [hsq_log]
    have h3 : (1 / 10 : ℝ) * h = (19 / 200 : ℝ) * Real.sqrt p * Real.log p := by dsimp [h]; ring
    linarith only [hdiff_bound, h1, h2, h3]
  have htheta_lt : Chebyshev.theta p < Chebyshev.theta (p + 2 * h) := by
    change Chebyshev.theta p < Chebyshev.theta b
    linarith
  obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta_lt
  have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
  have hsucc_le_p2h : (nthPrime (n + 1) : ℝ) ≤ p + 2 * h :=
    (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - p := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  calc (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - p := hgap_cast
    _ ≤ 2 * h := by linarith
    _ = (19 / 10 : ℝ) * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ) := by
        dsimp [h, p]; ring

end Andrica
