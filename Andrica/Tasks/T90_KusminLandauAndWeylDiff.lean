import Andrica.Vendor.LargeSieveMV
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Task `T90` — Elementary Kusmin–Landau Exponential-Sum Bound & Linear Phase Inequality

Isolated Neon proof task (`Andrica/Tasks/T90_KusminLandauAndWeylDiff.lean`).
Read `Andrica/Vendor/ExpAdditive.lean` (`e`, `e_add`, `norm_e`, `conj_e`),
`Andrica/Vendor/LargeSieveMV.lean` (`e_half_sub`, `kernel_mul`),
`Mathlib.Algebra.BigOperators.Module` (`Finset.sum_Ico_by_parts`), and
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds` (`Real.mul_le_sin`) first!

Establishes the self-contained exponential-sum bounds needed for Track 3/4 power-saving sawtooth cancellation:
1. `two_mul_le_abs_sin_pi_of_mem_Icc`: Jordan's inequality on `[δ, 1 - δ]` (`2 * δ ≤ |Real.sin (π * x)|`).
2. `norm_sum_e_mul_le_inv_two_mul`: Linear geometric phase bound
   `‖∑ n ∈ Finset.Ioc M (M + N), Andrica.Vendor.e (x * n)‖ ≤ 1 / (2 * δ)` when `Int.fract x ∈ [δ, 1 - δ]`.
3. `norm_sum_e_le_kusmin_landau` (**1927 Kusmin–Landau Theorem**): If `f : ℕ → ℝ` has monotone first
   differences `δ ≤ f (n + 1) - f n ≤ f (n + 2) - f (n + 1) ≤ 1 - δ` across `Ico A B` (`0 < δ ≤ 1 / 2`),
   then `‖∑ n ∈ Finset.Ico A B, Andrica.Vendor.e (f n)‖ ≤ 2 / δ`!

Hint for `T90.3` (`norm_sum_e_le_kusmin_landau`):
- Handle `B ≤ A + 1` trivially (`Ico A B` has `≤ 1` element, `‖e (f A)‖ = 1 ≤ 2 / δ` since `δ ≤ 1 / 2`!).
- For `A + 2 ≤ B`: set `Δ n := f (n + 1) - f n`. By hypothesis (`∀ n ∈ Ico A B, δ ≤ Δ n ∧ Δ n ≤ 1 - δ`
  and `∀ n ∈ Ico A (B - 1), Δ n ≤ Δ (n + 1)`):
  * Show `(e (Δ n) - 1 : ℂ) ≠ 0` and the exact cotangent identity:
    `1 / (e (Δ n) - 1) = (-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n) : ℝ) : ℂ)`!
    (Proof: multiply both sides by `e (Δ n) - 1 = e (Δ n / 2) * (e (Δ n / 2) - e (-Δ n / 2)) =
    (cos(π Δ n) + I * sin(π Δ n)) * (2 * I * sin(π Δ n))` via `e_half_sub` and `Complex.exp_mul_I`, then `ring`!)
  * Hence for `c n := 1 / (e (Δ n) - 1)`, we have:
    - `‖c n‖ = 1 / ‖e (Δ n) - 1‖ = 1 / (2 * |Real.sin (Real.pi * Δ n)|) ≤ 1 / (4 * δ)` (by `T90.1`), and
    - Since `cot(π u) = cos(π u) / sin(π u)` is antitone on `(0, 1)` (`cos(π u) * sin(π v) - cos(π v) * sin(π u) = sin(π (v - u)) ≥ 0`
      for `0 < u ≤ v < 1` via `Real.sin_sub`!), `cot(π Δ (n + 1)) ≤ cot(π Δ n)`, so
      `‖c (n + 1) - c n‖ = (1 / 2) * (cot(π Δ n) - cot(π Δ (n + 1)))`!
  * Write `e (f n) = c n * (e (f (n + 1)) - e (f n))` (since `e (f (n + 1)) = e (f n) * e (Δ n)` via `e_add`!).
  * Define partial telescoping sums `S k := ∑ j ∈ Finset.Ico A k, (e (f (j + 1)) - e (f j)) = e (f k) - e (f A)` (`A ≤ k`),
    so `‖S k‖ ≤ 2` and `S A = 0`!
  * Summation by parts on `Ico A B` (`∑_{n=A}^{B-1} c n * (S (n + 1) - S n) = c (B - 1) * S B - ∑_{n=A}^{B-2} (c (n + 1) - c n) * S (n + 1)`
    proved cleanly by `Nat.le_induction` on `B ≥ A + 1`!) bounds the norm by:
    `2 * ‖c (B - 1)‖ + 2 * ∑_{n ∈ Ico A (B - 1)} ‖c (n + 1) - c n‖`
    `= 2 * ‖c (B - 1)‖ + (cot(π Δ A) - cot(π Δ (B - 1)))`!
  * Since `|cot(π u)| ≤ 1 / |sin(π u)| ≤ 1 / (2 * δ)` on `[δ, 1 - δ]` (`|cos| ≤ 1`), this is bounded by
    `2 * (1 / (4 * δ)) + 1 / (2 * δ) + 1 / (2 * δ) = (3 / 2) / δ ≤ 2 / δ`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T90.1 (Jordan Sine Lower Bound on `[δ, 1 - δ]`)**:
For `0 ≤ δ` and `x ∈ [δ, 1 - δ]`, `2 * δ ≤ |Real.sin (Real.pi * x)|`. -/
theorem two_mul_le_abs_sin_pi_of_mem_Icc {δ x : ℝ} (hδ : 0 ≤ δ) (hx1 : δ ≤ x) (hx2 : x ≤ 1 - δ) :
    2 * δ ≤ |Real.sin (Real.pi * x)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := hpi.ne'
  rcases le_total x (1 / 2) with hx | hx
  · have h1 : 0 ≤ Real.pi * x := mul_nonneg hpi.le (hδ.trans hx1)
    have h2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith
    have hsin := Real.mul_le_sin h1 h2
    have hsin' : 2 * x ≤ Real.sin (Real.pi * x) := by
      have : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
      linarith
    exact (by linarith : 2 * δ ≤ 2 * x).trans (hsin'.trans (le_abs_self _))
  · have h1 : 0 ≤ Real.pi * (1 - x) := mul_nonneg hpi.le (by linarith)
    have h2 : Real.pi * (1 - x) ≤ Real.pi / 2 := by nlinarith
    have hsin := Real.mul_le_sin h1 h2
    have hsin' : 2 * (1 - x) ≤ Real.sin (Real.pi * (1 - x)) := by
      have : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
      linarith
    rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at hsin'
    exact (by linarith : 2 * δ ≤ 2 * (1 - x)).trans (hsin'.trans (le_abs_self _))

/-- **T90.2 (Linear Phase Exponential Sum Bound)**:
If `0 < δ ≤ 1 / 2` and `Int.fract x ∈ [δ, 1 - δ]`, then
`‖∑ n ∈ Finset.Ioc M (M + N), Andrica.Vendor.e (x * n)‖ ≤ 1 / (2 * δ)`. -/
theorem norm_sum_e_mul_le_inv_two_mul (M N : ℕ) {x δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hx1 : δ ≤ Int.fract x) (hx2 : Int.fract x ≤ 1 - δ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), Andrica.Vendor.e (x * (n : ℝ))‖ ≤ 1 / (2 * δ) := by
  let _ := hδ1
  set u := Int.fract x
  have he : ∀ n : ℕ, Andrica.Vendor.e (x * (n : ℝ)) = Andrica.Vendor.e (u * (n : ℝ)) := by
    intro n
    have hxn : x * (n : ℝ) = ((⌊x⌋ * (n : ℤ) : ℤ) : ℝ) + u * (n : ℝ) := by
      push_cast
      rw [← add_mul, Int.floor_add_fract]
    rw [hxn, Andrica.Vendor.e_add, Andrica.Vendor.Prelim.LS.e_int, one_mul]
  rw [Finset.sum_congr rfl (fun n _ => he n)]
  have hker := Andrica.Vendor.Prelim.LS.kernel_mul u M N
  rw [Andrica.Vendor.Prelim.LS.e_half_sub] at hker
  have hsin_cast : Complex.sin ((Real.pi : ℂ) * (u : ℂ)) = ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_sin]
  rw [hsin_cast] at hker
  have hnorm_mul : ‖∑ n ∈ Finset.Ioc M (M + N), Andrica.Vendor.e (u * (n : ℝ))‖ *
      (2 * |Real.sin (Real.pi * u)|) ≤ 2 := by
    have hnorm_eq : ‖2 * Complex.I * ((Real.sin (Real.pi * u) : ℝ) : ℂ)‖ =
        2 * |Real.sin (Real.pi * u)| := by
      rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm_eq, ← norm_mul, hker]
    calc ‖Andrica.Vendor.e (u * ↑(M + N) + u / 2) - Andrica.Vendor.e (u * ↑M + u / 2)‖
        ≤ ‖Andrica.Vendor.e (u * ↑(M + N) + u / 2)‖ + ‖Andrica.Vendor.e (u * ↑M + u / 2)‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by simp [Andrica.Vendor.norm_e]
      _ = 2 := by norm_num
  have hsin_lb : 2 * δ ≤ |Real.sin (Real.pi * u)| :=
    two_mul_le_abs_sin_pi_of_mem_Icc hδ0.le hx1 hx2
  have hsin_pos : 0 < |Real.sin (Real.pi * u)| := lt_of_lt_of_le (by positivity) hsin_lb
  have h1 : ‖∑ n ∈ Finset.Ioc M (M + N), Andrica.Vendor.e (u * (n : ℝ))‖ ≤
      1 / |Real.sin (Real.pi * u)| := by
    rw [le_div_iff₀ hsin_pos]
    linarith
  exact h1.trans (one_div_le_one_div_of_le (by positivity) hsin_lb)

private lemma e_sub_one_mul_cot {u : ℝ} (hsin : Real.sin (Real.pi * u) ≠ 0) :
    (Andrica.Vendor.e u - 1) *
      ((-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * u) / Real.sin (Real.pi * u) : ℝ) : ℂ)) = 1 := by
  have he_sub : Andrica.Vendor.e u - 1 =
      Andrica.Vendor.e (u / 2) * (Andrica.Vendor.e (u / 2) - Andrica.Vendor.e (-(u / 2))) := by
    rw [mul_sub, ← Andrica.Vendor.e_add, ← Andrica.Vendor.e_add]
    simp [add_halves, Andrica.Vendor.e_zero]
  have he_half : Andrica.Vendor.e (u / 2) =
      ((Real.cos (Real.pi * u) : ℝ) : ℂ) + ((Real.sin (Real.pi * u) : ℝ) : ℂ) * Complex.I := by
    unfold Andrica.Vendor.e
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((u / 2 : ℝ) : ℂ) = ((Real.pi * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he_sub, Andrica.Vendor.Prelim.LS.e_half_sub, he_half]
  have hsin_cast : Complex.sin ((Real.pi : ℂ) * (u : ℂ)) = ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_sin]
  rw [hsin_cast, Complex.ofReal_div]
  have hsinC : ((Real.sin (Real.pi * u) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hsc : ((Real.sin (Real.pi * u) : ℝ) : ℂ) ^ 2 + ((Real.cos (Real.pi * u) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * u)
  set s : ℂ := ((Real.sin (Real.pi * u) : ℝ) : ℂ)
  set c : ℂ := ((Real.cos (Real.pi * u) : ℝ) : ℂ)
  calc (c + s * Complex.I) * (2 * Complex.I * s) * (-1 / 2 - Complex.I / 2 * (c / s))
      = (c + s * Complex.I) * (-(s * Complex.I) - c * Complex.I ^ 2) := by
          field_simp
    _ = (c + s * Complex.I) * (c - s * Complex.I) := by
          rw [Complex.I_sq]; ring
    _ = c ^ 2 - s ^ 2 * Complex.I ^ 2 := by ring
    _ = s ^ 2 + c ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := hsc

/-- **T90.3 (Kusmin–Landau First-Derivative Exponential-Sum Inequality)**:
If `0 < δ ≤ 1 / 2`, `f : ℕ → ℝ` satisfies `δ ≤ f (n + 1) - f n ≤ 1 - δ` for all `n ∈ Finset.Ico A B`
and `f (n + 1) - f n ≤ f (n + 2) - f (n + 1)` for all `n ∈ Finset.Ico A (B - 1)`, then
`‖∑ n ∈ Finset.Ico A B, Andrica.Vendor.e (f n)‖ ≤ 2 / δ`. -/
theorem norm_sum_e_le_kusmin_landau (A B : ℕ) (f : ℕ → ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hmem : ∀ n ∈ Finset.Ico A B, δ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - δ)
    (hmono : ∀ n ∈ Finset.Ico A (B - 1), f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) :
    ‖∑ n ∈ Finset.Ico A B, Andrica.Vendor.e (f n)‖ ≤ 2 / δ := by
  by_cases hAB : B ≤ A + 1
  · calc ‖∑ n ∈ Finset.Ico A B, Andrica.Vendor.e (f n)‖
        ≤ ∑ n ∈ Finset.Ico A B, ‖Andrica.Vendor.e (f n)‖ := norm_sum_le _ _
      _ = ((Finset.Ico A B).card : ℝ) := by simp [Andrica.Vendor.norm_e]
      _ = ((B - A : ℕ) : ℝ) := by rw [Nat.card_Ico]
      _ ≤ 1 := by exact_mod_cast (by omega : B - A ≤ 1)
      _ ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
  · have hAltB : A < B := by omega
    have hA1ltB : A + 1 < B := by omega
    let Δ : ℕ → ℝ := fun n => f (n + 1) - f n
    let cot : ℝ → ℝ := fun u => Real.cos (Real.pi * u) / Real.sin (Real.pi * u)
    let c : ℕ → ℂ := fun n => 1 / (Andrica.Vendor.e (Δ n) - 1)
    have hsin_pos : ∀ {u : ℝ}, δ ≤ u → u ≤ 1 - δ → 0 < Real.sin (Real.pi * u) := by
      intro u hu1 hu2
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos Real.pi_pos (lt_of_lt_of_le hδ0 hu1)
      · nlinarith [Real.pi_pos]
    have hsin_lb : ∀ {u : ℝ}, δ ≤ u → u ≤ 1 - δ → 2 * δ ≤ Real.sin (Real.pi * u) := by
      intro u hu1 hu2
      have hs := hsin_pos hu1 hu2
      simpa [abs_of_pos hs] using two_mul_le_abs_sin_pi_of_mem_Icc hδ0.le hu1 hu2
    have hcot_eq : ∀ {u : ℝ}, δ ≤ u → u ≤ 1 - δ →
        1 / (Andrica.Vendor.e u - 1) = (-1 / 2 : ℂ) - (Complex.I / 2) * (cot u : ℂ) := by
      intro u hu1 hu2
      have hne : Real.sin (Real.pi * u) ≠ 0 := (hsin_pos hu1 hu2).ne'
      have hid := e_sub_one_mul_cot hne
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_right hid).symm
    have he_ne : ∀ n ∈ Finset.Ico A B, Andrica.Vendor.e (Δ n) - 1 ≠ 0 := by
      intro n hn
      have ⟨hu1, hu2⟩ := hmem n hn
      have hid := e_sub_one_mul_cot (hsin_pos hu1 hu2).ne'
      intro h0
      rw [h0, zero_mul] at hid
      exact zero_ne_one hid
    have hc_norm : ∀ n ∈ Finset.Ico A B, ‖c n‖ ≤ 1 / (4 * δ) := by
      intro n hn
      have ⟨hu1, hu2⟩ := hmem n hn
      have hs_lb : 2 * δ ≤ Real.sin (Real.pi * Δ n) := hsin_lb hu1 hu2
      have hs_pos : 0 < Real.sin (Real.pi * Δ n) := hsin_pos hu1 hu2
      have he_sub : Andrica.Vendor.e (Δ n) - 1 =
          Andrica.Vendor.e (Δ n / 2) * (2 * Complex.I * ((Real.sin (Real.pi * Δ n) : ℝ) : ℂ)) := by
        have hsin_cast : ((Real.sin (Real.pi * Δ n) : ℝ) : ℂ) =
            Complex.sin ((Real.pi : ℂ) * (Δ n : ℂ)) := by
          rw [← Complex.ofReal_mul, Complex.ofReal_sin]
        rw [hsin_cast, ← Andrica.Vendor.Prelim.LS.e_half_sub,
          mul_sub, ← Andrica.Vendor.e_add, ← Andrica.Vendor.e_add]
        simp [add_halves, Andrica.Vendor.e_zero]
      have hnorm_e_sub : ‖Andrica.Vendor.e (Δ n) - 1‖ = 2 * Real.sin (Real.pi * Δ n) := by
        rw [he_sub, norm_mul, Andrica.Vendor.norm_e, one_mul,
          norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      show ‖1 / (Andrica.Vendor.e (Δ n) - 1)‖ ≤ 1 / (4 * δ)
      rw [norm_div, norm_one, hnorm_e_sub]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcot_diff_nonneg : ∀ n ∈ Finset.Ico A (B - 1), 0 ≤ cot (Δ n) - cot (Δ (n + 1)) := by
      intro n hn
      have hn1 : n ∈ Finset.Ico A B := Finset.Ico_subset_Ico_right (Nat.sub_le B 1) hn
      have hn2 : n + 1 ∈ Finset.Ico A B := by
        simp only [Finset.mem_Ico] at hn ⊢; omega
      have ⟨hu1, hu2⟩ := hmem n hn1
      have ⟨hv1, hv2⟩ := hmem (n + 1) hn2
      have hs1 : 0 < Real.sin (Real.pi * Δ n) := hsin_pos hu1 hu2
      have hs2 : 0 < Real.sin (Real.pi * Δ (n + 1)) := hsin_pos hv1 hv2
      have hle : Δ n ≤ Δ (n + 1) := hmono n hn
      have hnum : 0 ≤ Real.sin (Real.pi * Δ (n + 1) - Real.pi * Δ n) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos]
      rw [Real.sin_sub] at hnum
      have hdiff : cot (Δ n) - cot (Δ (n + 1)) =
          (Real.sin (Real.pi * Δ (n + 1)) * Real.cos (Real.pi * Δ n) -
            Real.cos (Real.pi * Δ (n + 1)) * Real.sin (Real.pi * Δ n)) /
            (Real.sin (Real.pi * Δ n) * Real.sin (Real.pi * Δ (n + 1))) := by
        simp only [cot]
        field_simp
      rw [hdiff]
      exact div_nonneg hnum (mul_pos hs1 hs2).le
    have hc_diff_norm : ∀ n ∈ Finset.Ico A (B - 1),
        ‖c (n + 1) - c n‖ = (1 / 2) * (cot (Δ n) - cot (Δ (n + 1))) := by
      intro n hn
      have hn1 : n ∈ Finset.Ico A B := Finset.Ico_subset_Ico_right (Nat.sub_le B 1) hn
      have hn2 : n + 1 ∈ Finset.Ico A B := by
        simp only [Finset.mem_Ico] at hn ⊢; omega
      have ⟨hu1, hu2⟩ := hmem n hn1
      have ⟨hv1, hv2⟩ := hmem (n + 1) hn2
      have hc1 : c n = (-1 / 2 : ℂ) - (Complex.I / 2) * (cot (Δ n) : ℂ) := hcot_eq hu1 hu2
      have hc2 : c (n + 1) = (-1 / 2 : ℂ) - (Complex.I / 2) * (cot (Δ (n + 1)) : ℂ) := hcot_eq hv1 hv2
      have hsub : c (n + 1) - c n = (Complex.I / 2) * ((cot (Δ n) - cot (Δ (n + 1)) : ℝ) : ℂ) := by
        rw [hc1, hc2]; push_cast; ring
      rw [hsub, norm_mul, norm_div, Complex.norm_I, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hcot_diff_nonneg n hn)]
    let g : ℕ → ℂ := fun j =>
      if A ≤ j then Andrica.Vendor.e (f (j + 1)) - Andrica.Vendor.e (f j) else 0
    have hsum_eq : ∑ n ∈ Finset.Ico A B, Andrica.Vendor.e (f n) =
        ∑ n ∈ Finset.Ico A B, c n • g n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hAn : A ≤ n := (Finset.mem_Ico.mp hn).1
      simp only [g, hAn, ↓reduceIte, smul_eq_mul]
      have hf : f (n + 1) = f n + Δ n := by simp [Δ]
      rw [hf, Andrica.Vendor.e_add]
      have hne := he_ne n hn
      have : Andrica.Vendor.e (f n) * Andrica.Vendor.e (Δ n) - Andrica.Vendor.e (f n) =
          Andrica.Vendor.e (f n) * (Andrica.Vendor.e (Δ n) - 1) := by ring
      rw [this]
      simp only [c]
      field_simp
    rw [hsum_eq, Finset.sum_Ico_by_parts c g hAltB]
    have hG : ∀ k, A ≤ k → ∑ j ∈ Finset.range k, g j = Andrica.Vendor.e (f k) - Andrica.Vendor.e (f A) := by
      intro k hk
      rw [← Finset.sum_range_add_sum_Ico g hk]
      have hzero : ∑ j ∈ Finset.range A, g j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjA : ¬ (A ≤ j) := by simp only [Finset.mem_range] at hj; omega
        simp [g, hjA]
      rw [hzero, zero_add]
      have hcongr : ∑ j ∈ Finset.Ico A k, g j =
          ∑ j ∈ Finset.Ico A k, (Andrica.Vendor.e (f (j + 1)) - Andrica.Vendor.e (f j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [g, (Finset.mem_Ico.mp hj).1]
      rw [hcongr, Finset.sum_Ico_eq_sub _ hk, Finset.sum_range_sub (fun j => Andrica.Vendor.e (f j)) k,
        Finset.sum_range_sub (fun j => Andrica.Vendor.e (f j)) A]
      ring
    have hGA : ∑ j ∈ Finset.range A, g j = 0 := by
      rw [hG A le_rfl, sub_self]
    have hG_norm : ∀ k, A ≤ k → ‖∑ j ∈ Finset.range k, g j‖ ≤ 2 := by
      intro k hk
      rw [hG k hk]
      calc ‖Andrica.Vendor.e (f k) - Andrica.Vendor.e (f A)‖
          ≤ ‖Andrica.Vendor.e (f k)‖ + ‖Andrica.Vendor.e (f A)‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp [Andrica.Vendor.norm_e]
        _ = 2 := by norm_num
    rw [hGA, smul_zero, sub_zero]
    have hcot_tel : ∑ n ∈ Finset.Ico A (B - 1), (cot (Δ n) - cot (Δ (n + 1))) =
        cot (Δ A) - cot (Δ (B - 1)) := by
      have hAB1 : A ≤ B - 1 := by omega
      rw [Finset.sum_Ico_eq_sub _ hAB1,
        Finset.sum_range_sub' (fun n => cot (Δ n)) (B - 1),
        Finset.sum_range_sub' (fun n => cot (Δ n)) A]
      ring
    have hcot_bd : ∀ {u : ℝ}, δ ≤ u → u ≤ 1 - δ → |cot u| ≤ 1 / (2 * δ) := by
      intro u hu1 hu2
      have hs_lb : 2 * δ ≤ |Real.sin (Real.pi * u)| :=
        two_mul_le_abs_sin_pi_of_mem_Icc hδ0.le hu1 hu2
      simp only [cot, abs_div]
      calc |Real.cos (Real.pi * u)| / |Real.sin (Real.pi * u)|
          ≤ 1 / |Real.sin (Real.pi * u)| :=
            div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by positivity) hs_lb
    have hB1_mem : B - 1 ∈ Finset.Ico A B := by simp only [Finset.mem_Ico]; omega
    have hA_mem : A ∈ Finset.Ico A B := by simp only [Finset.mem_Ico]; omega
    have hcB1 : ‖c (B - 1)‖ ≤ 1 / (4 * δ) := hc_norm (B - 1) hB1_mem
    have hcotA : cot (Δ A) ≤ 1 / (2 * δ) :=
      (le_abs_self _).trans (hcot_bd (hmem A hA_mem).1 (hmem A hA_mem).2)
    have hcotB1 : -cot (Δ (B - 1)) ≤ 1 / (2 * δ) :=
      (neg_le_abs _).trans (hcot_bd (hmem (B - 1) hB1_mem).1 (hmem (B - 1) hB1_mem).2)
    calc ‖c (B - 1) • (∑ j ∈ Finset.range B, g j) -
          ∑ n ∈ Finset.Ico A (B - 1), (c (n + 1) - c n) • (∑ j ∈ Finset.range (n + 1), g j)‖
        ≤ ‖c (B - 1) • (∑ j ∈ Finset.range B, g j)‖ +
          ‖∑ n ∈ Finset.Ico A (B - 1), (c (n + 1) - c n) • (∑ j ∈ Finset.range (n + 1), g j)‖ :=
            norm_sub_le _ _
      _ ≤ ‖c (B - 1)‖ * ‖∑ j ∈ Finset.range B, g j‖ +
          ∑ n ∈ Finset.Ico A (B - 1), ‖(c (n + 1) - c n) • (∑ j ∈ Finset.range (n + 1), g j)‖ := by
            gcongr
            · rw [smul_eq_mul, norm_mul]
            · exact norm_sum_le _ _
      _ ≤ ‖c (B - 1)‖ * 2 + ∑ n ∈ Finset.Ico A (B - 1), ‖c (n + 1) - c n‖ * 2 := by
            refine add_le_add ?_ (Finset.sum_le_sum fun n hn => ?_)
            · exact mul_le_mul_of_nonneg_left (hG_norm B hAltB.le) (norm_nonneg _)
            · rw [smul_eq_mul, norm_mul]
              exact mul_le_mul_of_nonneg_left
                (hG_norm (n + 1) (by simp only [Finset.mem_Ico] at hn; omega)) (norm_nonneg _)
      _ = 2 * ‖c (B - 1)‖ + 2 * ∑ n ∈ Finset.Ico A (B - 1), ‖c (n + 1) - c n‖ := by
            rw [← Finset.sum_mul]; ring
      _ = 2 * ‖c (B - 1)‖ + (cot (Δ A) - cot (Δ (B - 1))) := by
            rw [Finset.sum_congr rfl (fun n hn => hc_diff_norm n hn), ← Finset.mul_sum, hcot_tel]
            ring
      _ ≤ 2 * (1 / (4 * δ)) + (1 / (2 * δ) + 1 / (2 * δ)) := by linarith
      _ ≤ 2 / δ := by
            have : (2 * (1 / (4 * δ)) + (1 / (2 * δ) + 1 / (2 * δ))) = (3 / 2) / δ := by
              field_simp; ring
            rw [this]
            exact div_le_div_of_nonneg_right (by norm_num) hδ0.le

end Andrica
