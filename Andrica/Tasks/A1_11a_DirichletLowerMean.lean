import Andrica.Vendor.HilbertReal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Task `A1_01` — Montgomery–Vaughan Mean Value Theorem for Dirichlet Polynomials

Isolated Neon proof task (`Andrica/Tasks/A1_01_DirichletPolyMVT.lean`).
Read `Andrica/Vendor/HilbertReal.lean` (`hform`, `hilbert_weighted`) and
`Andrica/DirichletPolyL2.lean` (`Complex.reCLM.intervalIntegral_comp_comm`) first!

Proves Montgomery–Vaughan's classical continuous mean value theorem for finite Dirichlet
polynomials directly from the Apache-2.0 vendored weighted Hilbert inequality
`Andrica.Vendor.Prelim.Hilbert.hilbert_weighted`:
1. `log_spacing_inv_succ_le`: for `1 ≤ n`, `1 ≤ m`, `n ≠ m`,
   `1 / ((n : ℝ) + 1) ≤ |Real.log n - Real.log m|`.
2. `dirichletPoly_integral_norm_sq_le_weighted`:
   `∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ)^(-(t : ℂ) * I)‖^2 ≤ ∑ n ∈ Finset.Icc 1 N, (T + 3 * Real.pi * ((n : ℝ) + 1)) * ‖a n‖^2`.
3. `dirichletPoly_integral_norm_sq_le`:
   `∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ)^(-(t : ℂ) * I)‖^2 ≤ (T + 20 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖^2`.
4. `dirichletPoly_integral_shift_norm_sq_le`: shifted interval `t₀..(t₀ + T)` version.

### Exact Blueprint
- For `1 ≤ n`: `(n : ℂ) ^ (-(t : ℂ) * Complex.I) = Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))`
  (via `Complex.cpow_def_of_ne_zero` + `Complex.ofReal_log`).
- Expand `‖∑ n, a n * n^(-it)‖^2 = (∑ n, ∑ m, starRingEnd ℂ (a n) * a m * exp((t : ℂ) * I * (log n - log m))).re`.
- Pull `.re` outside `intervalIntegral` via `Complex.reCLM.intervalIntegral_comp_comm` and swap finite sums via `intervalIntegral.integral_finset_sum`.
- Diagonal `n = m`: `∫ t in 0..T, ‖a n‖^2 = T * ‖a n‖^2`.
- Off-diagonal `n ≠ m`: integrate `exp((t : ℂ) * I * ω)` on `0..T` via `intervalIntegral.integral_eq_sub_of_hasDerivAt` to get `(exp(T*I*log n) * exp(-T*I*log m) - 1) / (I * (log n - log m))`.
- Set `S := (Finset.Icc 1 N).image (fun n : ℕ ↦ Real.log (n : ℝ))`, `δ x := 1 / (Real.exp x + 1)` (so `δ (Real.log n) = 1 / ((n : ℝ) + 1)`), and apply `Andrica.Vendor.Prelim.Hilbert.hilbert_weighted` twice (at `t = T` and `t = 0`), using `2 * 4.66 = 9.32 ≤ 3 * Real.pi` (`Real.pi_gt_d4`) and `3 * Real.pi * (n + 1) ≤ 20 * N` (`Real.pi_lt_d4`).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica.Tasks.A1_11a

open Complex Finset

/-- **A1_01.1 (Logarithmic Frequency Separation for Positive Integers)**:
For distinct `n, m ≥ 1`, `|log n - log m| ≥ 1 / (n + 1)`. -/
theorem log_spacing_inv_succ_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    1 / ((n : ℝ) + 1) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · have hm_ge : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hm_ge
    have hlog_div : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
      rw [← Real.log_div (by positivity) hn_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / (n : ℝ)) (by positivity)
      have heq : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
        field_simp [hn_pos.ne']
        ring
      linarith
    have habs : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    exact le_trans hlog_div habs
  · exact absurd rfl hne
  · have hm_le : (m : ℝ) ≤ (n : ℝ) - 1 := by
      have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hlog_div : 1 / ((n : ℝ) + 1) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hn_pos.ne' hm_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (x := (n : ℝ) / (m : ℝ)) (by positivity)
      have h2 : (m : ℝ) / (n : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right hm_le hn_pos.le
      have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (by linarith)
      have h4 : 1 / (n : ℝ) = 1 - ((n : ℝ) - 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      rw [inv_div] at h1
      linarith
    exact le_trans hlog_div (le_abs_self _)

private lemma cpow_neg_ofReal_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [hlog]
  congr 1
  ring

/-- Weighted absolute error about the diagonal in the Montgomery–Vaughan mean value theorem. -/
theorem dirichletPoly_integral_norm_sq_abs_sub_le_weighted {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) (a : ℕ → ℂ) :
    |(∫ t in (0 : ℝ)..T,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
      ∑ n ∈ Finset.Icc 1 N, T * ‖a n‖ ^ 2| ≤
      ∑ n ∈ Finset.Icc 1 N, 3 * Real.pi * ((n : ℝ) + 1) * ‖a n‖ ^ 2 := by
  classical
  have _ := hT
  let I : Finset ℕ := Finset.Icc 1 N
  let G : ℝ → ℂ := fun t ↦
    ∑ n ∈ I, a n * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
  have hFG : ∀ t : ℝ,
      (∑ n ∈ I, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) = G t := by
    intro t
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [cpow_neg_ofReal_mul_I (Finset.mem_Icc.mp hn).1 t]
  let H : ℕ → ℕ → ℝ → ℂ := fun n m t ↦
    (starRingEnd ℂ (a n) * a m) *
      Complex.exp ((t : ℂ) * Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ))
  have hH_cont : ∀ n m : ℕ, Continuous (H n m) := by
    intro n m
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact (Complex.continuous_ofReal.mul continuous_const).mul continuous_const
  have hG_sq : ∀ t : ℝ, ‖G t‖ ^ 2 = (∑ n ∈ I, ∑ m ∈ I, H n m t).re := by
    intro t
    have h1 : ((‖G t‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (G t) * G t := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    have h2 : starRingEnd ℂ (G t) * G t = ∑ n ∈ I, ∑ m ∈ I, H n m t := by
      dsimp [G]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul]
      have hconj_exp :
          starRingEnd ℂ (Complex.exp (-(t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) =
            Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        rw [map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hconj_exp]
      have hexp_mul :
          Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
              Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) =
            Complex.exp ((t : ℂ) * Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp [H]
      calc (starRingEnd ℂ (a n) * Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) *
            (a m * Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)))
          = (starRingEnd ℂ (a n) * a m) *
              (Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
                Complex.exp (-(t : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ))) := by ring
        _ = (starRingEnd ℂ (a n) * a m) *
              Complex.exp ((t : ℂ) * Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ)) := by
            rw [hexp_mul]
    calc ‖G t‖ ^ 2 = ((‖G t‖ ^ 2 : ℝ) : ℂ).re := rfl
      _ = (∑ n ∈ I, ∑ m ∈ I, H n m t).re := by rw [h1, h2]
  have hcont_sum : ∀ {s : Finset ℕ} {f : ℕ → ℝ → ℂ}, (∀ k ∈ s, Continuous (f k)) →
      Continuous (fun t : ℝ ↦ ∑ k ∈ s, f k t) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun t : ℝ ↦ ∑ k ∈ insert a s, f k t) = fun t : ℝ ↦ f a t + ∑ k ∈ s, f k t := by
        ext t; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  have hH_sum_int : IntervalIntegrable (fun t : ℝ ↦ ∑ n ∈ I, ∑ m ∈ I, H n m t)
      MeasureTheory.volume 0 T :=
    (hcont_sum fun n _ ↦ hcont_sum fun m _ ↦ hH_cont n m).intervalIntegrable 0 T
  have hint_eq :
      (∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ I, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
        (∑ n ∈ I, ∑ m ∈ I, ∫ t in (0 : ℝ)..T, H n m t).re := by
    rw [intervalIntegral.integral_congr fun t _ ↦ by rw [hFG t, hG_sq t]]
    change (∫ t in (0 : ℝ)..T, Complex.reCLM (∑ n ∈ I, ∑ m ∈ I, H n m t)) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm hH_sum_int]
    refine congrArg Complex.re ?_
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      (hcont_sum fun m _ ↦ hH_cont n m).intervalIntegrable 0 T]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact intervalIntegral.integral_finsetSum fun m _ ↦ (hH_cont n m).intervalIntegrable 0 T
  let J : ℕ → ℕ → ℂ := fun n m ↦ ∫ t in (0 : ℝ)..T, H n m t
  have hsplit_sum :
      (∑ n ∈ I, ∑ m ∈ I, J n m) =
        (∑ n ∈ I, J n n) + ∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m := by
    have hinner : ∀ n ∈ I, (∑ m ∈ I, J n m) = J n n + ∑ m ∈ I, if n = m then 0 else J n m := by
      intro n hn
      have h1 : J n n = ∑ m ∈ I, if n = m then J n m else 0 := by
        rw [Finset.sum_ite_eq, ite_eq_left hn]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hdiag : (∑ n ∈ I, J n n).re = ∑ n ∈ I, T * ‖a n‖ ^ 2 := by
    have hterm : ∀ n : ℕ, J n n = ((T * ‖a n‖ ^ 2 : ℝ) : ℂ) := by
      intro n
      have hHnn : ∀ t : ℝ, H n n t = ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
        intro t
        dsimp [H]
        rw [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          mul_comm (starRingEnd ℂ (a n)), Complex.mul_conj', ← Complex.ofReal_pow]
      dsimp [J]
      rw [intervalIntegral.integral_congr fun t _ ↦ hHnn t, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul, ← Complex.ofReal_mul]
    simp_rw [hterm]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ rfl
  let wT_nat : ℕ → ℂ := fun n ↦
    a n * Complex.exp (-(T : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
  let w0_nat : ℕ → ℂ := fun n ↦ a n
  have hoff_term : ∀ n ∈ I, ∀ m ∈ I, n ≠ m →
      J n m = -Complex.I *
        ((starRingEnd ℂ (wT_nat n) * wT_nat m - starRingEnd ℂ (w0_nat n) * w0_nat m) /
          ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ)) := by
    intro n hn m hm hne
    let ω : ℝ := Real.log (n : ℝ) - Real.log (m : ℝ)
    have hω_ne_r : ω ≠ 0 := by
      have hsp := log_spacing_inv_succ_le (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1 hne
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      intro h0
      dsimp [ω] at h0
      rw [h0, abs_zero] at hsp
      linarith
    have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne_r
    have hc_ne : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hω_ne
    let P : ℝ → ℂ := fun t ↦
      (starRingEnd ℂ (a n) * a m) *
        (Complex.exp ((t : ℂ) * (Complex.I * (ω : ℂ))) / (Complex.I * (ω : ℂ)))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt P (H n m t) t := by
      intro t _
      have ht : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * (Complex.I * (ω : ℂ)))
          (Complex.I * (ω : ℂ)) t := by
        simpa using ht.mul_const (Complex.I * (ω : ℂ))
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * (Complex.I * (ω : ℂ))))
          (Complex.exp ((t : ℂ) * (Complex.I * (ω : ℂ))) * (Complex.I * (ω : ℂ))) t :=
        hlin.cexp
      have hdiv : HasDerivAt
          (fun x : ℝ ↦ Complex.exp ((x : ℂ) * (Complex.I * (ω : ℂ))) / (Complex.I * (ω : ℂ)))
          (Complex.exp ((t : ℂ) * (Complex.I * (ω : ℂ)))) t := by
        simpa [mul_div_cancel_right₀ _ hc_ne] using hexp.div_const (Complex.I * (ω : ℂ))
      have hmul := hdiv.const_mul (starRingEnd ℂ (a n) * a m)
      convert hmul using 1
      dsimp [H, ω]
      ring_nf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hH_cont n m).intervalIntegrable 0 T)
    change J n m = _
    dsimp [J]
    rw [hftc]
    have hP0 : P 0 = (starRingEnd ℂ (w0_nat n) * w0_nat m) / (Complex.I * (ω : ℂ)) := by
      dsimp [P, w0_nat]
      rw [zero_mul, Complex.exp_zero, mul_one_div]
    have hPT : P T = (starRingEnd ℂ (wT_nat n) * wT_nat m) / (Complex.I * (ω : ℂ)) := by
      dsimp [P, wT_nat]
      rw [map_mul]
      have hconj_exp :
          starRingEnd ℂ (Complex.exp (-(T : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) =
            Complex.exp ((T : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        rw [map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hconj_exp]
      have hexp_split :
          Complex.exp ((T : ℂ) * (Complex.I * (ω : ℂ))) =
            Complex.exp ((T : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
              Complex.exp (-(T : ℂ) * Complex.I * (Real.log (m : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp [ω]
        push_cast
        ring
      rw [hexp_split]
      ring
    rw [hPT, hP0]
    have hI_inv : ∀ z : ℂ, z / (Complex.I * (ω : ℂ)) = -Complex.I * (z / (ω : ℂ)) := by
      intro z
      rw [div_eq_iff hc_ne]
      have hII : (-Complex.I) * Complex.I = (1 : ℂ) := by
        rw [neg_mul, Complex.I_mul_I, neg_neg]
      calc z = 1 * z := (one_mul z).symm
        _ = ((-Complex.I) * Complex.I) * ((z / (ω : ℂ)) * (ω : ℂ)) := by
            rw [hII, div_mul_cancel₀ z hω_ne]
        _ = -Complex.I * (z / (ω : ℂ)) * (Complex.I * (ω : ℂ)) := by ring
    rw [← sub_div, hI_inv]
  let S : Finset ℝ := I.image (fun n : ℕ ↦ Real.log (n : ℝ))
  have hlog_inj : Set.InjOn (fun n : ℕ ↦ Real.log (n : ℝ)) (I : Set ℕ) := by
    intro n hn m hm hEq
    dsimp only at hEq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    have hcast : (n : ℝ) = (m : ℝ) := by
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
        _ = Real.exp (Real.log (m : ℝ)) := by rw [hEq]
        _ = (m : ℝ) := Real.exp_log hm_pos
    exact Nat.cast_injective hcast
  let wT : ℝ → ℂ := fun x ↦ ∑ n ∈ I, if Real.log (n : ℝ) = x then wT_nat n else 0
  let w0 : ℝ → ℂ := fun x ↦ ∑ n ∈ I, if Real.log (n : ℝ) = x then w0_nat n else 0
  have hwT_eval : ∀ n ∈ I, wT (Real.log (n : ℝ)) = wT_nat n := by
    intro n hn
    dsimp [wT]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hne_log : Real.log (k : ℝ) ≠ Real.log (n : ℝ) := fun h ↦ hkn (hlog_inj hk hn h)
      simp [hne_log]
    · intro hnot
      exact absurd hn hnot
  have hw0_eval : ∀ n ∈ I, w0 (Real.log (n : ℝ)) = w0_nat n := by
    intro n hn
    dsimp [w0]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hne_log : Real.log (k : ℝ) ≠ Real.log (n : ℝ) := fun h ↦ hkn (hlog_inj hk hn h)
      simp [hne_log]
    · intro hnot
      exact absurd hn hnot
  have hoff_eq :
      (∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m) =
        -Complex.I *
          (Andrica.Vendor.Prelim.Hilbert.hform S wT -
            Andrica.Vendor.Prelim.Hilbert.hform S w0) := by
    have h1 :
        (∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m) =
          -Complex.I *
            ((∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else
                starRingEnd ℂ (wT_nat n) * wT_nat m /
                  ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ)) -
              (∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else
                starRingEnd ℂ (w0_nat n) * w0_nat m /
                  ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases hnm : n = m
      · simp [hnm]
      · simp only [ite_eq_right hnm]
        rw [hoff_term n hn m hm hnm]
        ring
    have hformT :
        Andrica.Vendor.Prelim.Hilbert.hform S wT =
          ∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else
            starRingEnd ℂ (wT_nat n) * wT_nat m /
              ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) := by
      dsimp [Andrica.Vendor.Prelim.Hilbert.hform, S]
      rw [Finset.sum_image (fun n hn m hm h ↦ hlog_inj hn hm h)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.sum_image (fun m hm k hk h ↦ hlog_inj hm hk h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases hnm : n = m
      · subst hnm; simp
      · have hne_log : Real.log (n : ℝ) ≠ Real.log (m : ℝ) := fun h ↦ hnm (hlog_inj hn hm h)
        simp only [ite_eq_right hnm, ite_eq_right hne_log, hwT_eval n hn, hwT_eval m hm]
    have hform0 :
        Andrica.Vendor.Prelim.Hilbert.hform S w0 =
          ∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else
            starRingEnd ℂ (w0_nat n) * w0_nat m /
              ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) := by
      dsimp [Andrica.Vendor.Prelim.Hilbert.hform, S]
      rw [Finset.sum_image (fun n hn m hm h ↦ hlog_inj hn hm h)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.sum_image (fun m hm k hk h ↦ hlog_inj hm hk h)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      by_cases hnm : n = m
      · subst hnm; simp
      · have hne_log : Real.log (n : ℝ) ≠ Real.log (m : ℝ) := fun h ↦ hnm (hlog_inj hn hm h)
        simp only [ite_eq_right hnm, ite_eq_right hne_log, hw0_eval n hn, hw0_eval m hm]
    rw [h1, hformT, hform0]
  let δ : ℝ → ℝ := fun x ↦ 1 / (Real.exp x + 1)
  have hδ_pos : ∀ y ∈ S, 0 < δ y := fun y _ ↦ by dsimp [δ]; positivity
  have hsep : ∀ y ∈ S, ∀ z ∈ S, z ≠ y → δ y ≤ |y - z| := by
    intro y hy z hz hzy
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    have hnm : n ≠ m := fun h ↦ hzy (by rw [h])
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp [δ]
    rw [Real.exp_log hn_pos]
    exact log_spacing_inv_succ_le hn1 hm1 hnm
  have hhilbT := Andrica.Vendor.Prelim.Hilbert.hilbert_weighted S δ hδ_pos hsep wT
  have hhilb0 := Andrica.Vendor.Prelim.Hilbert.hilbert_weighted S δ hδ_pos hsep w0
  have hsumT :
      (∑ x ∈ S, ‖wT x‖ ^ 2 / δ x) = ∑ n ∈ I, ((n : ℝ) + 1) * ‖a n‖ ^ 2 := by
    dsimp [S]
    rw [Finset.sum_image (fun n hn m hm h ↦ hlog_inj hn hm h)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [hwT_eval n hn]
    have hnormT : ‖wT_nat n‖ = ‖a n‖ := by
      dsimp [wT_nat]
      rw [norm_mul, show -(T : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
          ((-T * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hδn : δ (Real.log (n : ℝ)) = 1 / ((n : ℝ) + 1) := by
      dsimp [δ]
      rw [Real.exp_log hn_pos]
    rw [hnormT, hδn, div_eq_mul_inv, one_div, inv_inv, mul_comm]
  have hsum0 :
      (∑ x ∈ S, ‖w0 x‖ ^ 2 / δ x) = ∑ n ∈ I, ((n : ℝ) + 1) * ‖a n‖ ^ 2 := by
    dsimp [S]
    rw [Finset.sum_image (fun n hn m hm h ↦ hlog_inj hn hm h)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [hw0_eval n hn]
    have hδn : δ (Real.log (n : ℝ)) = 1 / ((n : ℝ) + 1) := by
      dsimp [δ]
      rw [Real.exp_log hn_pos]
    dsimp [w0_nat]
    rw [hδn, div_eq_mul_inv, one_div, inv_inv, mul_comm]
  have hoff_bound :
      |(∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m).re| ≤
        ∑ n ∈ I, (3 * Real.pi * ((n : ℝ) + 1)) * ‖a n‖ ^ 2 := by
    have hre : |(∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m).re| ≤
        ‖∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m‖ := Complex.abs_re_le_norm _
    have hnorm : ‖∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m‖ ≤
        9.32 * ∑ n ∈ I, ((n : ℝ) + 1) * ‖a n‖ ^ 2 := by
      rw [hoff_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
      calc ‖Andrica.Vendor.Prelim.Hilbert.hform S wT -
              Andrica.Vendor.Prelim.Hilbert.hform S w0‖
          ≤ ‖Andrica.Vendor.Prelim.Hilbert.hform S wT‖ +
              ‖Andrica.Vendor.Prelim.Hilbert.hform S w0‖ := norm_sub_le _ _
        _ ≤ 4.66 * (∑ x ∈ S, ‖wT x‖ ^ 2 / δ x) + 4.66 * (∑ x ∈ S, ‖w0 x‖ ^ 2 / δ x) :=
            add_le_add hhilbT hhilb0
        _ = 9.32 * ∑ n ∈ I, ((n : ℝ) + 1) * ‖a n‖ ^ 2 := by
            rw [hsumT, hsum0]; ring
    have hpi : (9.32 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_d4]
    have hsum_nonneg : 0 ≤ ∑ n ∈ I, ((n : ℝ) + 1) * ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
    calc |(∑ n ∈ I, ∑ m ∈ I, if n = m then 0 else J n m).re|
        ≤ 9.32 * ∑ n ∈ I, ((n : ℝ) + 1) * ‖a n‖ ^ 2 := hre.trans hnorm
      _ ≤ (3 * Real.pi) * ∑ n ∈ I, ((n : ℝ) + 1) * ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpi hsum_nonneg
      _ = ∑ n ∈ I, (3 * Real.pi * ((n : ℝ) + 1)) * ‖a n‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hint_eq, hsplit_sum, Complex.add_re, hdiag, add_sub_cancel_left]
  exact hoff_bound

/-- **A1_01.2 (Weighted Montgomery–Vaughan Mean Value Theorem for Dirichlet Polynomials)**:
For `0 ≤ T`, `N : ℕ`, and arbitrary complex coefficients `a : ℕ → ℂ`,
`∫_0^T ‖∑_{n=1}^N a_n n^{-it}‖^2 dt ≤ ∑_{n=1}^N (T + 3π(n + 1)) ‖a_n‖^2`. -/
theorem dirichletPoly_integral_norm_sq_le_weighted {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (a : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..T,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, (T + 3 * Real.pi * ((n : ℝ) + 1)) * ‖a n‖ ^ 2 := by
  have h := (abs_le.mp (dirichletPoly_integral_norm_sq_abs_sub_le_weighted hT N a)).2
  simpa only [add_mul, Finset.sum_add_distrib] using (sub_le_iff_le_add'.mp h)

/-- Uniform absolute mean-square error for a polynomial of length at most `N`. -/
theorem dirichletPoly_integral_norm_sq_abs_sub_le {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (a : ℕ → ℂ) :
    |(∫ t in (0 : ℝ)..T,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
      T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
      20 * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (dirichletPoly_integral_norm_sq_abs_sub_le_weighted hT N a).trans ?_
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hn_succ : (n : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hn1 hnN
    have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    linarith
  have hpi : 3 * Real.pi * ((n : ℝ) + 1) ≤ 20 * (N : ℝ) := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc 3 * Real.pi * ((n : ℝ) + 1)
        ≤ 3 * 3.1416 * (2 * (N : ℝ)) := by
          gcongr
      _ = 18.8496 * (N : ℝ) := by ring
      _ ≤ 20 * (N : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hpi (sq_nonneg _)

/-- **A1_01.3 (Uniform Montgomery–Vaughan Mean Value Theorem for Dirichlet Polynomials)**:
For `0 ≤ T`, `N : ℕ`, and `a : ℕ → ℂ`,
`∫_0^T ‖∑_{n=1}^N a_n n^{-it}‖^2 dt ≤ (T + 20 N) ∑_{n=1}^N ‖a_n‖^2`. -/
theorem dirichletPoly_integral_norm_sq_le {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (a : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..T,
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      (T + 20 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have h := (abs_le.mp (dirichletPoly_integral_norm_sq_abs_sub_le hT N a)).2
  simpa only [add_mul] using (sub_le_iff_le_add'.mp h)

/-- The absolute mean-square error is uniform over translations of the integration interval. -/
theorem dirichletPoly_integral_shift_norm_sq_abs_sub_le (t₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) (a : ℕ → ℂ) :
    |(∫ t in t₀..(t₀ + T),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
      T * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2| ≤
      20 * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  let b : ℕ → ℂ := fun n ↦ a n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I)
  have hcomp :
      (∫ t in t₀..(t₀ + T),
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t + t₀ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
      t₀ (a := (0 : ℝ)) (b := T)
    rw [zero_add, add_comm T t₀] at hc
    exact hc.symm
  have h_pt : ∀ t : ℝ,
      (∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t + t₀ : ℝ) : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro t
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [cpow_neg_ofReal_mul_I hn1 (t + t₀), cpow_neg_ofReal_mul_I hn1 t]
    dsimp [b]
    rw [cpow_neg_ofReal_mul_I hn1 t₀, mul_assoc (a n), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hshift :
      (∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-((t + t₀ : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
        ∫ t in (0 : ℝ)..T,
          ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [h_pt t]
  have hb_norm :
      (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp [b]
    rw [cpow_neg_ofReal_mul_I hn1 t₀, norm_mul,
      show -(t₀ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ) =
        ((-t₀ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hcomp, hshift, ← hb_norm]
  exact dirichletPoly_integral_norm_sq_abs_sub_le hT N b

/-- **A1_01.4 (Shifted-Interval Montgomery–Vaughan Mean Value Theorem)**:
For any `t₀ : ℝ`, `0 ≤ T`, `N : ℕ`, and `a : ℕ → ℂ`,
`∫_{t₀}^{t₀ + T} ‖∑_{n=1}^N a_n n^{-it}‖^2 dt ≤ (T + 20 N) ∑_{n=1}^N ‖a_n‖^2`. -/
theorem dirichletPoly_integral_shift_norm_sq_le (t₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (a : ℕ → ℂ) :
    ∫ t in t₀..(t₀ + T),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      (T + 20 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have h := (abs_le.mp (dirichletPoly_integral_shift_norm_sq_abs_sub_le t₀ hT N a)).2
  simpa only [add_mul] using (sub_le_iff_le_add'.mp h)

/-- Lower mean-square bound on an arbitrary translated interval of nonnegative length. -/
theorem dirichletPoly_integral_shift_norm_sq_ge (t₀ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) (a : ℕ → ℂ) :
    (T - 20 * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤
      ∫ t in t₀..(t₀ + T),
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
  have h := (abs_le.mp (dirichletPoly_integral_shift_norm_sq_abs_sub_le t₀ hT N a)).1
  rw [sub_mul]
  linarith

end Andrica.Tasks.A1_11a
