import Andrica.CriticalLineZeroSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Task `T203` — Exact Spectral `s`-Derivative of `secondDiffKernel` & `O((log p)^2 / √p)`-Threshold Centered Quadratic-Log Fejér Gateway

Isolated Neon proof task (`Andrica/Tasks/T203_CenteredLogMomentFejerKernelIdentity.lean`).
Read `Andrica/SecondDiffKernel.lean` (`secondDiffKernel`),
`Andrica/GuinandWeil.lean` (`fejerTentWeight`), and
`Andrica/CriticalLineZeroSum.lean` (`lines 540–630` for the prime-power Fejér-tent bound!) first!

Gate-0 verified with **`0` violations** (`v_deriv = 0`) in `research/scratch/wave40_gate0_t200_t203.py`
and `research/scratch/wave39_coupled_lam2_and_onesided_harman_audit.py`:
1. Proves the exact complex `s`-derivative of `secondDiffKernel x h s` (the double-pole residue kernel for
   `(ζ'/ζ)'(s)` and `(-ζ'/ζ)^2(s)` at critical-line zeros!),
2. Proves pointwise nonnegativity and non-prime-power vanishing of the centered quadratic-log Fejér tent
   `Λ(m) * (log(m / (p + h)))^2 * fejerTentWeight p h m`,
3. Proves `(log(m / (p + h)))^2 ≤ 4 * (h / p)^2` across `m ∈ (⌊p⌋₊, ⌊p + 2 * h⌋₊]`, suppressing prime-power `q^k` (`k ≥ 2`)
   contamination by `4 * (h / p)^2 ≍ 4 / p` (`down to O((log p)^2 / √p) = o(1)`!) and yielding a sub-unit-threshold
   `AndricaAt n` criterion!

### Exact Step-by-Step Proof Blueprint:
1. **`T203.1` (`hasDerivAt_secondDiffKernel`)**:
   For `0 < x`, `0 ≤ h`, `s ≠ 0`, `s + 1 ≠ 0`:
   - For any `y > 0`, `((y : ℝ) : ℂ) ∈ Complex.slitPlane` (`Complex.ofReal_mem_slitPlane.mpr hy`) and `y ≠ 0`,
     so `HasDerivAt (fun w : ℂ ↦ (y : ℂ) ^ (w + 1)) ((y : ℂ) ^ (s + 1) * Complex.log (y : ℂ)) s`
     (`via ((hasDerivAt_id s).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))` + `mul_one`),
     and `Complex.log (y : ℂ) = (Real.log y : ℂ)` (`Complex.ofReal_log hy.le`)!
   - Also `HasDerivAt (fun w : ℂ ↦ w * (w + 1)) (2 * s + 1) s` (`ring` after `.mul`).
   - Apply `HasDerivAt.div` (`since s * (s + 1) ≠ 0` by `mul_ne_zero hs0 hs1`)!

2. **`T203.2` (`fejerTent_centered_log_sq_nonneg_and_composite_zero`)**:
   - Nonnegativity: `0 ≤ ArithmeticFunction.vonMangoldt m`, `0 ≤ sq _`, and `0 ≤ fejerTentWeight p h m` (`le_max_right`).
   - If `¬ IsPrimePow m`: `ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm` gives `0`.

3. **`T203.3` (`sq_log_div_center_le_four_mul_sq_div`)**:
   For `0 < p`, `0 < h`, `h ≤ p / 2`, and `m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊`:
   `(Real.log ((m : ℝ) / (p + h))) ^ 2 ≤ 4 * (h / p) ^ 2`!
   *15-Line Proof*:
   - From `⌊p⌋₊ < m ≤ ⌊p + 2 * h⌋₊` (`0 < p`), we get **`p < (m : ℝ)`** (`Nat.floor_lt hp.le`) and **`(m : ℝ) ≤ p + 2 * h`** (`(Nat.le_floor_iff ...).mp`)!
   - Upper bound on `log(m / (p + h))`:
     `Real.log ((m : ℝ) / (p + h)) ≤ (m : ℝ) / (p + h) - 1 = ((m : ℝ) - (p + h)) / (p + h) ≤ h / (p + h) ≤ h / p ≤ 2 * (h / p)`
     (`via Real.log_le_sub_one_of_pos`)!
   - Lower bound (`i.e. upper bound on -log(m / (p + h)) = log((p + h) / m)`!):
     `Real.log ((p + h) / (m : ℝ)) ≤ (p + h) / (m : ℝ) - 1 = ((p + h) - (m : ℝ)) / (m : ℝ) ≤ h / (m : ℝ) ≤ h / p ≤ 2 * (h / p)`
     (`since p < m` and `m ≤ p + 2 * h` — actually EVEN SHARPER: BOTH bounds are `≤ h / p`!! Check that:
     - `((m : ℝ) - (p + h)) / (p + h) ≤ h / (p + h) ≤ h / p` (`since m ≤ p + 2 * h` and `0 < p < p + h`)!
     - `((p + h) - (m : ℝ)) / (m : ℝ) ≤ h / (m : ℝ) ≤ h / p` (`since p < m`)!
     So **`|Real.log ((m : ℝ) / (p + h))| ≤ h / p`** WITHOUT EVEN NEEDING `h ≤ p / 2` — squaring gives `(Real.log ((m : ℝ) / (p + h))) ^ 2 ≤ (h / p) ^ 2`!!)!
   **WOW — `|log(m / (p + h))| ≤ h / p` HOLDS FOR ALL `0 < p, 0 < h` WITH CONSTANT `1` (`SQUARED ≤ (h / p)^2`)!!**

4. **`T203.4` (`andricaAt_of_fejerTent_centered_log_sq_gt`)**:
   - Let `p : ℝ := (nthPrime n : ℝ)`, `h : ℝ := Real.sqrt p + 1 / 2`.
   - Suppose `¬ AndricaAt n`. Just as in `CriticalLineZeroSum.lean` (`lines 560–620`) and `JointModFourFactorizedResonantGateway.lean`
     (`lines 2260–2350`), every `m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊` (`= counterexampleInterval n`!) is **NOT prime**
     (`not_prime_of_mem_counterexampleInterval hnot`)!
   - For every `m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊`:
     By `T203.3`, `(Real.log ((m : ℝ) / (p + h))) ^ 2 ≤ (h / p) ^ 2`, and `0 ≤ Λ m * fejerTentWeight p h m`, so
     `∑ m ∈ Ioc ..., Λ m * (log(m / (p + h)))^2 * W(p, h, m) ≤ (h / p) ^ 2 * ∑ m ∈ Ioc ..., Λ m * W(p, h, m)`!
   - And under `¬ AndricaAt n` (`no primes in Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊`, where `p + 2 * h = (Real.sqrt p + 1) ^ 2 + 3 / 4`?
     Check carefully: `(Real.sqrt p + 1) ^ 2 = p + 2 * Real.sqrt p + 1 = p + 2 * h` IDENTICALLY!!
     Wait: check `p + 2 * (Real.sqrt p + 1 / 2) = p + 2 * Real.sqrt p + 1 = (Real.sqrt p + 1) ^ 2`!!),
     `∑ m ∈ Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊, Λ m * W(p, h, m) = secondDiffPsiOne p h ≤ h * (Chebyshev.psi (p + 2 * h) - Chebyshev.psi p)`,
     and since `Chebyshev.theta (p + 2 * h) = Chebyshev.theta p` (`under ¬ AndricaAt n` via `andricaAt_iff_theta_lt_sq`!),
     `Chebyshev.psi ((Real.sqrt p + 1) ^ 2) - Chebyshev.psi p ≤ 2 * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2`
     (`exact same bound as CriticalLineZeroSum.lean lines 560–620`!)!
   - Multiplying by `(h / p) ^ 2` gives `≤ 2 * (h ^ 3 / p ^ 2) * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2`, contradicting `hgt`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T203.1 (Exact Complex `s`-Derivative of `secondDiffKernel`)**:
Evaluates `d/ds secondDiffKernel x h s` for `0 < x`, `0 ≤ h`, `s ≠ 0`, `s + 1 ≠ 0` (the spectral residue kernel for
double poles of `(ζ'/ζ)'` and `(-ζ'/ζ)^2` on `Re s = 1 / 2`). -/
theorem hasDerivAt_secondDiffKernel {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    HasDerivAt (secondDiffKernel x h)
      ((((Real.log (x + 2 * h) : ℂ) * ((x + 2 * h : ℝ) : ℂ) ^ (s + 1) -
          2 * (Real.log (x + h) : ℂ) * ((x + h : ℝ) : ℂ) ^ (s + 1) +
          (Real.log x : ℂ) * (x : ℂ) ^ (s + 1)) * (s * (s + 1)) -
        (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) -
          2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
          (x : ℂ) ^ (s + 1)) * (2 * s + 1)) /
        (s * (s + 1)) ^ 2) s := by
  have h_cpow : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (fun w : ℂ ↦ ((y : ℝ) : ℂ) ^ (w + 1))
        ((Real.log y : ℂ) * ((y : ℝ) : ℂ) ^ (s + 1)) s := by
    intro y hy
    have hy_ne : ((y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hd := ((hasDerivAt_id s).add_const (1 : ℂ)).const_cpow (Or.inl hy_ne)
    rw [id_eq, mul_one, ← Complex.ofReal_log hy.le, mul_comm] at hd
    exact hd
  have hx2h : 0 < x + 2 * h := by linarith
  have hxh : 0 < x + h := by linarith
  have hnum : HasDerivAt
      (fun w : ℂ ↦ ((x + 2 * h : ℝ) : ℂ) ^ (w + 1) -
        2 * ((x + h : ℝ) : ℂ) ^ (w + 1) + (x : ℂ) ^ (w + 1))
      ((Real.log (x + 2 * h) : ℂ) * ((x + 2 * h : ℝ) : ℂ) ^ (s + 1) -
        2 * (Real.log (x + h) : ℂ) * ((x + h : ℝ) : ℂ) ^ (s + 1) +
        (Real.log x : ℂ) * (x : ℂ) ^ (s + 1)) s := by
    have hd := ((h_cpow hx2h).sub ((h_cpow hxh).const_mul 2)).add (h_cpow hx)
    convert hd using 1
    ring
  have hden : HasDerivAt (fun w : ℂ ↦ w * (w + 1)) (2 * s + 1) s := by
    have hd := (hasDerivAt_id s).mul ((hasDerivAt_id s).add_const (1 : ℂ))
    convert hd using 1
    simp only [id_eq]
    ring
  have hdiv := hnum.div hden (mul_ne_zero hs0 hs1)
  have hfun : secondDiffKernel x h =
      fun w : ℂ ↦ (((x + 2 * h : ℝ) : ℂ) ^ (w + 1) -
        2 * ((x + h : ℝ) : ℂ) ^ (w + 1) + (x : ℂ) ^ (w + 1)) / (w * (w + 1)) := rfl
  rw [hfun]
  exact hdiv

/-- **T203.2 (Pointwise Nonnegativity & Non-Prime-Power Vanishing of the Centered Quadratic-Log Fejér Tent)**:
`Λ(m) * (log(m / (p + h)))^2 * fejerTentWeight p h m ≥ 0` for all `m`, and vanishes whenever `¬ IsPrimePow m`. -/
theorem fejerTent_centered_log_sq_nonneg_and_composite_zero (p h : ℝ) (m : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt m * (Real.log ((m : ℝ) / (p + h))) ^ 2 * fejerTentWeight p h m ∧
    (¬ IsPrimePow m →
      ArithmeticFunction.vonMangoldt m * (Real.log ((m : ℝ) / (p + h))) ^ 2 * fejerTentWeight p h m = 0) := by
  refine ⟨?_, fun hm ↦ ?_⟩
  · have h1 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ (Real.log ((m : ℝ) / (p + h))) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ fejerTentWeight p h m := by
      unfold fejerTentWeight
      exact le_max_right _ _
    positivity
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm, zero_mul, zero_mul]

/-- **T203.3 (Sharp `(h / p)^2` Centered Logarithmic Window Bound Across `(⌊p⌋₊, ⌊p + 2 * h⌋₊]`)**:
For `0 < p`, `0 < h`, and every `m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊`, `(log(m / (p + h)))^2 ≤ (h / p)^2`. -/
theorem sq_log_div_center_le_sq_div {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    {m : ℕ} (hm : m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊) :
    (Real.log ((m : ℝ) / (p + h))) ^ 2 ≤ (h / p) ^ 2 := by
  rw [Finset.mem_Ioc] at hm
  have hm_gt : p < (m : ℝ) := (Nat.floor_lt hp.le).mp hm.1
  have hm_le : (m : ℝ) ≤ p + 2 * h := (Nat.le_floor_iff (by positivity)).mp hm.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans hp hm_gt
  have hph_pos : (0 : ℝ) < p + h := by positivity
  have h_upper : Real.log ((m : ℝ) / (p + h)) ≤ h / p := by
    have h1 : Real.log ((m : ℝ) / (p + h)) ≤ (m : ℝ) / (p + h) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hph_pos)
    have h2 : (m : ℝ) / (p + h) - 1 = ((m : ℝ) - (p + h)) / (p + h) := by
      field_simp
    have h3 : ((m : ℝ) - (p + h)) / (p + h) ≤ h / (p + h) :=
      div_le_div_of_nonneg_right (by linarith) hph_pos.le
    have h4 : h / (p + h) ≤ h / p :=
      div_le_div_of_nonneg_left hh.le hp (by linarith)
    linarith
  have h_lower : -(h / p) ≤ Real.log ((m : ℝ) / (p + h)) := by
    have h_neg : -Real.log ((m : ℝ) / (p + h)) = Real.log ((p + h) / (m : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have h1 : Real.log ((p + h) / (m : ℝ)) ≤ (p + h) / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hph_pos hm_pos)
    have h2 : (p + h) / (m : ℝ) - 1 = (p + h - (m : ℝ)) / (m : ℝ) := by
      field_simp
    have h3 : (p + h - (m : ℝ)) / (m : ℝ) ≤ h / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have h4 : h / (m : ℝ) ≤ h / p :=
      div_le_div_of_nonneg_left hh.le hp hm_gt.le
    linarith
  have habs : |Real.log ((m : ℝ) / (p + h))| ≤ h / p := abs_le.mpr ⟨h_lower, h_upper⟩
  exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ h / p)] using habs)

/-- **T203.4 (Sub-Unit `O((log p)^2 / √p)`-Threshold Centered Quadratic-Log Fejér Endgame Gateway)**:
Suppresses prime-power `q^k` (`k ≥ 2`) contamination by `(h / p)^2 ≍ 1 / p`: exceeding
`2 * (h^3 / p^2) * (log((√p + 1)^2))^2` (`→ 0` as `n → ∞`, vs. `+1 / 6` main term!) forces `AndricaAt n` for all `n : ℕ`! -/
theorem andricaAt_of_fejerTent_centered_log_sq_gt {n : ℕ}
    (hgt :
      let p : ℝ := (nthPrime n : ℝ)
      let h : ℝ := Real.sqrt p + 1 / 2
      2 * (h ^ 3 / p ^ 2) * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 <
        ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m *
            (Real.log ((m : ℝ) / (p + h))) ^ 2 *
            fejerTentWeight p h m) :
    AndricaAt n := by
  by_contra hnot
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  set b : ℝ := (Real.sqrt p + 1) ^ 2
  have hp_ge2 : (2 : ℝ) ≤ p := by
    dsimp [p]
    exact_mod_cast (nthPrime_prime n).two_le
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp_ge1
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
        (Chebyshev.theta p + ∑ m ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / m))) -
            (Chebyshev.theta p + ∑ m ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / m))) =
          (∑ m ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / m))) -
            (∑ m ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / m))) := by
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
  have hwt_sum_le :
      ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * (Real.log ((m : ℝ) / (p + h))) ^ 2 *
            fejerTentWeight p h m ≤
        (h / p) ^ 2 *
          ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
            ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hsq_le := sq_log_div_center_le_sq_div hp_pos hh_pos hm
    have hmw_nn : 0 ≤ ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m := by
      refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
      unfold fejerTentWeight
      exact le_max_right _ _
    calc
      ArithmeticFunction.vonMangoldt m * (Real.log ((m : ℝ) / (p + h))) ^ 2 *
          fejerTentWeight p h m
        = (Real.log ((m : ℝ) / (p + h))) ^ 2 *
            (ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m) := by ring
      _ ≤ (h / p) ^ 2 * (ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m) :=
          mul_le_mul_of_nonneg_right hsq_le hmw_nn
  have hcontr :
      ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * (Real.log ((m : ℝ) / (p + h))) ^ 2 *
            fejerTentWeight p h m ≤
        2 * (h ^ 3 / p ^ 2) * (Real.log b) ^ 2 := by
    calc
      ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
          ArithmeticFunction.vonMangoldt m * (Real.log ((m : ℝ) / (p + h))) ^ 2 *
            fejerTentWeight p h m
        ≤ (h / p) ^ 2 *
            ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
              ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m := hwt_sum_le
      _ ≤ (h / p) ^ 2 * (h * (Chebyshev.psi b - Chebyshev.psi p)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ ≤ (h / p) ^ 2 * (h * (2 * (Real.log b) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_jump hh_pos.le) (sq_nonneg _)
      _ = 2 * (h ^ 3 / p ^ 2) * (Real.log b) ^ 2 := by ring
  dsimp [p, h, b] at hgt hcontr
  linarith

end Andrica
