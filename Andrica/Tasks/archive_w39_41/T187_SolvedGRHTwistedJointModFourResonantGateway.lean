import Andrica.JointModFourTwistedResonantScalingGateway

/-!
# Task `T187` — Solved-GRH Dirichlet-Polynomial-Twisted Joint `(ζ, L(·, χ_{-4}))` Factorized Resonant Gateway `1G'`

Isolated Neon proof task (`Andrica/Tasks/T187_SolvedGRHTwistedJointModFourResonantGateway.lean`).
Read `Andrica/JointModFourTwistedResonantScalingGateway.lean` (`T183.1`–`T183.4`),
`Andrica/JointModFourFactorizedResonantGateway.lean` (`T174a`, WHOLE FILE — especially lines `1650–2508`, COMPLETE BLUEPRINT!),
and `Andrica/FactorizedResonantGateway.lean` (`T62`, lines `1360–1860`) first!

Gate-0 verified with **`0` violations (`v_conv = 0`)** in `research/scratch/wave39_gate0_and_endgame_synthesis.py`:
Wires `Gateway 1G` (`T174a.4`) with `T183`'s exact `(p / d, h / d)` physical/spectral scaling (`zero floor discrepancy!`)
to prove **Endgame Gateway `1G'`** under `[Fact DirichletLNonvanishingRightOfHalf]`:
For ANY finite odd Dirichlet polynomial twist `c : ℕ → ℝ` (`1 ≤ D₀`, `c 1 = 1`, `∀ d ≥ 2, c d ≤ 0`,
`∑_{d ∈ (Icc 2 D₀).filter Odd} (-c d) / d < 1`), **one single shared Weierstrass-factorized critical-line zero pair `(L₁, L₄)`**
twists `ζ`-zeros by `∑ c_d d^{-ρ₁}` and `L(·, χ_{-4})`-zeros by `∑ c_d χ_{-4}(d) d^{-ρ₄}` while keeping `100%` of
non-prime-power composites `≤ 0`!

### Exact Step-by-Step Proof Blueprint:
1. **`T187.1` (`twisted_fejerTent_mainTerm_eq`)**:
   - `∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d * (d : ℝ) * (h / (d : ℝ)) ^ 2 = h ^ 2 * ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d / (d : ℝ)`
     (`10` lines via `Finset.mul_sum` and `field_simp` since `1 ≤ d → (d : ℝ) ≠ 0`).
2. **`T187.2` (`twisted_fejerTent_spectral_sum_eq`)**:
   - Note `secondDiffKernel a h s = fejerTentKernel a h s` (`rfl`!).
   - Use `mul_fejerTentKernel_div_eq_cpow_neg_mul` (`T183.2`) + `List.sum_map_mul_left` / induction on `L : List ℂ`
     (`push Complex.re_sum` and `Finset.sum` inside `L.map`) to prove exact identity!
3. **`T187.3` (`norm_dirichletPoly_criticalLine_le`)**:
   - When `ρ.re = 1 / 2` and `1 ≤ d`, `‖(d : ℂ) ^ (-ρ)‖ = (d : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (d : ℝ)`
     (`Complex.norm_cpow_eq_rpow_re_of_pos` + `Real.rpow_neg` + `Real.sqrt_eq_rpow`), and `|χ d| ≤ 1` (`when ∀ d, |χ d| ≤ 1`).
4. **`T187.4` (`exists_twisted_fejerTent_factorized_resonant_zero_sum_of_rh`)**:
   - Given `1 ≤ D₀` and `c : ℕ → ℝ`, obtain `(T₁', L₁, G₁)` **ONCE** at `T = p ^ (4 : ℕ)` from `exists_quarterLine_zero_factorization_of_rh hRH (p ^ (4 : ℕ))`
     (`just like FactorizedResonantGateway.lean`! Require `(D₀ : ℝ) * 1000000 ≤ p` so for every `d ∈ Icc 1 D₀`, `1000000 ≤ p / (d : ℝ)` and `h / d ≤ (p / d) / 4`!).
   - For each `d ∈ (Finset.Icc 1 D₀).filter Odd`, shift `secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2` across `L₁` at the **shared** height `T₁'`
     (`exact lemma from CriticalLineZeroSum.lean / FactorizedResonantGateway.lean`, since `1 ≤ p / d ≤ p` and `p ^ 4 ≤ T₁' ≤ p ^ 4 + 1`!).
   - Multiply by `c d * (d : ℝ)` and sum over `d ∈ (Finset.Icc 1 D₀).filter Odd`, using `T187.1` for the main term and `T187.2` to combine the `L₁` sums into a **single** `L₁.map` with `M₁(ρ) := ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, (c d : ℂ) * ((d : ℂ) ^ (-ρ))`!
   - Bound `L_low` (`|ρ.im| < √p / (A log p)`) and `L_high` (`|ρ.im| > A √p log p`) using `T187.3` (`‖M₁(ρ)‖ ≤ C_M`) + the exact bucket bounds from `FactorizedResonantGateway.lean`!
5. **`T187.5` (`exists_twisted_char_fejerTent_factorized_resonant_zero_sum_of_grh`)**:
   - Exact character analogue of `T187.4` for any non-principal `χ : DirichletCharacter ℂ q` (`[NeZero q]`, `χ ≠ 1`) with real twist `χ_real : ℕ → ℝ` satisfying `∀ n, χ n = (χ_real n : ℂ)` and `|χ_real n| ≤ 1` (`or specialized directly to chiFourDirichletChar` / `chiFourReal`!), obtaining `(T₄', L₄, G₄)` **ONCE** at `T = p ^ (4 : ℕ)` from `exists_quarterLine_zero_factorization_of_char_grh` (`following JointModFourFactorizedResonantGateway.lean lines 1650–2210` verbatim!) and twisting by `M₄(ρ) := ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))`!
6. **`T187.6` (`exists_twisted_one_mod_four_joint_factorized_resonant_gateway_of_solvedGRH` — **Endgame Gateway `1G'`**)**:
   - Let `μ_c : ℝ := ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d / (d : ℝ)`. Note `c 1 = 1` and `∑_{d ∈ (Icc 2 D₀).filter Odd} (-c d) / d < 1` implies **`0 < μ_c`**!
   - Combine `fejerTent_one_mod_four_decomp` (`at (p / d, h / d)` for each `d`), `T183.4` (`twisted_fejerTent_one_mod_four_sum_eq`), `T187.4`, and `T187.5`!
   - Bound the `¬ Odd k` error across `d ≤ D₀` (`≤ (∑_{d ≤ D₀} |c d|) * h * Real.log U_n = O(p^{3/4}) ≪ μ_c * p / 16`)!
   - Under `¬ ∃ q ∈ counterexampleInterval n, q.Prime ∧ q % 4 = 1`, for every `m ∈ (counterexampleInterval n).filter (· % 4 = 1)`:
     by `T183.3` (`twisted_vonMangoldt_conv_prime_and_composite`), if `¬ IsPrimePow m` the twisted weight is **`≤ 0`** (`≤ 0 * fejerTentWeight p h m = 0`), while if `IsPrimePow m` (`so ¬ m.Prime`), the twisted weight is **`≤ ArithmeticFunction.vonMangoldt m`**, so `S_twist ≤ ∑_{m ∈ I_n, ¬ m.Prime} Λ(m) * fejerTentWeight p h m ≤ 2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 = O(p^{3/4} log^2 p) ≪ μ_c * p / 8` — contradiction!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T187.1 (Twisted Multiscale Fejér-Tent Pole Main-Term Factorization)**:
`∑_{1 ≤ d ≤ D₀, Odd d} c_d * d * (h / d)^2 = h^2 * ∑_{1 ≤ d ≤ D₀, Odd d} c_d / d`. -/
theorem twisted_fejerTent_mainTerm_eq (h : ℝ) (D₀ : ℕ) (c : ℕ → ℝ) :
    (∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d * (d : ℝ) * (h / (d : ℝ)) ^ 2) =
      h ^ 2 * ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d / (d : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- **T187.2 (Exact Dirichlet-Polynomial Twist Factorization Across Critical-Line Zero Lists)**:
Rewrites the `c_d * d * χ_d`-weighted multiscale sum of `(p / d, h / d)` Fejér-tent kernels over `L`
as a single `fejerTentKernel p h ρ` sum twisted by `∑ c_d χ_d d^{-ρ}`. -/
theorem twisted_fejerTent_spectral_sum_eq {p h : ℝ} (hp : 0 < p) (hh : 0 < h)
    (D₀ : ℕ) (c χ : ℕ → ℝ) (L : List ℂ) :
    (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
      c d * (d : ℝ) *
        χ d * ((L.map (fun ρ ↦ fejerTentKernel (p / (d : ℝ)) (h / (d : ℝ)) ρ)).sum).re) =
    ((L.map (fun ρ ↦
        (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
          ((c d * χ d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
          fejerTentKernel p h ρ)).sum).re := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re, mul_add]
    rw [Finset.sum_add_distrib, ih]
    congr 1
    have hterm :
        (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
          c d * (d : ℝ) * χ d * (fejerTentKernel (p / (d : ℝ)) (h / (d : ℝ)) ρ).re) =
        ∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
          ((((c d * χ d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) * fejerTentKernel p h ρ).re := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hker := mul_fejerTentKernel_div_eq_cpow_neg_mul hp hh hd1 ρ
      have hre_mul :
          (((c d * χ d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ) * fejerTentKernel p h ρ)).re =
            c d * (d : ℝ) * χ d * (fejerTentKernel (p / (d : ℝ)) (h / (d : ℝ)) ρ).re := by
        rw [← hker]
        have hc : (d : ℂ) = ((d : ℝ) : ℂ) := rfl
        rw [hc, ← mul_assoc, ← Complex.ofReal_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [← hre_mul, mul_assoc]
    rw [hterm, ← Complex.re_sum, ← Finset.sum_mul]

/-- **T187.3 (Pointwise Critical-Line Norm Bound for Finite Odd Dirichlet Polynomials)**:
On `ρ.re = 1 / 2` with `|χ d| ≤ 1`, `‖∑_{1 ≤ d ≤ D₀, Odd d} c_d χ_d d^{-ρ}‖ ≤ ∑ |c_d| / √d`. -/
theorem norm_dirichletPoly_criticalLine_le (D₀ : ℕ) (c χ : ℕ → ℝ)
    (hχ : ∀ d : ℕ, |χ d| ≤ 1) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
        ((c d * χ d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))‖ ≤
      ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, |c d| / Real.sqrt (d : ℝ) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hpow : ‖(d : ℂ) ^ (-ρ)‖ = 1 / Real.sqrt (d : ℝ) := by
    have hc : (d : ℂ) = ((d : ℝ) : ℂ) := rfl
    rw [hc, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re, hρ,
      Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hpow]
  have hχd : |χ d| ≤ 1 := hχ d
  calc |c d| * |χ d| * (1 / Real.sqrt (d : ℝ))
      ≤ |c d| * 1 * (1 / Real.sqrt (d : ℝ)) := by gcongr
    _ = |c d| / Real.sqrt (d : ℝ) := by ring

section Helpers

private lemma real_log_add_five_le_eight_rpow_t187 (r : ℝ) (hr : 0 ≤ r) :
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

private lemma real_log_le_eight_rpow_one_eighth_t187 {p : ℝ} (hp : 0 < p) :
    Real.log p ≤ 8 * p ^ (1 / 8 : ℝ) := by
  have h1 : Real.log p = 8 * Real.log (p ^ (1 / 8 : ℝ)) := by
    rw [Real.log_rpow hp]; ring
  have h2 : Real.log (p ^ (1 / 8 : ℝ)) ≤ p ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp _)
  linarith

private lemma integral_Ioi_one_add_rpow_neg_seven_fourths_t187 {T' : ℝ} (hT' : 0 ≤ T') :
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

private lemma intervalIntegral_inv_sq_le_t187 {M T' : ℝ} (hM : 0 < M) (hMT : M ≤ T') :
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

private lemma norm_secondDiffKernel_strip_le_t187 {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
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

private lemma norm_secondDiffKernel_half_le_high_t187 {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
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

private lemma list_prod_sub_ne_zero_t187 (L : List ℂ) (w : ℂ) (hw : ∀ ρ ∈ L, w - ρ ≠ 0) :
    (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hw ρ (List.mem_cons_self ..))
        (ih fun r hr ↦ hw r (List.mem_cons_of_mem ρ hr))

private lemma list_prod_filter_partition_t187 (L : List ℂ) (P : ℂ → Bool) (φ : ℂ → ℂ) :
    (L.map φ).prod = ((L.filter P).map φ).prod * ((L.filter (fun x ↦ !P x)).map φ).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hPa : P a
    · simp [hPa, ih]; ring
    · simp [hPa, ih]; ring

private lemma list_filter_congr_iff_t187 {α : Type*} (L : List α) (P Q : α → Bool)
    (h : ∀ a ∈ L, P a = Q a) : L.filter P = L.filter Q := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    have ih' := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons, ha, ih']

private lemma norm_list_map_sum_le_sum_norm_t187 {α : Type*} (L : List α) (f : α → ℂ) :
    ‖(L.map f).sum‖ ≤ (L.map (fun a ↦ ‖f a‖)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_map_sum_eq_filter_add_not_t187 {α : Type*} (L : List α) (P : α → Bool) (f : α → ℂ) :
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

private lemma list_map_sum_le_const_mul_t187 {α : Type*} (L : List α) (f : α → ℂ) (g : α → ℝ)
    {C : ℝ} (_hC : 0 ≤ C) (hfg : ∀ a ∈ L, ‖f a‖ ≤ C * g a) :
    ‖(L.map f).sum‖ ≤ C * (L.map g).sum := by
  have h1 := norm_list_map_sum_le_sum_norm_t187 L f
  have h2 : ∀ (L' : List α), (∀ a ∈ L', ‖f a‖ ≤ C * g a) →
      (L'.map (fun a ↦ ‖f a‖)).sum ≤ (L'.map (fun a ↦ C * g a)).sum := by
    intro L'
    induction L' with
    | nil => intro _; simp
    | cons a L' ih =>
      intro h'
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h' a List.mem_cons_self)
        (ih fun x hx ↦ h' x (List.mem_cons_of_mem a hx))
  have h3 : ∀ (L' : List α), (L'.map (fun a ↦ C * g a)).sum = C * (L'.map g).sum := by
    intro L'
    induction L' with
    | nil => simp
    | cons a L' ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  exact h1.trans ((h2 L hfg).trans_eq (h3 L))

private lemma list_length_filter_le_of_imp_t187 {α : Type*} (L : List α) (P Q : α → Bool)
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

private lemma list_length_eq_sum_filter_int_t187 {α : Type*} [DecidableEq ℤ]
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

private lemma list_map_sum_eq_sum_filter_nat_t187 {α : Type*}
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

private lemma list_map_sum_le_length_mul_t187 {α : Type*} (L : List α) (g : α → ℝ) {B : ℝ}
    (hg : ∀ a ∈ L, g a ≤ B) :
    (L.map g).sum ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun x hx ↦ hg x (List.mem_cons_of_mem a hx)
    have ha := hg a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma sum_Ico_inv_sq_le_t187 (K₀ n : ℕ) (hK₀ : 2 ≤ K₀) :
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

private lemma sum_Icc_inv_sq_le_t187 (K₀ M : ℕ) (hK₀ : 2 ≤ K₀) :
    ∑ m ∈ Finset.Icc K₀ M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((K₀ : ℝ) - 1) := by
  by_cases hKM : K₀ ≤ M
  · have hIcc : Finset.Icc K₀ M = Finset.Ico K₀ (K₀ + (M + 1 - K₀)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc]
    have hle := sum_Ico_inv_sq_le_t187 K₀ (M + 1 - K₀) hK₀
    have hpos : (0 : ℝ) ≤ 1 / ((K₀ + (M + 1 - K₀) : ℕ) - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (K₀ + (M + 1 - K₀) : ℕ) := by exact_mod_cast (by omega : 2 ≤ K₀ + (M + 1 - K₀))
      exact div_nonneg (by norm_num) (by linarith)
    linarith
  · have hEmp : Finset.Icc K₀ M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmp, Finset.sum_empty]
    have : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    exact div_nonneg (by norm_num) (by linarith)

private lemma high_band_norm_sum_le_t187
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
    (L_sub.map (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum ≤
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
  have hsum_eq := list_map_sum_eq_sum_filter_nat_t187 L_sub (Finset.Icc K₀ M)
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
        list_length_filter_le_of_imp_t187 L_sub _ _ fun ρ hρ hfl ↦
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
      have hk := norm_secondDiffKernel_half_le_high_t187 (by linarith) hh_nonneg hh2
        (s := ρ) (by linarith) (by linarith) him_ne
      rw [hre, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num] at hk
      have hm_sq : (m : ℝ) ^ 2 ≤ ρ.im ^ 2 := by
        calc (m : ℝ) ^ 2 ≤ |ρ.im| ^ 2 := pow_le_pow_left₀ hm_pos.le hm_le_abs 2
          _ = ρ.im ^ 2 := sq_abs ρ.im
      exact hk.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm_pos) hm_sq)
    calc (B_m.map (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum
        ≤ (B_m.length : ℝ) * (12 * p ^ (3 / 2 : ℝ) / (m : ℝ) ^ 2) :=
          list_map_sum_le_length_mul_t187 B_m _ hker_m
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
  calc (L_sub.map (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum
      = ∑ m ∈ Finset.Icc K₀ M,
          ((L_sub.filter (fun ρ ↦ decide (key ρ = m))).map
            (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum := hsum_eq
    _ ≤ ∑ m ∈ Finset.Icc K₀ M,
          (5 * C₀ * Real.log p) * (12 * p ^ (3 / 2 : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (60 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p) *
          ∑ m ∈ Finset.Icc K₀ M, (1 : ℝ) / (m : ℝ) ^ 2 := hsum_factor
    _ ≤ (60 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p) * (1 / ((K₀ : ℝ) - 1)) := by
        gcongr; exact sum_Icc_inv_sq_le_t187 K₀ M hK₀_ge2
    _ ≤ (60 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p) * (2 / U_high) := by gcongr
    _ = 120 * C₀ * p ^ (3 / 2 : ℝ) * Real.log p / U_high := by ring

private lemma twisted_band_truncation_le_t187
    {L : List ℂ} {C₀ A p T' C_M : ℝ} (hC₀ : 0 < C₀) (hA : 2 ≤ A) (hp : 1000000 ≤ p)
    (hT_le : p ^ (4 : ℕ) ≤ T') (hT'_le : T' ≤ p ^ (4 : ℕ) + 1)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2)
    (hL_cnt : ∀ k : ℤ, ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
      C₀ * Real.log (5 + |(k : ℝ)|))
    (M : ℂ → ℂ) (hC_M : 0 ≤ C_M) (hM : ∀ ρ ∈ L, ‖M ρ‖ ≤ C_M) :
    let h : ℝ := Real.sqrt p + 1 / 2
    let L_full : List ℂ := L.filter (fun ρ ↦ decide (|ρ.im| < T'))
    let L_res : List ℂ := L_full.filter (fun ρ ↦
      Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧ |ρ.im| ≤ A * Real.sqrt p * Real.log p)
    ‖(L_full.map (fun ρ ↦ M ρ * secondDiffKernel p h ρ)).sum -
        (L_res.map (fun ρ ↦ M ρ * secondDiffKernel p h ρ)).sum‖ ≤
      C_M * (256 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) := by
  classical
  intro h L_full L_res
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
  have hT'_pos : 0 < T' := by
    have : (0 : ℝ) < p ^ (4 : ℕ) := by positivity
    linarith
  let U_low : ℝ := Real.sqrt p / (A * Real.log p)
  let U_high : ℝ := A * Real.sqrt p * Real.log p
  have hU_low_pos : 0 < U_low := by dsimp [U_low]; positivity
  have hU_high_ge : 4000 ≤ U_high := by
    dsimp [U_high]
    have : 2 * 1000 * 2 ≤ A * Real.sqrt p * Real.log p := by gcongr
    linarith
  let L_low : List ℂ := L_full.filter (fun ρ ↦ decide (|ρ.im| < U_low))
  let L_ge_low : List ℂ := L_full.filter (fun ρ ↦ !decide (|ρ.im| < U_low))
  let L_res' : List ℂ := L_ge_low.filter (fun ρ ↦ decide (|ρ.im| ≤ U_high))
  let L_high : List ℂ := L_ge_low.filter (fun ρ ↦ !decide (|ρ.im| ≤ U_high))
  have hL_res_eq : L_res = L_res' := by
    have h_rhs : L_res' = L_full.filter (fun ρ ↦ decide (|ρ.im| ≤ U_high) && !decide (|ρ.im| < U_low)) :=
      List.filter_filter
    rw [h_rhs]
    dsimp [L_res]
    refine list_filter_congr_iff_t187 L_full _ _ fun ρ _ ↦ ?_
    change decide (U_low ≤ |ρ.im| ∧ |ρ.im| ≤ U_high) =
      (decide (|ρ.im| ≤ U_high) && !decide (|ρ.im| < U_low))
    by_cases h1 : |ρ.im| < U_low
    · have h1' : ¬ (U_low ≤ |ρ.im|) := not_le.mpr h1
      simp [h1, h1']
    · have h1' : U_low ≤ |ρ.im| := le_of_not_gt h1
      by_cases h2 : |ρ.im| ≤ U_high <;> simp [h1, h1', h2]
  let g : ℂ → ℂ := fun ρ ↦ M ρ * secondDiffKernel p h ρ
  have hL'_split :
      (L_full.map g).sum - (L_res.map g).sum = (L_low.map g).sum + (L_high.map g).sum := by
    have h1 := list_map_sum_eq_filter_add_not_t187 L_full (fun ρ ↦ decide (|ρ.im| < U_low)) g
    have h2 := list_map_sum_eq_filter_add_not_t187 L_ge_low (fun ρ ↦ decide (|ρ.im| ≤ U_high)) g
    change (L_full.map g).sum = (L_low.map g).sum + (L_ge_low.map g).sum at h1
    change (L_ge_low.map g).sum = (L_res'.map g).sum + (L_high.map g).sum at h2
    rw [h1, h2, ← hL_res_eq]
    ring
  have hL_full_sub_L : List.Sublist L_full L := List.filter_sublist
  have hL_low_bnd :
      ‖(L_low.map g).sum‖ ≤
        C_M * (16 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) := by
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
    have hlen_eq := list_length_eq_sum_filter_int_t187 L_low S_low (fun ρ ↦ ⌊ρ.im⌋) hkey_mem
    have hbucket_le : ∀ k ∈ S_low,
        ((L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length : ℝ) ≤ 2 * C₀ * Real.log p := by
      intro k hk
      have hk_bounds := Finset.mem_Icc.mp hk
      have hlen_sub1 : (L_low.filter (fun ρ ↦ decide (⌊ρ.im⌋ = k))).length ≤
          (L_low.filter (fun ρ ↦ decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1))).length :=
        list_length_filter_le_of_imp_t187 L_low _ _ fun ρ _ hfl ↦ by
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
      have hre : ρ.re = 1 / 2 := hL_mem ρ hρL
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
    have hfg : ∀ ρ ∈ L_low, ‖g ρ‖ ≤ C_M * ‖secondDiffKernel p h ρ‖ := by
      intro ρ hρ
      have hρL : ρ ∈ L := (List.mem_filter.mp (List.mem_filter.mp hρ).1).1
      dsimp [g]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM ρ hρL) (norm_nonneg _)
    calc ‖(L_low.map g).sum‖
        ≤ C_M * (L_low.map (fun ρ ↦ ‖secondDiffKernel p h ρ‖)).sum :=
          list_map_sum_le_const_mul_t187 L_low g _ hC_M hfg
      _ ≤ C_M * ((L_low.length : ℝ) * (4 * Real.sqrt p)) := by
          gcongr; exact list_map_sum_le_length_mul_t187 L_low _ hker_low
      _ ≤ C_M * ((4 * C₀ * (Real.sqrt p / A) + 4 * C₀ * Real.log p) * (4 * Real.sqrt p)) := by gcongr
      _ = C_M * (16 * C₀ * ((Real.sqrt p * Real.sqrt p) / A) +
            16 * C₀ * Real.sqrt p * Real.log p) := by ring
      _ = C_M * (16 * C₀ * (p / A) + 16 * C₀ * Real.sqrt p * Real.log p) := by
          rw [Real.mul_self_sqrt hp_pos.le]
      _ ≤ C_M * (16 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) := by gcongr
  have hL_high_bnd : ‖(L_high.map g).sum‖ ≤ C_M * (240 * C₀ * (p / A)) := by
    let K₀ : ℕ := ⌊U_high⌋₊
    let M_top : ℕ := ⌊T'⌋₊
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
        (L_high.map g).sum = (L_high_pos.map g).sum + (L_high_neg.map g).sum :=
      list_map_sum_eq_filter_add_not_t187 L_high (fun ρ ↦ decide (0 ≤ ρ.im)) g
    have hL_high_mem : ∀ ρ ∈ L_high, ρ ∈ L ∧ |ρ.im| < T' ∧ U_high < |ρ.im| := by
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
    have hpos_bnd : ‖(L_high_pos.map g).sum‖ ≤ C_M * (120 * C₀ * (p / A)) := by
      have hsub_pos : List.Sublist L_high_pos L := List.filter_sublist.trans hL_high_sub_L
      have hfg : ∀ ρ ∈ L_high_pos, ‖g ρ‖ ≤ C_M * ‖secondDiffKernel p h ρ‖ := fun ρ hρ ↦ by
        dsimp [g]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM ρ (hsub_pos.mem hρ)) (norm_nonneg _)
      refine (list_map_sum_le_const_mul_t187 L_high_pos g _ hC_M hfg).trans ?_
      gcongr
      refine (high_band_norm_sum_le_t187 hsub_pos
        hC₀.le hp hh_pos.le hh2 hU_high_ge hlog_T'_bound hL_mem hL_cnt
        (fun ρ ↦ ⌊ρ.im⌋₊) (fun m ↦ (m : ℤ)) ?_ ?_ ?_ ?_).trans_eq hratio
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
          (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (M_top : ℝ)).trans (Nat.floor_le hT'_pos.le)
        have hmk : |((m : ℤ) : ℝ)| = (m : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
        linarith
      · intro m ρ hρ hm
        have hnn : 0 ≤ ρ.im := of_decide_eq_true (List.mem_filter.mp hρ).2
        rw [abs_of_nonneg hnn, ← hm]
        exact Nat.floor_le hnn
    have hneg_bnd : ‖(L_high_neg.map g).sum‖ ≤ C_M * (120 * C₀ * (p / A)) := by
      have hsub_neg : List.Sublist L_high_neg L := List.filter_sublist.trans hL_high_sub_L
      let key_neg : ℂ → ℕ := fun ρ ↦ (-(⌊ρ.im⌋ + 1)).toNat
      have hkey_neg : ∀ ρ ∈ L_high_neg, key_neg ρ ∈ Finset.Icc K₀ M_top := by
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
        have him_gt_M : (-((M_top : ℤ) + 1) : ℝ) ≤ ρ.im := by
          have hT'_lt : T' < (M_top : ℝ) + 1 := Nat.lt_floor_add_one T'
          push_cast; linarith
        have hfl_ge : -((M_top : ℤ) + 1) ≤ ⌊ρ.im⌋ := Int.le_floor.mpr (by push_cast; exact him_gt_M)
        rw [Finset.mem_Icc]
        dsimp [key_neg]
        omega
      have hfg : ∀ ρ ∈ L_high_neg, ‖g ρ‖ ≤ C_M * ‖secondDiffKernel p h ρ‖ := fun ρ hρ ↦ by
        dsimp [g]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM ρ (hsub_neg.mem hρ)) (norm_nonneg _)
      refine (list_map_sum_le_const_mul_t187 L_high_neg g _ hC_M hfg).trans ?_
      gcongr
      refine (high_band_norm_sum_le_t187 hsub_neg
        hC₀.le hp hh_pos.le hh2 hU_high_ge hlog_T'_bound hL_mem hL_cnt
        key_neg (fun m ↦ -(m : ℤ) - 1) hkey_neg ?_ ?_ ?_).trans_eq hratio
      · intro m ρ hρ hm
        have hmem := (Finset.mem_Icc.mp (hkey_neg ρ hρ)).1
        have hfl : ⌊ρ.im⌋ = -(m : ℤ) - 1 := by
          dsimp [key_neg] at hm hmem
          omega
        rw [← hfl]
        exact ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      · intro m hm
        have hmT : (m : ℝ) ≤ T' :=
          (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (M_top : ℝ)).trans (Nat.floor_le hT'_pos.le)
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
  rw [hL'_split]
  refine (norm_add_le _ _).trans ((add_le_add hL_low_bnd hL_high_bnd).trans_eq (by ring))

private lemma integrable_smoothedPerron_one_re2_t187
    {C₁ : ℝ}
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
    real_log_add_five_le_eight_rpow_t187 |t| (abs_nonneg t)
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

private lemma integrable_smoothedPerron_char_re2_t187 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {C₁ : ℝ}
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * Real.log (5 + |t|))
    (hC₁ : 0 < C₁) {y : ℝ} (hy : 1 ≤ y) :
    MeasureTheory.Integrable (fun t : ℝ ↦
      smoothedPerronIntegrand χ y ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hy_pos : 0 < y := by linarith
  have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this
  have hs1_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this; norm_num at this
  have hlog_re2_cont :
      Continuous (fun t : ℝ ↦ -logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hld_eq : logDeriv (entireL χ) = fun s ↦ deriv (entireL χ) s / entireL χ s := by
      ext s; exact logDeriv_apply _ s
    have hnum : Continuous (fun t : ℝ ↦ deriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL χ _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
        fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦ entireL χ ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL χ).continuous.comp hs_cont
    rw [hld_eq]
    refine (hnum.div hden fun t ↦ ?_).neg
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 1 ≤ s.re := by simp [s]
    unfold entireL
    simp only [hχ, ↓reduceIte]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs_re
  have hpow_cont : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    Continuous.const_cpow (hs_cont.add continuous_const)
      (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
  have hden_cont : Continuous (fun t : ℝ ↦
      ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    hs_cont.mul (hs_cont.add continuous_const)
  have hcont : Continuous (fun t : ℝ ↦
      smoothedPerronIntegrand χ y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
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
    real_log_add_five_le_eight_rpow_t187 |t| (abs_nonneg t)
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
  calc ‖logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        (y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖)
      ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (2 * y ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
        mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_bnd hC₁.le)) hinv_le
          (by positivity) (by positivity)
    _ = (16 * C₁ * y ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
    _ = (16 * C₁ * y ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add h1t_pos]; norm_num

private lemma pieceB_quarter_line_sharp_scaled_t187
    (f : ℂ → ℂ) {C₁ p x hx T' : ℝ}
    (hC₁ : 0 < C₁) (hx_ge : 1000000 ≤ x) (hxp : x ≤ p)
    (hhx_pos : 0 < hx) (hhx2 : hx ≤ x / 4) (hhx_sq : hx ^ 2 ≤ 4 * x)
    (hT'_le : T' ≤ p ^ (4 : ℕ) + 1) (hT'_ge : p ^ (4 : ℕ) ≤ T')
    (hVert14 : ∀ t : ℝ, ‖logDeriv f ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * Real.log (5 + |t|))
    (hlog_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv f ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-T') T')) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
        (-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      27 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
  have hx_pos : 0 < x := by linarith
  have hp_pos : 0 < p := by linarith
  have hsqrt_x_ge : 1000 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_x_pos : 0 < Real.sqrt x := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by linarith)
  let M : ℝ := Real.sqrt x
  have hM_pos : 0 < M := hsqrt_x_pos
  have hM_le_T' : M ≤ T' := by
    have hM_le_x : M ≤ x := by
      dsimp [M]
      nlinarith [Real.sq_sqrt hx_pos.le]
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
    (-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
      secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hker_cont : Continuous (fun y : ℝ ↦
        secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      (differentiableOn_secondDiffKernel hx_pos hhx_pos.le).continuousOn.comp_continuous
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
  have hx_14 : x * x ^ (-(3 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
    calc x * x ^ (-(3 / 4 : ℝ))
        = x ^ (1 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hx_pos 1 (-(3 / 4 : ℝ))).symm
      _ = x ^ (1 / 4 : ℝ) := by norm_num
  have hx_34 : Real.sqrt x * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
    norm_num
  have hx_54_sqrt : x ^ (5 / 4 : ℝ) * (Real.sqrt x)⁻¹ = x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
    norm_num
  have hx34_le_p34 : x ^ (3 / 4 : ℝ) ≤ p ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow hx_pos.le hxp (by norm_num)
  have hlow : ‖∫ y : ℝ in (-M)..M, g y‖ ≤ 40 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p := by
    have hpt : ∀ y ∈ Set.uIoc (-M) M,
        ‖g y‖ ≤ 20 * C₁ * x ^ (1 / 4 : ℝ) * Real.log p := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy_abs : |y| ≤ T' := (abs_le.mpr ⟨hy.1.le, hy.2⟩).trans hM_le_T'
      have hld : ‖-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 5 * C₁ * Real.log p := by
        rw [norm_neg]
        calc ‖logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ ≤ C₁ * (5 * Real.log p) := by gcongr; exact hlog_T' y hy_abs
          _ = 5 * C₁ * Real.log p := by ring
      have hker : ‖secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          4 * x ^ (1 / 4 : ℝ) := by
        have hmin := (norm_secondDiffKernel_le_min (x := x) (h := hx)
          (s := (1 / 4 : ℂ) + (y : ℂ) * Complex.I)
          hx_pos hhx_pos.le (by simp) (by simp; norm_num)).trans (min_le_left _ _)
        rw [show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).re - 1 = -(3 / 4 : ℝ) by simp; norm_num]
          at hmin
        calc ‖secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ hx ^ 2 * x ^ (-(3 / 4 : ℝ)) := hmin
          _ ≤ (4 * x) * x ^ (-(3 / 4 : ℝ)) := by gcongr
          _ = 4 * (x * x ^ (-(3 / 4 : ℝ))) := by ring
          _ = 4 * x ^ (1 / 4 : ℝ) := by rw [hx_14]
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (5 * C₁ * Real.log p) * (4 * x ^ (1 / 4 : ℝ)) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 20 * C₁ * x ^ (1 / 4 : ℝ) * Real.log p := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |M - (-M)| = 2 * Real.sqrt x := by
      dsimp [M]; rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    calc ‖∫ y : ℝ in (-M)..M, g y‖
        ≤ (20 * C₁ * x ^ (1 / 4 : ℝ) * Real.log p) * |M - (-M)| := hle
      _ = 40 * C₁ * (Real.sqrt x * x ^ (1 / 4 : ℝ)) * Real.log p := by rw [hlen]; ring
      _ = 40 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p := by rw [hx_34]
  have hint_inv_sq : IntervalIntegrable (fun y : ℝ ↦ 60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹)
      MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun y hy ↦ ?_) _
    rw [Set.uIcc_of_le hM_le_T'] at hy
    exact pow_ne_zero 2 (lt_of_lt_of_le hM_pos hy.1).ne'
  have hright : ‖∫ y : ℝ in M..T', g y‖ ≤ 60 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := g) hM_le_T'
    have h2 : (∫ y : ℝ in M..T', ‖g y‖) ≤
        ∫ y : ℝ in M..T', 60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hM_le_T'
        (hg_int_sub M T' (by linarith) le_rfl hM_le_T').norm hint_inv_sq fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have hy_abs : |y| ≤ T' := by rw [abs_of_pos hy_pos]; exact hy.2
      have hld : ‖-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 5 * C₁ * Real.log p := by
        rw [norm_neg]
        calc ‖logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ ≤ C₁ * (5 * Real.log p) := by gcongr; exact hlog_T' y hy_abs
          _ = 5 * C₁ * Real.log p := by ring
      have hker : ‖secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          12 * x ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹ := by
        have hk := norm_secondDiffKernel_half_le_high_t187 (by linarith) hhx_pos.le hhx2
          (s := (1 / 4 : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp; norm_num)
          (by simp [hy_pos.ne'])
        have hre_eq : ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).re = 1 / 4 := by simp
        have him_eq : ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [hre_eq, him_eq, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num, div_eq_mul_inv] at hk
        exact hk
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (5 * C₁ * Real.log p) * (12 * x ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by ring
    have h3 : (∫ y : ℝ in M..T', 60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹) =
        (60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_inv_sq_le_t187 hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g y‖
        ≤ ∫ y : ℝ in M..T', ‖g y‖ := h1
      _ ≤ (60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ := h2.trans_eq h3
      _ ≤ (60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p) * (Real.sqrt x)⁻¹ := by gcongr
      _ = 60 * C₁ * (x ^ (5 / 4 : ℝ) * (Real.sqrt x)⁻¹) * Real.log p := by ring
      _ = 60 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p := by rw [hx_54_sqrt]
  have hleft : ‖∫ y : ℝ in (-T')..(-M), g y‖ ≤ 60 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p := by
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
        ∫ y : ℝ in M..T', 60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hM_le_T' hg_neg_int hint_inv_sq fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have hy_abs : |-y| ≤ T' := by rw [abs_neg, abs_of_pos hy_pos]; exact hy.2
      have hld : ‖-logDeriv f ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
          5 * C₁ * Real.log p := by
        rw [norm_neg]
        calc ‖logDeriv f ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |-y|) := hVert14 (-y)
          _ ≤ C₁ * (5 * Real.log p) := by gcongr; exact hlog_T' (-y) hy_abs
          _ = 5 * C₁ * Real.log p := by ring
      have hker : ‖secondDiffKernel x hx ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
          12 * x ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹ := by
        have hk := norm_secondDiffKernel_half_le_high_t187 (by linarith) hhx_pos.le hhx2
          (s := (1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) (by simp) (by simp; norm_num)
          (by simp [hy_pos.ne'])
        have hre_eq : ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I).re = 1 / 4 := by simp
        have him_eq : ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I).im = -y := by simp
        rw [hre_eq, him_eq, neg_sq, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num, div_eq_mul_inv] at hk
        exact hk
      dsimp [g]
      rw [Complex.ofReal_neg, norm_mul]
      calc ‖-logDeriv f ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖ *
            ‖secondDiffKernel x hx ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖
          ≤ (5 * C₁ * Real.log p) * (12 * x ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹) :=
            mul_le_mul (by simpa using hld) (by simpa using hker) (norm_nonneg _) (by positivity)
        _ = 60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by ring
    have h3 : (∫ y : ℝ in M..T', 60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹) =
        (60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_inv_sq_le_t187 hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g (-y)‖
        ≤ ∫ y : ℝ in M..T', ‖g (-y)‖ := h1
      _ ≤ (60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ := h2.trans_eq h3
      _ ≤ (60 * C₁ * x ^ (5 / 4 : ℝ) * Real.log p) * (Real.sqrt x)⁻¹ := by gcongr
      _ = 60 * C₁ * (x ^ (5 / 4 : ℝ) * (Real.sqrt x)⁻¹) * Real.log p := by ring
      _ = 60 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p := by rw [hx_54_sqrt]
  have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have htot : ‖∫ y : ℝ in (-T')..T', g y‖ ≤ 160 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
    rw [hsplit1, hsplit2]
    have hsum_x : ‖∫ y : ℝ in (-T')..(-M), g y‖ +
        (‖∫ y : ℝ in (-M)..M, g y‖ + ‖∫ y : ℝ in M..T', g y‖) ≤
        160 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p := by linarith
    have hle_p : 160 * C₁ * x ^ (3 / 4 : ℝ) * Real.log p ≤
        160 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by gcongr
    exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans (hsum_x.trans hle_p)
  rw [norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-T')..T', g y‖
      ≤ (1 / 6) * (160 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p) :=
        mul_le_mul hdiv_pi htot (norm_nonneg _) (by positivity)
    _ ≤ 27 * C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by
        have : 0 ≤ C₁ * p ^ (3 / 4 : ℝ) * Real.log p := by positivity
        linarith

private lemma pieceC_horiz_tail_bound_scaled_t187
    (f : ℂ → ℂ) {C₁ p x hx T' : ℝ}
    (hC₁ : 0 < C₁) (hx_ge : 100000 ≤ x) (hxp : x ≤ p)
    (hhx_pos : 0 < hx) (hhx2 : hx ≤ x / 4) (hT' : p ^ 4 ≤ T')
    (hVert2 : ∀ t : ℝ, ‖logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * Real.log (5 + |t|))
    (hHoriz : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
      ‖logDeriv f ((u : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ C₁ * (Real.log (6 + p ^ 4)) ^ 2 ∧
      ‖logDeriv f ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤ C₁ * (Real.log (6 + p ^ 4)) ^ 2)
    (hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I))) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv f ((u : ℂ) + (T' : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((u : ℂ) + (T' : ℂ) * Complex.I)) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv f ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      20000 * C₁ := by
  have hx_pos : 0 < x := by linarith
  have hp_pos : 0 < p := by linarith
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity : (0 : ℝ) < p ^ 4) hT'
  have hlog6T_sq : (Real.log (6 + p ^ 4)) ^ 2 ≤ 28 * p ^ 4 := by
    have h6T_pos : 0 < 6 + p ^ 4 := by positivity
    have h1 : Real.log (6 + p ^ 4) ≤ 2 * Real.sqrt (6 + p ^ 4) := by
      have hl : Real.log (6 + p ^ 4) = 2 * Real.log (Real.sqrt (6 + p ^ 4)) := by
        rw [Real.log_sqrt h6T_pos.le]; ring
      have h2 : Real.log (Real.sqrt (6 + p ^ 4)) ≤ Real.sqrt (6 + p ^ 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h6T_pos)
      linarith
    have hX4 : 6 ≤ p ^ 4 := by
      have h2 : 2 ≤ p := by linarith
      have hsq : 4 ≤ p ^ 2 := by nlinarith only [h2]
      nlinarith only [hsq]
    have hlog_nn : 0 ≤ Real.log (6 + p ^ 4) := Real.log_nonneg (by linarith)
    calc (Real.log (6 + p ^ 4)) ^ 2 ≤ (2 * Real.sqrt (6 + p ^ 4)) ^ 2 := by gcongr
      _ = 4 * (Real.sqrt (6 + p ^ 4)) ^ 2 := by ring
      _ = 4 * (6 + p ^ 4) := by rw [Real.sq_sqrt h6T_pos.le]
      _ ≤ 4 * (7 * p ^ 4) := by linarith
      _ = 28 * p ^ 4 := by ring
  have h_edge : ∀ s_im : ℝ, |s_im| = T' →
      (∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
        ‖logDeriv f ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ C₁ * (Real.log (6 + p ^ 4)) ^ 2) →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv f ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    intro s_im hs_im hld
    have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int_bnd :
        ‖∫ u : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv f ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          (7 / 4 : ℝ) * (C₁ * (28 * p ^ 4) * (1024 * p ^ 3 / p ^ 8)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (28 * p ^ 4) * (1024 * p ^ 3 / p ^ 8)) fun u hu ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hu
        have hu1 : 1 / 4 ≤ u := hu.1.le
        have hu2 : u ≤ 2 := hu.2
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv f ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ C₁ * (28 * p ^ 4) :=
          (hld u hu1 hu2).trans (mul_le_mul_of_nonneg_left hlog6T_sq hC₁.le)
        have hker := norm_secondDiffKernel_strip_le_t187 (x := x) (h := hx)
          (s := (u : ℂ) + (s_im : ℂ) * Complex.I)
          (by linarith) hhx_pos.le hhx2 (by simp; linarith) (by simp; exact hu2)
        have him : ((u : ℂ) + (s_im : ℂ) * Complex.I).im = s_im := by simp
        rw [him, hs_im] at hker
        have hker' : ‖secondDiffKernel x hx ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            1024 * p ^ 3 / p ^ 8 := by
          have hx3 : 1024 * x ^ 3 ≤ 1024 * p ^ 3 := by gcongr
          have hT'p4 : p ^ 4 ≤ 1 + T' := by linarith
          have hp8 : p ^ 8 ≤ (1 + T') ^ 2 := by
            calc p ^ 8 = (p ^ 4) ^ 2 := by ring
              _ ≤ (1 + T') ^ 2 := by gcongr
          exact hker.trans (by gcongr)
        calc ‖logDeriv f ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ *
              ‖secondDiffKernel x hx ((u : ℂ) + (s_im : ℂ) * Complex.I)‖
            ≤ (C₁ * (28 * p ^ 4)) * (1024 * p ^ 3 / p ^ 8) :=
              mul_le_mul h1 hker' (norm_nonneg _) (by positivity)
          _ = C₁ * (28 * p ^ 4) * (1024 * p ^ 3 / p ^ 8) := by ring
      · rw [show |(2 : ℝ) - 1 / 4| = 7 / 4 by norm_num]; ring
    rw [norm_mul, hnorm_pre]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have h28p : (28 : ℝ) * p ^ 4 * (1024 * p ^ 3 / p ^ 8) ≤ 1024 := by
      have h28 : 28 ≤ p := by linarith
      calc (28 : ℝ) * p ^ 4 * (1024 * p ^ 3 / p ^ 8)
          = 1024 * (28 / p) := by field_simp [hp_pos.ne']
        _ ≤ 1024 * 1 := by gcongr; rw [div_le_one hp_pos]; exact h28
        _ = 1024 := by ring
    calc (1 / (2 * Real.pi)) * ‖∫ u : ℝ in (1 / 4 : ℝ)..2, _‖
        ≤ (1 / 6) * ((7 / 4 : ℝ) * (C₁ * (28 * p ^ 4) * (1024 * p ^ 3 / p ^ 8))) :=
          mul_le_mul hdiv_pi h_int_bnd (norm_nonneg _) (by positivity)
      _ = C₁ * (7 / 24 * (28 * p ^ 4 * (1024 * p ^ 3 / p ^ 8))) := by ring
      _ ≤ C₁ * (7 / 24 * 1024) := by gcongr
      _ ≤ 5000 * C₁ := by linarith
  have h_top := h_edge T' (abs_of_pos hT'_pos) fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).1
  have h_bot := h_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos])
    fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).2
  have h_tail :
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h_integrand_bnd : ∀ t : ℝ,
        ‖(-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (8192 * C₁ * p ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
      intro t
      have h1t_pos : 0 < 1 + |t| := by positivity
      rw [norm_mul, norm_neg]
      have hld := (hVert2 t).trans
        (mul_le_mul_of_nonneg_left (real_log_add_five_le_eight_rpow_t187 |t| (abs_nonneg t)) hC₁.le)
      have hker := norm_secondDiffKernel_strip_le_t187 (x := x) (h := hx)
        (s := (2 : ℂ) + (t : ℂ) * Complex.I)
        (by linarith) hhx_pos.le hhx2 (by simp; norm_num) (by simp)
      have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him] at hker
      have hx3_le : 1024 * x ^ 3 / (1 + |t|) ^ 2 ≤ 1024 * p ^ 3 / (1 + |t|) ^ 2 := by gcongr
      have hker' : ‖secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1024 * p ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg h1t_pos.le, Real.rpow_two, ← div_eq_mul_inv]
        exact hker.trans hx3_le
      calc ‖logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (1024 * p ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
            mul_le_mul hld hker' (norm_nonneg _) (by positivity)
        _ = (8192 * C₁ * p ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
        _ = (8192 * C₁ * p ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add h1t_pos]; norm_num
    obtain ⟨hIoi74_int, hIoi74_val⟩ := integral_Ioi_one_add_rpow_neg_seven_fourths_t187 hT'_pos.le
    have hIoi_rpow_le : (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * p ^ (-3 : ℝ) := by
      rw [hIoi74_val]
      have h1T' : p ^ 4 ≤ 1 + T' := by linarith
      have hpow_le : (1 + T') ^ (-(3 / 4 : ℝ)) ≤ (p ^ 4) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1T' (by norm_num)
      have hp_pow : (p ^ 4) ^ (-(3 / 4 : ℝ)) = p ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast p 4, ← Real.rpow_mul hp_pos.le, Nat.cast_ofNat]
        congr 1; norm_num
      rw [hp_pow] at hpow_le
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
    have hpp : p ^ 3 * p ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_natCast p 3, Nat.cast_ofNat, ← Real.rpow_add hp_pos]; norm_num
    have h_Ioi_tail :
        ‖∫ t : ℝ in Set.Ioi T',
            (-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * p ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := hT'_pos.trans ht
        simpa [abs_of_pos ht_pos] using h_integrand_bnd t
      calc ‖∫ t : ℝ in Set.Ioi T', _‖
          ≤ ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * p ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * p ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * p ^ 3) * ((4 / 3 : ℝ) * p ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (p ^ 3 * p ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (p ^ 3 * p ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hpp, mul_one]
    have h_Iio_tail :
        ‖∫ t : ℝ in Set.Iio (-T'),
            (-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have himg_neg : Neg.neg '' Set.Ioi T' = Set.Iio (-T') := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨v, hv, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖) =
            ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv f ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv f ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * p ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (hT'_pos.trans ht)]
        simpa [ht_abs] using h_integrand_bnd (-t)
      calc ‖∫ t : ℝ in Set.Iio (-T'), _‖
          ≤ ∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ in Set.Ioi T', _ := hcov_neg
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * p ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.comp_neg.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * p ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * p ^ 3) * ((4 / 3 : ℝ) * p ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (p ^ 3 * p ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (p ^ 3 * p ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hpp, mul_one]
    have h_total_tail :
        ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv f ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 22000 * C₁ := by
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

private lemma quarterLine_sharp_zeroSum_rem_scaled_one_t187
    {C₁ p x hx T' : ℝ} {L : List ℂ} {G : ℂ → ℂ}
    (hC₁ : 0 < C₁) (hx_ge : 1000000 ≤ x) (hxp : x ≤ p)
    (hhx_pos : 0 < hx) (hhx2 : hx ≤ x / 4) (hhx_sq : hx ^ 2 ≤ 4 * x)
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
    (hHoriz : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + p ^ (4 : ℕ))) ^ 2 ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + p ^ (4 : ℕ))) ^ 2) :
    |(secondDiffPsiOne x hx - hx ^ 2) +
        (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum).re| ≤
      20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
  have hx_pos : 0 < x := by linarith
  have hp_pos : 0 < p := by linarith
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
    fun y hy ↦ integrable_smoothedPerron_one_re2_t187 (fun t ↦ (hVert t).2) hC₁ hy
  have hi0 := hsp_int x (by linarith)
  have hi1 := hsp_int (x + hx) (by linarith)
  have hi2 := hsp_int (x + 2 * hx) (by linarith)
  have hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * hx)
              ((2 : ℂ) + (t : ℂ) * Complex.I) -
            2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + hx)
              ((2 : ℂ) + (t : ℂ) * Complex.I)) +
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      ext t
      dsimp [smoothedPerronIntegrand, secondDiffKernel]
      ring
    rw [heq]
    exact (hi2.sub (hi1.const_mul 2)).add hi0
  have hcomb :
      ((secondDiffPsiOne x hx - hx ^ 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hp0 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ x)
    have hp1 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ x + hx)
    have hp2 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ x + 2 * hx)
    have h_lhs_real :
        secondDiffPsiOne x hx - hx ^ 2 =
          (psiOne (x + 2 * hx) - (x + 2 * hx) ^ 2 / 2) -
            2 * (psiOne (x + hx) - (x + hx) ^ 2 / 2) +
            (psiOne x - x ^ 2 / 2) +
            ((x + 2 * hx) - 2 * (x + hx) + x) := by
      have hmt := secondDiffPsiOne_mainTerm_eq x hx
      dsimp [secondDiffPsiOne]
      linarith
    have h_lhs :
        ((secondDiffPsiOne x hx - hx ^ 2 : ℝ) : ℂ) =
          ((psiOne (x + 2 * hx) - (x + 2 * hx) ^ 2 / 2 : ℝ) : ℂ) -
            2 * ((psiOne (x + hx) - (x + hx) ^ 2 / 2 : ℝ) : ℂ) +
            ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) +
            (((x + 2 * hx : ℝ) : ℂ) - 2 * ((x + hx : ℝ) : ℂ) + (x : ℂ)) := by
      simpa using congrArg ((↑) : ℝ → ℂ) h_lhs_real
    have h_int_comb :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * hx)
                ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          2 * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + hx)
                ((2 : ℂ) + (t : ℂ) * Complex.I))) +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      have hfactor :
          (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * hx)
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) -
            2 * ((1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + hx)
                  ((2 : ℂ) + (t : ℂ) * Complex.I))) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) =
            (1 / (2 * Real.pi) : ℂ) *
              ((∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * hx)
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) -
                2 * (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + hx)
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) +
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                  ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
      rw [hfactor]
      congr 1
      rw [← MeasureTheory.integral_const_mul (2 : ℂ),
        ← MeasureTheory.integral_sub hi2 (hi1.const_mul 2)]
      have hadd_eq :
          (∫ a : ℝ,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * hx)
                  ((2 : ℂ) + (a : ℂ) * Complex.I) -
                2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + hx)
                  ((2 : ℂ) + (a : ℂ) * Complex.I)) +
            ∫ a : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((2 : ℂ) + (a : ℂ) * Complex.I) =
          ∫ a : ℝ,
            (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * hx)
                ((2 : ℂ) + (a : ℂ) * Complex.I) -
              2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + hx)
                ((2 : ℂ) + (a : ℂ) * Complex.I)) +
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((2 : ℂ) + (a : ℂ) * Complex.I) :=
        (MeasureTheory.integral_add (hi2.sub (hi1.const_mul 2)) hi0).symm
      rw [hadd_eq]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp [smoothedPerronIntegrand, secondDiffKernel]
      ring
    rw [h_lhs, hp2, hp1, hp0, ← h_int_comb]
    push_cast
    ring
  have hK_diff : DifferentiableOn ℂ (secondDiffKernel x hx)
      (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
    refine (differentiableOn_secondDiffKernel hx_pos hhx_pos.le).mono fun s hs ↦ ?_
    have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at hre
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
  have hsplit :
      (∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T')..T',
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hF₂_int]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  have hsh := rect_shift_logDeriv_quarter_of_factorization
    (f := entireL (1 : DirichletCharacter ℂ 1)) (G := G) (K := secondDiffKernel x hx)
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
      (list_prod_sub_ne_zero_t187 L w fun ρ hρ h0 ↦ ?_)
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  have hB := pieceB_quarter_line_sharp_scaled_t187 (entireL (1 : DirichletCharacter ℂ 1))
    hC₁ hx_ge hxp hhx_pos hhx2 hhx_sq hT'_le hT_le (fun t ↦ (hVert t).1) hlog_re14_cont
  have hC := pieceC_horiz_tail_bound_scaled_t187 (entireL (1 : DirichletCharacter ℂ 1))
    hC₁ (by linarith) hxp hhx_pos hhx2 hT_le (fun t ↦ (hVert t).2) hHoriz hF₂_int
  have h1_le_p34log : 1 ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by
    have hp34_ge1 : 1 ≤ p ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog1 : 1 ≤ Real.log p := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by gcongr
  have hC' : 20000 * C₁ ≤ 20000 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
    calc 20000 * C₁ = 20000 * C₁ * 1 := by ring
      _ ≤ 20000 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by gcongr
  have hsum_eq :
      ((secondDiffPsiOne x hx - hx ^ 2 : ℝ) : ℂ) +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum) =
        (1 / (2 * Real.pi) : ℂ) *
            (∫ y : ℝ in (-T')..T',
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((u : ℂ) + (T' : ℂ) * Complex.I)) -
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                    ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [hcomb, hsplit, mul_add, hsh]
    ring
  have hre_eq :
      (secondDiffPsiOne x hx - hx ^ 2) +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum).re =
        (((secondDiffPsiOne x hx - hx ^ 2 : ℝ) : ℂ) +
          ((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
  rw [hre_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hsum_eq]
  refine (norm_add_le _ _).trans ?_
  linarith [hB, hC, hC']

private lemma quarterLine_sharp_zeroSum_rem_scaled_char_t187 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {C₁ p x hx T' : ℝ} {L : List ℂ} {G : ℂ → ℂ}
    (hC₁ : 0 < C₁) (hx_ge : 1000000 ≤ x) (hxp : x ≤ p)
    (hhx_pos : 0 < hx) (hhx2 : hx ≤ x / 4) (hhx_sq : hx ^ 2 ≤ 4 * x)
    (hT_le : p ^ (4 : ℕ) ≤ T') (hT'_le : T' ≤ p ^ (4 : ℕ) + 1)
    (hVert : ∀ t : ℝ,
      ‖logDeriv (entireL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|) ∧
      ‖logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hG_diff : Differentiable ℂ G)
    (hG_nz : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -(p ^ (4 : ℕ) + 1) ≤ w.im → w.im ≤ p ^ (4 : ℕ) + 1 → G w ≠ 0)
    (hProd : ∀ w : ℂ, entireL χ w = G w * (L.map (fun ρ ↦ w - ρ)).prod)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ p ^ (4 : ℕ) + 3 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T')
    (hHoriz : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
      ‖logDeriv (entireL χ) ((u : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + p ^ (4 : ℕ))) ^ 2 ∧
      ‖logDeriv (entireL χ) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + p ^ (4 : ℕ))) ^ 2) :
    |(psiOneChar χ (x + 2 * hx) - 2 * psiOneChar χ (x + hx) + psiOneChar χ x).re +
        (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum).re| ≤
      20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
  have hx_pos : 0 < x := by linarith
  have hp_pos : 0 < p := by linarith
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
        smoothedPerronIntegrand χ y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    fun y hy ↦ integrable_smoothedPerron_char_re2_t187 hχ (fun t ↦ (hVert t).2) hC₁ hy
  have hi0 := hsp_int x (by linarith)
  have hi1 := hsp_int (x + hx) (by linarith)
  have hi2 := hsp_int (x + 2 * hx) (by linarith)
  have hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ ↦
        (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (smoothedPerronIntegrand χ (x + 2 * hx) ((2 : ℂ) + (t : ℂ) * Complex.I) -
            2 * smoothedPerronIntegrand χ (x + hx) ((2 : ℂ) + (t : ℂ) * Complex.I)) +
            smoothedPerronIntegrand χ x ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      ext t
      dsimp [smoothedPerronIntegrand, secondDiffKernel]
      ring
    rw [heq]
    exact (hi2.sub (hi1.const_mul 2)).add hi0
  have hcomb :
      psiOneChar χ (x + 2 * hx) - 2 * psiOneChar χ (x + hx) + psiOneChar χ x =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hp0 := psiOneChar_eq_smoothedPerron_vertical_two hχ (by linarith : 1 ≤ x)
    have hp1 := psiOneChar_eq_smoothedPerron_vertical_two hχ (by linarith : 1 ≤ x + hx)
    have hp2 := psiOneChar_eq_smoothedPerron_vertical_two hχ (by linarith : 1 ≤ x + 2 * hx)
    unfold psiOneChar
    rw [hp2, hp1, hp0]
    have hfactor :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand χ (x + 2 * hx) ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          2 * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand χ (x + hx) ((2 : ℂ) + (t : ℂ) * Complex.I))) +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand χ x ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          (1 / (2 * Real.pi) : ℂ) *
            ((∫ t : ℝ, smoothedPerronIntegrand χ (x + 2 * hx) ((2 : ℂ) + (t : ℂ) * Complex.I)) -
              2 * (∫ t : ℝ, smoothedPerronIntegrand χ (x + hx) ((2 : ℂ) + (t : ℂ) * Complex.I)) +
              (∫ t : ℝ, smoothedPerronIntegrand χ x ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
    rw [hfactor]
    congr 1
    rw [← MeasureTheory.integral_const_mul (2 : ℂ),
      ← MeasureTheory.integral_sub hi2 (hi1.const_mul 2)]
    have hadd_eq :
        (∫ a : ℝ,
            smoothedPerronIntegrand χ (x + 2 * hx) ((2 : ℂ) + (a : ℂ) * Complex.I) -
              2 * smoothedPerronIntegrand χ (x + hx) ((2 : ℂ) + (a : ℂ) * Complex.I)) +
          ∫ a : ℝ, smoothedPerronIntegrand χ x ((2 : ℂ) + (a : ℂ) * Complex.I) =
        ∫ a : ℝ,
          (smoothedPerronIntegrand χ (x + 2 * hx) ((2 : ℂ) + (a : ℂ) * Complex.I) -
              2 * smoothedPerronIntegrand χ (x + hx) ((2 : ℂ) + (a : ℂ) * Complex.I)) +
            smoothedPerronIntegrand χ x ((2 : ℂ) + (a : ℂ) * Complex.I) :=
      (MeasureTheory.integral_add (hi2.sub (hi1.const_mul 2)) hi0).symm
    rw [hadd_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [smoothedPerronIntegrand, secondDiffKernel]
    ring
  have hK_diff : DifferentiableOn ℂ (secondDiffKernel x hx)
      (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
    refine (differentiableOn_secondDiffKernel hx_pos hhx_pos.le).mono fun s hs ↦ ?_
    have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at hre
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
  have hsplit :
      (∫ t : ℝ, (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T')..T',
          (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hF₂_int]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  have hsh := rect_shift_logDeriv_quarter_of_factorization
    (f := entireL χ) (G := G) (K := secondDiffKernel x hx)
    (L := L) (T' := T') hT'_pos hG_diff hG_nz' hProd hL_mem' hK_diff
  have hlog_re14_cont :
      ContinuousOn (fun t : ℝ ↦
        -logDeriv (entireL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
        (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun t : ℝ ↦ (1 / 4 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hld_eq : logDeriv (entireL χ) = fun s ↦ deriv (entireL χ) s / entireL χ s := by
      ext s; exact logDeriv_apply _ s
    rw [hld_eq]
    have hnum : Continuous (fun t : ℝ ↦
        deriv (entireL χ) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL χ _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
        fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL χ ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL χ).continuous.comp hs_cont
    refine (hnum.continuousOn.div hden.continuousOn fun t ht ↦ ?_).neg
    let w : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I
    change entireL χ w ≠ 0
    rw [hProd w]
    refine mul_ne_zero
      (hG_nz' w (by simp [w]) (by simp [w]; norm_num) (by simp [w]; linarith [ht.1])
        (by simp [w]; linarith [ht.2]))
      (list_prod_sub_ne_zero_t187 L w fun ρ hρ h0 ↦ ?_)
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  have hB := pieceB_quarter_line_sharp_scaled_t187 (entireL χ)
    hC₁ hx_ge hxp hhx_pos hhx2 hhx_sq hT'_le hT_le (fun t ↦ (hVert t).1) hlog_re14_cont
  have hC := pieceC_horiz_tail_bound_scaled_t187 (entireL χ)
    hC₁ (by linarith) hxp hhx_pos hhx2 hT_le (fun t ↦ (hVert t).2) hHoriz hF₂_int
  have h1_le_p34log : 1 ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by
    have hp34_ge1 : 1 ≤ p ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog1 : 1 ≤ Real.log p := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by gcongr
  have hC' : 20000 * C₁ ≤ 20000 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
    calc 20000 * C₁ = 20000 * C₁ * 1 := by ring
      _ ≤ 20000 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by gcongr
  have hsum_eq :
      (psiOneChar χ (x + 2 * hx) - 2 * psiOneChar χ (x + hx) + psiOneChar χ x) +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum) =
        (1 / (2 * Real.pi) : ℂ) *
            (∫ y : ℝ in (-T')..T',
              (-logDeriv (entireL χ) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                secondDiffKernel x hx ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL χ) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((u : ℂ) + (T' : ℂ) * Complex.I)) -
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL χ) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
                (-logDeriv (entireL χ) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x hx ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [hcomb, hsplit, mul_add, hsh]
    ring
  have hre_eq :
      (psiOneChar χ (x + 2 * hx) - 2 * psiOneChar χ (x + hx) + psiOneChar χ x).re +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum).re =
        ((psiOneChar χ (x + 2 * hx) - 2 * psiOneChar χ (x + hx) + psiOneChar χ x) +
          ((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (secondDiffKernel x hx)).sum).re := by
    simp only [Complex.add_re]
  rw [hre_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hsum_eq]
  refine (norm_add_le _ _).trans ?_
  linarith [hB, hC, hC']

end Helpers

/-- **T187.4 (Shared-Zero-List Twisted `ζ` Weierstrass-Factorized Resonant Isolation Under RH)**:
Isolates the `M₁(ρ) = ∑ c_d d^{-ρ}`-twisted resonant zero sum of `∑ c_d * d * secondDiffPsiOne (p / d) (h / d)`
using a single shared Weierstrass factorization of `entireL 1` up to `T₁' ∈ [p^4, p^4 + 1]`. -/
theorem exists_twisted_fejerTent_factorized_resonant_zero_sum_of_rh
    (hRH : RiemannHypothesis) {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (c : ℕ → ℝ) :
    ∃ (C₀ B : ℝ), 0 < C₀ ∧ 0 < B ∧
      ∀ {A p : ℝ}, 2 ≤ A → (D₀ : ℝ) * 1000000 ≤ p →
        let h : ℝ := Real.sqrt p + 1 / 2
        ∃ (T₁' : ℝ) (L₁ : List ℂ) (G₁ : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T₁' ∧ T₁' ≤ p ^ (4 : ℕ) + 1 ∧
          (∀ ρ ∈ L₁, ρ.re = 1 / 2 ∧ |ρ.im| < T₁' ∧
            entireL (1 : DirichletCharacter ℂ 1) ρ = 0) ∧
          (∀ k : ℤ,
            ((L₁.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          DifferentiableOn ℂ G₁ (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁') T₁') ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁') T₁', G₁ w ≠ 0) ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁') T₁',
            entireL (1 : DirichletCharacter ℂ 1) w =
              G₁ w * (L₁.map (fun ρ ↦ w - ρ)).prod) ∧
          |((∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
                c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
              h ^ 2 * (∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d / (d : ℝ))) +
            (((L₁.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦
                  (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
                    (c d : ℂ) * ((d : ℂ) ^ (-ρ))) *
                    fejerTentKernel p h ρ)).sum).re| ≤
            B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by
  classical
  obtain ⟨C₀, C₁, hC₀, hC₁, hVert, hDecomp⟩ := exists_quarterLine_zero_factorization_of_rh hRH
  let S : Finset ℕ := (Finset.Icc 1 D₀).filter Odd
  let C_M : ℝ := ∑ d ∈ S, |c d| / Real.sqrt (d : ℝ)
  let C_D : ℝ := ∑ d ∈ S, |c d| * (d : ℝ)
  have hC_M : 0 ≤ C_M := Finset.sum_nonneg fun d _ ↦ by positivity
  have hC_D : 0 ≤ C_D := Finset.sum_nonneg fun d _ ↦ by positivity
  let B : ℝ := C_M * (256 * C₀) + C_D * (20027 * C₁) + 1
  refine ⟨C₀, B, hC₀, by positivity, ?_⟩
  intro A p hA hpD
  dsimp only
  set h : ℝ := Real.sqrt p + 1 / 2
  have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  have hD₀_ge1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
  have hp_1M : 1000000 ≤ p := by nlinarith
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by dsimp [h]; linarith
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
  have hT_ge2 : 2 ≤ p ^ (4 : ℕ) := by
    have h2p : 2 ≤ p := by linarith
    have h4p2 : 4 ≤ p ^ 2 := by nlinarith
    calc (2 : ℝ) ≤ 4 * 4 := by norm_num
      _ ≤ p ^ 2 * p ^ 2 := by nlinarith
      _ = p ^ (4 : ℕ) := by ring
  obtain ⟨L, T₁', G, hT_le, hT₁'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp (p ^ (4 : ℕ)) hT_ge2
  let L₁ : List ℂ := L.filter (fun ρ ↦ decide (|ρ.im| < T₁'))
  let L_out : List ℂ := L.filter (fun ρ ↦ !decide (|ρ.im| < T₁'))
  let G₁ : ℂ → ℂ := fun w ↦ G w * (L_out.map (fun ρ ↦ w - ρ)).prod
  have hL₁_sub_L : List.Sublist L₁ L := List.filter_sublist
  have hG₁_diff : Differentiable ℂ G₁ := by
    refine hG_diff.fun_mul ?_
    induction L_out with
    | nil => simp
    | cons ρ L_rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (differentiable_id.sub_const ρ).fun_mul ih
  refine ⟨T₁', L₁, G₁, hT_le, hT₁'_le, ?_, ?_, hG₁_diff.differentiableOn, ?_, ?_, ?_⟩
  · intro ρ hρ
    have hρ' := List.mem_filter.mp hρ
    have hρL : ρ ∈ L := hρ'.1
    have hre : ρ.re = 1 / 2 := (hL_mem ρ hρL).1
    have him : |ρ.im| < T₁' := of_decide_eq_true hρ'.2
    have hzero : entireL (1 : DirichletCharacter ℂ 1) ρ = 0 := by
      rw [hProd ρ]
      have hprod0 : (L.map (fun r ↦ ρ - r)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρL, sub_self ρ⟩)
      rw [hprod0, mul_zero]
    exact ⟨hre, him, hzero⟩
  · intro k
    have hnat : (L₁.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
        (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length :=
      (List.Sublist.filter _ hL₁_sub_L).length_le
    refine (Nat.cast_le.mpr hnat).trans ?_
    convert hL_cnt k
  · intro w hw
    have hw_re : 1 / 4 ≤ w.re ∧ w.re ≤ 2 := hw.1
    have hw_im : -T₁' ≤ w.im ∧ w.im ≤ T₁' := hw.2
    have hGw : G w ≠ 0 := hG_nz w hw_re.1 hw_re.2 (by linarith) (by linarith)
    have hOut : (L_out.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
      refine list_prod_sub_ne_zero_t187 L_out w fun ρ hρ h0 ↦ ?_
      have hρ' := List.mem_filter.mp hρ
      have hρL : ρ ∈ L := hρ'.1
      have hnot_lt : ¬ (|ρ.im| < T₁') := by
        intro hlt
        have hd : decide (|ρ.im| < T₁') = true := decide_eq_true hlt
        have h2 := hρ'.2
        simp [hd] at h2
      have hne_T' := (hL_mem ρ hρL).2.2.1
      have hne_negT' := (hL_mem ρ hρL).2.2.2
      have hgt : T₁' < |ρ.im| := by
        rcases lt_or_eq_of_le (le_of_not_gt hnot_lt) with hlt | heq
        · exact hlt
        · exfalso
          rcases le_total 0 ρ.im with h0im | h0im
          · exact hne_T' (by linarith [abs_of_nonneg h0im])
          · exact hne_negT' (by linarith [abs_of_nonpos h0im])
      have hw_abs : |w.im| ≤ T₁' := abs_le.mpr hw_im
      have him_eq : w.im = ρ.im := by
        have := congr_arg Complex.im h0
        simp only [Complex.sub_im, Complex.zero_im] at this
        linarith
      rw [him_eq] at hw_abs
      linarith
    exact mul_ne_zero hGw hOut
  · intro w _
    have hpart := list_prod_filter_partition_t187 L (fun ρ ↦ decide (|ρ.im| < T₁')) (fun ρ ↦ w - ρ)
    rw [hProd w, hpart]
    dsimp [G₁, L₁, L_out]
    ring
  · have hmt := twisted_fejerTent_mainTerm_eq h D₀ c
    have hspec := twisted_fejerTent_spectral_sum_eq hp_pos hh_pos D₀ c (fun _ ↦ (1 : ℝ)) L₁
    have hspec' :
        (∑ d ∈ S,
          c d * (d : ℝ) *
            ((L₁.map (fun ρ ↦ fejerTentKernel (p / (d : ℝ)) (h / (d : ℝ)) ρ)).sum).re) =
        ((L₁.map (fun ρ ↦
          (∑ d ∈ S, (c d : ℂ) * ((d : ℂ) ^ (-ρ))) * fejerTentKernel p h ρ)).sum).re := by
      simpa [S] using hspec
    have hrem_d : ∀ d ∈ S,
        |(secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) +
          ((L₁.map (secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)))).sum).re| ≤
          20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
      intro d hd
      have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_mem.1
      have hdD₀ : (d : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd_mem.2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
      have hx_ge : 1000000 ≤ p / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        calc 1000000 * (d : ℝ) = (d : ℝ) * 1000000 := mul_comm _ _
          _ ≤ (D₀ : ℝ) * 1000000 := by gcongr
          _ ≤ p := hpD
      have hx_le : p / (d : ℝ) ≤ p := div_le_self hp_pos.le hd1
      have hhx_pos : 0 < h / (d : ℝ) := div_pos hh_pos hd_pos
      have hhx2 : h / (d : ℝ) ≤ (p / (d : ℝ)) / 4 := by
        rw [div_div, div_le_div_iff₀ hd_pos (by positivity)]
        calc h * ((d : ℝ) * 4) ≤ (p / 4) * ((d : ℝ) * 4) := by gcongr
          _ = p * (d : ℝ) := by ring
      have hhx_sq : (h / (d : ℝ)) ^ 2 ≤ 4 * (p / (d : ℝ)) := by
        have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        calc (h / (d : ℝ)) ^ 2 = h ^ 2 / (d : ℝ) ^ 2 := by ring
          _ ≤ (4 * p) / (d : ℝ) ^ 2 := by gcongr
          _ ≤ (4 * p) / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hd_pos hd_sq
          _ = 4 * (p / (d : ℝ)) := by ring
      exact quarterLine_sharp_zeroSum_rem_scaled_one_t187 hC₁ hx_ge hx_le hhx_pos hhx2 hhx_sq
        hT_le hT₁'_le hVert hG_diff hG_nz hProd hL_mem hHoriz
    have hsum_rem :
        |((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
            h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
          ((L₁.map (fun ρ ↦
            (∑ d ∈ S, (c d : ℂ) * ((d : ℂ) ^ (-ρ))) * fejerTentKernel p h ρ)).sum).re| ≤
          C_D * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by
      have heq :
          ((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
              h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
            ((L₁.map (fun ρ ↦
              (∑ d ∈ S, (c d : ℂ) * ((d : ℂ) ^ (-ρ))) * fejerTentKernel p h ρ)).sum).re =
          ∑ d ∈ S, c d * (d : ℝ) *
            ((secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) +
              ((L₁.map (secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)))).sum).re) := by
        rw [← hmt, ← hspec', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hker : fejerTentKernel (p / (d : ℝ)) (h / (d : ℝ)) =
            secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) := rfl
        rw [hker]
        ring
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d ∈ S, |c d * (d : ℝ) *
              ((secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) +
                ((L₁.map (secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)))).sum).re)|
          ≤ ∑ d ∈ S, (|c d| * (d : ℝ)) * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
            rw [abs_mul, abs_mul, hd_abs]
            exact mul_le_mul_of_nonneg_left (hrem_d d hd) (by positivity)
        _ = C_D * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by
            rw [← Finset.sum_mul]
    let M₁ : ℂ → ℂ := fun ρ ↦ ∑ d ∈ S, (c d : ℂ) * ((d : ℂ) ^ (-ρ))
    have hM₁_bnd : ∀ ρ ∈ L, ‖M₁ ρ‖ ≤ C_M := fun ρ hρ ↦ by
      have hnorm := norm_dirichletPoly_criticalLine_le D₀ c (fun _ ↦ (1 : ℝ))
        (fun _ ↦ by norm_num) (hL_mem ρ hρ).1
      simpa [M₁, S, C_M] using hnorm
    have htrunc := twisted_band_truncation_le_t187 hC₀ hA hp_1M hT_le hT₁'_le
      (fun ρ hρ ↦ (hL_mem ρ hρ).1) hL_cnt M₁ hC_M hM₁_bnd
    have htrunc_re :
        |((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re -
          (((L₁.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re| ≤
          C_M * (256 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) := by
      have hsub_re :
          ((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re -
            (((L₁.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re =
            ((L₁.map (fun ρ ↦ M₁ ρ * secondDiffKernel p h ρ)).sum -
              ((L₁.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦ M₁ ρ * secondDiffKernel p h ρ)).sum).re := by
        rfl
      rw [hsub_re]
      exact (Complex.abs_re_le_norm _).trans htrunc
    have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
    have hpA : 0 ≤ p / A := by positivity
    have hp34 : 0 ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by positivity
    have hc1 : C_M * (256 * C₀) ≤ B := by
      dsimp [B]
      linarith [mul_nonneg hC_D (by positivity : 0 ≤ 20027 * C₁)]
    have hc2 : C_M * (16 * C₀) + C_D * (20027 * C₁) ≤ B := by
      dsimp [B]
      have : C_M * (16 * C₀) ≤ C_M * (256 * C₀) := by gcongr; linarith
      linarith
    have htri := abs_sub_le
      (((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
          h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
        ((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re)
      0
      (((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re -
        (((L₁.filter (fun ρ ↦
            Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
              |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
          (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re)
    have h_abs_tri :
        |((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
            h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
          (((L₁.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re| ≤
        |((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
            h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
          ((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re| +
        |((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re -
          (((L₁.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re| := by
      have heq :
          ((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
              h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
            (((L₁.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re =
          (((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
              h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
            ((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re) -
          (((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re -
            (((L₁.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re) := by ring
      rw [heq]
      simpa [Real.norm_eq_abs] using norm_sub_le
        (((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
            h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
          ((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re)
        (((L₁.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re -
          (((L₁.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re)
    calc |((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
              h ^ 2 * (∑ d ∈ S, c d / (d : ℝ))) +
            (((L₁.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re|
        ≤ C_D * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) +
            C_M * (256 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) :=
          h_abs_tri.trans (add_le_add hsum_rem htrunc_re)
      _ = (C_M * (256 * C₀)) * (p / A) +
            (C_M * (16 * C₀) + C_D * (20027 * C₁)) * (p ^ ((3 : ℝ) / 4) * Real.log p) := by ring
      _ ≤ B * (p / A) + B * (p ^ ((3 : ℝ) / 4) * Real.log p) :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hpA) (mul_le_mul_of_nonneg_right hc2 hp34)
      _ = B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by ring

private lemma exists_twisted_chiFour_fejerTent_factorized_resonant_zero_sum_of_grh_fixed
    (hGRH : DirichletLNonvanishingRightOfHalf) {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (c : ℕ → ℝ) :
    ∃ (C₀ B : ℝ), 0 < C₀ ∧ 0 < B ∧
      ∀ {A p : ℝ}, 2 ≤ A → (D₀ : ℝ) * 1000000 ≤ p →
        let h : ℝ := Real.sqrt p + 1 / 2
        ∃ (T₄' : ℝ) (L₄ : List ℂ) (G₄ : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T₄' ∧ T₄' ≤ p ^ (4 : ℕ) + 1 ∧
          (∀ ρ ∈ L₄, ρ.re = 1 / 2 ∧ |ρ.im| < T₄' ∧
            entireL chiFourDirichletChar ρ = 0) ∧
          (∀ k : ℤ,
            ((L₄.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          DifferentiableOn ℂ G₄ (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄') ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄', G₄ w ≠ 0) ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄',
            entireL chiFourDirichletChar w =
              G₄ w * (L₄.map (fun ρ ↦ w - ρ)).prod) ∧
          |(∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
              c d * (d : ℝ) * chiFourReal d *
                (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                  2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                  psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
            (((L₄.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦
                  (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
                    ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
                    fejerTentKernel p h ρ)).sum).re| ≤
            B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by
  classical
  have hχ : chiFourDirichletChar ≠ (1 : DirichletCharacter ℂ 4) :=
    chiFourDirichletChar_ne_one_and_natCast.1
  obtain ⟨C₀, C₁, hC₀, hC₁, hVert, hDecomp⟩ :=
    exists_quarterLine_zero_factorization_of_char_grh hχ hGRH
  let S : Finset ℕ := (Finset.Icc 1 D₀).filter Odd
  let C_M : ℝ := ∑ d ∈ S, |c d| / Real.sqrt (d : ℝ)
  let C_D : ℝ := ∑ d ∈ S, |c d| * (d : ℝ)
  have hC_M : 0 ≤ C_M := Finset.sum_nonneg fun d _ ↦ by positivity
  have hC_D : 0 ≤ C_D := Finset.sum_nonneg fun d _ ↦ by positivity
  let B : ℝ := C_M * (256 * C₀) + C_D * (20027 * C₁) + 1
  refine ⟨C₀, B, hC₀, by positivity, ?_⟩
  intro A p hA hpD
  dsimp only
  set h : ℝ := Real.sqrt p + 1 / 2
  have hD₀_ge1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀
  have hp_1M : 1000000 ≤ p := by nlinarith
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_le_2sqrt : h ≤ 2 * Real.sqrt p := by dsimp [h]; linarith
  have hh_sq : h ^ 2 ≤ 4 * p := by
    calc h ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by gcongr
      _ = 4 * Real.sqrt p ^ 2 := by ring
      _ = 4 * p := by rw [Real.sq_sqrt hp_pos.le]
  have hT_ge2 : 2 ≤ p ^ (4 : ℕ) := by
    have h2p : 2 ≤ p := by linarith
    have h4p2 : 4 ≤ p ^ 2 := by nlinarith
    calc (2 : ℝ) ≤ 4 * 4 := by norm_num
      _ ≤ p ^ 2 * p ^ 2 := by nlinarith
      _ = p ^ (4 : ℕ) := by ring
  obtain ⟨L, T₄', G, hT_le, hT₄'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp (p ^ (4 : ℕ)) hT_ge2
  let L₄ : List ℂ := L.filter (fun ρ ↦ decide (|ρ.im| < T₄'))
  let L_out : List ℂ := L.filter (fun ρ ↦ !decide (|ρ.im| < T₄'))
  let G₄ : ℂ → ℂ := fun w ↦ G w * (L_out.map (fun ρ ↦ w - ρ)).prod
  have hL₄_sub_L : List.Sublist L₄ L := List.filter_sublist
  have hG₄_diff : Differentiable ℂ G₄ := by
    refine hG_diff.fun_mul ?_
    induction L_out with
    | nil => simp
    | cons ρ L_rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (differentiable_id.sub_const ρ).fun_mul ih
  refine ⟨T₄', L₄, G₄, hT_le, hT₄'_le, ?_, ?_, hG₄_diff.differentiableOn, ?_, ?_, ?_⟩
  · intro ρ hρ
    have hρ' := List.mem_filter.mp hρ
    have hρL : ρ ∈ L := hρ'.1
    have hre : ρ.re = 1 / 2 := (hL_mem ρ hρL).1
    have him : |ρ.im| < T₄' := of_decide_eq_true hρ'.2
    have hzero : entireL chiFourDirichletChar ρ = 0 := by
      rw [hProd ρ]
      have hprod0 : (L.map (fun r ↦ ρ - r)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρL, sub_self ρ⟩)
      rw [hprod0, mul_zero]
    exact ⟨hre, him, hzero⟩
  · intro k
    have hnat : (L₄.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
        (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length :=
      (List.Sublist.filter _ hL₄_sub_L).length_le
    refine (Nat.cast_le.mpr hnat).trans ?_
    convert hL_cnt k
  · intro w hw
    have hw_re : 1 / 4 ≤ w.re ∧ w.re ≤ 2 := hw.1
    have hw_im : -T₄' ≤ w.im ∧ w.im ≤ T₄' := hw.2
    have hGw : G w ≠ 0 := hG_nz w hw_re.1 hw_re.2 (by linarith) (by linarith)
    have hOut : (L_out.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
      refine list_prod_sub_ne_zero_t187 L_out w fun ρ hρ h0 ↦ ?_
      have hρ' := List.mem_filter.mp hρ
      have hρL : ρ ∈ L := hρ'.1
      have hnot_lt : ¬ (|ρ.im| < T₄') := by
        intro hlt
        have hd : decide (|ρ.im| < T₄') = true := decide_eq_true hlt
        have h2 := hρ'.2
        simp [hd] at h2
      have hne_T' := (hL_mem ρ hρL).2.2.1
      have hne_negT' := (hL_mem ρ hρL).2.2.2
      have hgt : T₄' < |ρ.im| := by
        rcases lt_or_eq_of_le (le_of_not_gt hnot_lt) with hlt | heq
        · exact hlt
        · exfalso
          rcases le_total 0 ρ.im with h0im | h0im
          · exact hne_T' (by linarith [abs_of_nonneg h0im])
          · exact hne_negT' (by linarith [abs_of_nonpos h0im])
      have hw_abs : |w.im| ≤ T₄' := abs_le.mpr hw_im
      have him_eq : w.im = ρ.im := by
        have := congr_arg Complex.im h0
        simp only [Complex.sub_im, Complex.zero_im] at this
        linarith
      rw [him_eq] at hw_abs
      linarith
    exact mul_ne_zero hGw hOut
  · intro w _
    have hpart := list_prod_filter_partition_t187 L (fun ρ ↦ decide (|ρ.im| < T₄')) (fun ρ ↦ w - ρ)
    rw [hProd w, hpart]
    dsimp [G₄, L₄, L_out]
    ring
  · have hspec := twisted_fejerTent_spectral_sum_eq hp_pos hh_pos D₀ c chiFourReal L₄
    have hspec' :
        (∑ d ∈ S,
          c d * (d : ℝ) * chiFourReal d *
            ((L₄.map (fun ρ ↦ fejerTentKernel (p / (d : ℝ)) (h / (d : ℝ)) ρ)).sum).re) =
        ((L₄.map (fun ρ ↦
          (∑ d ∈ S, ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
            fejerTentKernel p h ρ)).sum).re := by
      simpa [S] using hspec
    have hrem_d : ∀ d ∈ S,
        |(psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
            2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
            psiOneChar chiFourDirichletChar (p / (d : ℝ))).re +
          ((L₄.map (secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)))).sum).re| ≤
          20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
      intro d hd
      have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_mem.1
      have hdD₀ : (d : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd_mem.2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
      have hx_ge : 1000000 ≤ p / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        calc 1000000 * (d : ℝ) = (d : ℝ) * 1000000 := mul_comm _ _
          _ ≤ (D₀ : ℝ) * 1000000 := by gcongr
          _ ≤ p := hpD
      have hx_le : p / (d : ℝ) ≤ p := div_le_self hp_pos.le hd1
      have hhx_pos : 0 < h / (d : ℝ) := div_pos hh_pos hd_pos
      have hh2 : h ≤ p / 4 := by
        have : 2 * Real.sqrt p ≤ p / 4 := by
          have : 8 ≤ Real.sqrt p := by linarith
          nlinarith [Real.sq_sqrt hp_pos.le]
        linarith
      have hhx2 : h / (d : ℝ) ≤ (p / (d : ℝ)) / 4 := by
        rw [div_div, div_le_div_iff₀ hd_pos (by positivity)]
        calc h * ((d : ℝ) * 4) ≤ (p / 4) * ((d : ℝ) * 4) := by gcongr
          _ = p * (d : ℝ) := by ring
      have hhx_sq : (h / (d : ℝ)) ^ 2 ≤ 4 * (p / (d : ℝ)) := by
        have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        calc (h / (d : ℝ)) ^ 2 = h ^ 2 / (d : ℝ) ^ 2 := by ring
          _ ≤ (4 * p) / (d : ℝ) ^ 2 := by gcongr
          _ ≤ (4 * p) / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hd_pos hd_sq
          _ = 4 * (p / (d : ℝ)) := by ring
      exact quarterLine_sharp_zeroSum_rem_scaled_char_t187 hχ hC₁ hx_ge hx_le hhx_pos hhx2 hhx_sq
        hT_le hT₄'_le hVert hG_diff hG_nz hProd hL_mem hHoriz
    have hchi_le1 : ∀ d : ℕ, |chiFourReal d| ≤ 1 := fun d ↦ by
      unfold chiFourReal
      split_ifs <;> norm_num
    have hsum_rem :
        |(∑ d ∈ S,
            c d * (d : ℝ) * chiFourReal d *
              (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
          ((L₄.map (fun ρ ↦
            (∑ d ∈ S, ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
              fejerTentKernel p h ρ)).sum).re| ≤
          C_D * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by
      have heq :
          (∑ d ∈ S,
              c d * (d : ℝ) * chiFourReal d *
                (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                  2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                  psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
            ((L₄.map (fun ρ ↦
              (∑ d ∈ S, ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
                fejerTentKernel p h ρ)).sum).re =
          ∑ d ∈ S, c d * (d : ℝ) * chiFourReal d *
            ((psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                psiOneChar chiFourDirichletChar (p / (d : ℝ))).re +
              ((L₄.map (secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)))).sum).re) := by
        rw [← hspec', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hker : fejerTentKernel (p / (d : ℝ)) (h / (d : ℝ)) =
            secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) := rfl
        rw [hker]
        ring
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d ∈ S, |c d * (d : ℝ) * chiFourReal d *
              ((psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                  2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                  psiOneChar chiFourDirichletChar (p / (d : ℝ))).re +
                ((L₄.map (secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)))).sum).re)|
          ≤ ∑ d ∈ S, (|c d| * (d : ℝ)) * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
            rw [abs_mul, abs_mul, abs_mul, hd_abs]
            calc |c d| * (d : ℝ) * |chiFourReal d| * _
                ≤ |c d| * (d : ℝ) * 1 * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by
                  gcongr
                  · exact hchi_le1 d
                  · exact hrem_d d hd
              _ = |c d| * (d : ℝ) * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by ring
        _ = C_D * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) := by
            rw [← Finset.sum_mul]
    let M₄ : ℂ → ℂ := fun ρ ↦
      ∑ d ∈ S, ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))
    have hM₄_bnd : ∀ ρ ∈ L, ‖M₄ ρ‖ ≤ C_M := fun ρ hρ ↦ by
      have hnorm := norm_dirichletPoly_criticalLine_le D₀ c chiFourReal hchi_le1 (hL_mem ρ hρ).1
      simpa [M₄, S, C_M] using hnorm
    have htrunc := twisted_band_truncation_le_t187 hC₀ hA hp_1M hT_le hT₄'_le
      (fun ρ hρ ↦ (hL_mem ρ hρ).1) hL_cnt M₄ hC_M hM₄_bnd
    have htrunc_re :
        |((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re -
          (((L₄.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re| ≤
          C_M * (256 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) := by
      have hsub_re :
          ((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re -
            (((L₄.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re =
            ((L₄.map (fun ρ ↦ M₄ ρ * secondDiffKernel p h ρ)).sum -
              ((L₄.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦ M₄ ρ * secondDiffKernel p h ρ)).sum).re := by
        rfl
      rw [hsub_re]
      exact (Complex.abs_re_le_norm _).trans htrunc
    have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
    have hpA : 0 ≤ p / A := by positivity
    have hp34 : 0 ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by positivity
    have hc1 : C_M * (256 * C₀) ≤ B := by
      dsimp [B]
      linarith [mul_nonneg hC_D (by positivity : 0 ≤ 20027 * C₁)]
    have hc2 : C_M * (16 * C₀) + C_D * (20027 * C₁) ≤ B := by
      dsimp [B]
      have : C_M * (16 * C₀) ≤ C_M * (256 * C₀) := by gcongr; linarith
      linarith
    have h_abs_tri :
        |(∑ d ∈ S,
            c d * (d : ℝ) * chiFourReal d *
              (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
          (((L₄.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re| ≤
        |(∑ d ∈ S,
            c d * (d : ℝ) * chiFourReal d *
              (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
          ((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re| +
        |((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re -
          (((L₄.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re| := by
      have heq :
          (∑ d ∈ S,
              c d * (d : ℝ) * chiFourReal d *
                (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                  2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                  psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
            (((L₄.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re =
          ((∑ d ∈ S,
              c d * (d : ℝ) * chiFourReal d *
                (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                  2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                  psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
            ((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re) -
          (((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re -
            (((L₄.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re) := by ring
      rw [heq]
      simpa [Real.norm_eq_abs] using norm_sub_le
        ((∑ d ∈ S,
            c d * (d : ℝ) * chiFourReal d *
              (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
          ((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re)
        (((L₄.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re -
          (((L₄.filter (fun ρ ↦
              Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
            (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re)
    calc |(∑ d ∈ S,
            c d * (d : ℝ) * chiFourReal d *
              (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
          (((L₄.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re|
        ≤ C_D * (20027 * C₁ * (p ^ ((3 : ℝ) / 4) * Real.log p)) +
            C_M * (256 * C₀ * (p / A) + 16 * C₀ * p ^ ((3 : ℝ) / 4) * Real.log p) :=
          h_abs_tri.trans (add_le_add hsum_rem htrunc_re)
      _ = (C_M * (256 * C₀)) * (p / A) +
            (C_M * (16 * C₀) + C_D * (20027 * C₁)) * (p ^ ((3 : ℝ) / 4) * Real.log p) := by ring
      _ ≤ B * (p / A) + B * (p ^ ((3 : ℝ) / 4) * Real.log p) :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hpA) (mul_le_mul_of_nonneg_right hc2 hp34)
      _ = B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by ring

/-- **T187.5 (Shared-Zero-List Twisted `L(·, χ_{-4})` Weierstrass-Factorized Resonant Isolation Under GRH)**:
Isolates the `M₄(ρ) = ∑ c_d χ_{-4}(d) d^{-ρ}`-twisted resonant zero sum of `χ_{-4}` second differences
using a single shared Weierstrass factorization of `entireL chiFourDirichletChar` up to `T₄' ∈ [p^4, p^4 + 1]`. -/
theorem exists_twisted_chiFour_fejerTent_factorized_resonant_zero_sum_of_grh
    (hGRH : DirichletLNonvanishingRightOfHalf) {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (c : ℕ → ℝ) :
    ∃ (C₀ B : ℝ), 0 < C₀ ∧ 0 < B ∧
      ∀ {A p : ℝ}, 2 ≤ A → (D₀ : ℝ) * 1000000 ≤ p →
        let h : ℝ := Real.sqrt p + 1 / 2
        ∃ (T₄' : ℝ) (L₄ : List ℂ) (G₄ : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T₄' ∧ T₄' ≤ p ^ (4 : ℕ) + 1 ∧
          (∀ ρ ∈ L₄, ρ.re = 1 / 2 ∧ |ρ.im| < T₄' ∧
            entireL chiFourDirichletChar ρ = 0) ∧
          (∀ k : ℤ,
            ((L₄.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          DifferentiableOn ℂ G₄ (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄') ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄', G₄ w ≠ 0) ∧
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄',
            entireL chiFourDirichletChar w =
              G₄ w * (L₄.map (fun ρ ↦ w - ρ)).prod) ∧
          |(∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
              c d * (d : ℝ) *
                (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                  2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
                  psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
            (((L₄.filter (fun ρ ↦
                  Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                    |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
                (fun ρ ↦
                  (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
                    ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
                    fejerTentKernel p h ρ)).sum).re| ≤
            B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) := by
  sorry

section EndgameHelpers

private noncomputable def psiOneChiFour_t187 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    chiFourReal n * ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))

private lemma psiOneChar_chiFour_re_t187 (x : ℝ) :
    (psiOneChar chiFourDirichletChar x).re = psiOneChiFour_t187 x := by
  unfold psiOneChar psiOneChiFour_t187
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [chiFourDirichletChar_ne_one_and_natCast.2 n]
  have hcast :
      (chiFourReal n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) * ((x : ℂ) - (n : ℂ)) =
        ((chiFourReal n * ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

private lemma psiOneChiFour_eq_sum_max_t187 {x B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    psiOneChiFour_t187 x =
      ∑ m ∈ Finset.Ioc 0 ⌊B⌋₊,
        chiFourReal m * ArithmeticFunction.vonMangoldt m * max (x - (m : ℝ)) 0 := by
  unfold psiOneChiFour_t187
  have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc]
  have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊B⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxB)
  have hcongr :
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
          chiFourReal m * ArithmeticFunction.vonMangoldt m * (x - (m : ℝ)) =
        ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
          chiFourReal m * ArithmeticFunction.vonMangoldt m * max (x - (m : ℝ)) 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : (m : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm).2) (Nat.floor_le hx0)
    rw [max_eq_left (sub_nonneg.mpr hm_le)]
  rw [hcongr]
  refine Finset.sum_subset hsub fun m hmB hmx ↦ ?_
  have hm_gt : ⌊x⌋₊ < m := by
    simp only [Finset.mem_Ioc, not_and, not_le] at hmB hmx
    exact hmx hmB.1
  have hx_lt : x < (m : ℝ) := (Nat.floor_lt hx0).mp hm_gt
  rw [max_eq_right (sub_nonpos.mpr hx_lt.le), mul_zero]

private lemma fejerTentWeight_eq_max_diff_t187 {a h : ℝ} (hh : 0 ≤ h) (m : ℕ) :
    max (a + 2 * h - (m : ℝ)) 0 - 2 * max (a + h - (m : ℝ)) 0 + max (a - (m : ℝ)) 0 =
      fejerTentWeight a h m := by
  unfold fejerTentWeight
  rcases le_or_gt (m : ℝ) (a + h) with hm1 | hm1
  · rw [abs_of_nonpos (sub_nonpos.mpr hm1)]
    rcases le_or_gt (m : ℝ) a with hm0 | hm0
    · rw [max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · have hmax1 : max (a + h - (m : ℝ)) 0 = 0 := max_eq_right (by linarith)
    have hmax2 : max (a - (m : ℝ)) 0 = 0 := max_eq_right (by linarith)
    rw [abs_of_pos (sub_pos.mpr hm1), hmax1, hmax2]
    rcases le_or_gt (m : ℝ) (a + 2 * h) with hm2 | hm2
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring

private lemma psiOneChiFour_second_diff_eq_sum_fejerTent_t187 {p h : ℝ} (hp : 0 ≤ p) (hh : 0 < h) :
    psiOneChiFour_t187 (p + 2 * h) - 2 * psiOneChiFour_t187 (p + h) + psiOneChiFour_t187 p =
      ∑ m ∈ Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊,
        chiFourReal m * ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m := by
  have h1 := psiOneChiFour_eq_sum_max_t187 (by linarith : 0 ≤ p + 2 * h) le_rfl
  have h2 := psiOneChiFour_eq_sum_max_t187 (by linarith : 0 ≤ p + h) (by linarith : p + h ≤ p + 2 * h)
  have h3 := psiOneChiFour_eq_sum_max_t187 hp (by linarith : p ≤ p + 2 * h)
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hcongr :
      ∑ m ∈ Finset.Ioc 0 ⌊p + 2 * h⌋₊,
          (chiFourReal m * ArithmeticFunction.vonMangoldt m * max (p + 2 * h - (m : ℝ)) 0 -
            2 * (chiFourReal m * ArithmeticFunction.vonMangoldt m * max (p + h - (m : ℝ)) 0) +
            chiFourReal m * ArithmeticFunction.vonMangoldt m * max (p - (m : ℝ)) 0) =
        ∑ m ∈ Finset.Ioc 0 ⌊p + 2 * h⌋₊,
          chiFourReal m * ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← fejerTentWeight_eq_max_diff_t187 hh.le m]
    ring
  rw [hcongr]
  refine (Finset.sum_subset (Finset.Ioc_subset_Ioc_left (Nat.zero_le _)) fun m hm0 hmp ↦ ?_).symm
  simp only [Finset.mem_Ioc] at hm0 hmp
  have hm_le_fl : m ≤ ⌊p⌋₊ := by
    by_contra! hlt
    exact hmp ⟨hlt, hm0.2⟩
  have hm_le : (m : ℝ) ≤ p := le_trans (Nat.cast_le.mpr hm_le_fl) (Nat.floor_le hp)
  unfold fejerTentWeight
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), mul_zero]

private lemma fejerTent_mul_one_mod_four_decomp_t187 {x hx : ℝ} {d : ℕ}
    (hx0 : 0 ≤ x) (hhx : 0 < hx) (hd : Odd d) :
    2 * (∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + 2 * hx⌋₊).filter (fun k ↦ (d * k) % 4 = 1),
          ArithmeticFunction.vonMangoldt k * fejerTentWeight x hx k) =
      secondDiffPsiOne x hx +
        chiFourReal d *
          (psiOneChar chiFourDirichletChar (x + 2 * hx) -
            2 * psiOneChar chiFourDirichletChar (x + hx) +
            psiOneChar chiFourDirichletChar x).re -
        (∑ k ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + 2 * hx⌋₊).filter (fun k ↦ ¬ Odd k),
          ArithmeticFunction.vonMangoldt k * fejerTentWeight x hx k) := by
  unfold secondDiffPsiOne
  rw [psiOne_second_diff_eq_sum_fejerTent hx0 hhx]
  have hre :
      (psiOneChar chiFourDirichletChar (x + 2 * hx) -
          2 * psiOneChar chiFourDirichletChar (x + hx) +
          psiOneChar chiFourDirichletChar x).re =
        psiOneChiFour_t187 (x + 2 * hx) - 2 * psiOneChiFour_t187 (x + hx) + psiOneChiFour_t187 x := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, psiOneChar_chiFour_re_t187]
  rw [hre, psiOneChiFour_second_diff_eq_sum_fejerTent_t187 hx0 hhx]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd_mod2 : d % 2 = 1 := Nat.odd_iff.mp hd
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hd4 with hd1 | hd3 <;> rcases hk4 with hk0 | hk1 | hk2 | hk3
  · have hdk : (d * k) % 4 = 0 := by rw [Nat.mul_mod, hd1, hk0]
    have hk_mod2 : k % 2 = 0 := by omega
    have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [chiFourReal, hd1, hd_mod2, hk_mod2, hdk, hk_even]
  · have hdk : (d * k) % 4 = 1 := by rw [Nat.mul_mod, hd1, hk1]
    have hk_mod2 : k % 2 = 1 := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr hk_mod2
    simp [chiFourReal, hd1, hd_mod2, hk1, hk_mod2, hdk, hk_odd]; ring
  · have hdk : (d * k) % 4 = 2 := by rw [Nat.mul_mod, hd1, hk2]
    have hk_mod2 : k % 2 = 0 := by omega
    have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [chiFourReal, hd1, hd_mod2, hk_mod2, hdk, hk_even]
  · have hdk : (d * k) % 4 = 3 := by rw [Nat.mul_mod, hd1, hk3]
    have hk_mod2 : k % 2 = 1 := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr hk_mod2
    simp [chiFourReal, hd1, hd_mod2, hk3, hk_mod2, hdk, hk_odd]
  · have hdk : (d * k) % 4 = 0 := by rw [Nat.mul_mod, hd3, hk0]
    have hk_mod2 : k % 2 = 0 := by omega
    have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [chiFourReal, hd3, hd_mod2, hk_mod2, hdk, hk_even]
  · have hdk : (d * k) % 4 = 3 := by rw [Nat.mul_mod, hd3, hk1]
    have hk_mod2 : k % 2 = 1 := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr hk_mod2
    simp [chiFourReal, hd3, hd_mod2, hk1, hk_mod2, hdk, hk_odd]
  · have hdk : (d * k) % 4 = 2 := by rw [Nat.mul_mod, hd3, hk2]
    have hk_mod2 : k % 2 = 0 := by omega
    have hk_even : ¬ Odd k := by rw [Nat.odd_iff]; omega
    simp [chiFourReal, hd3, hd_mod2, hk_mod2, hdk, hk_even]
  · have hdk : (d * k) % 4 = 1 := by rw [Nat.mul_mod, hd3, hk3]
    have hk_mod2 : k % 2 = 1 := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr hk_mod2
    simp [chiFourReal, hd3, hd_mod2, hk3, hk_mod2, hdk, hk_odd]; ring

private lemma sum_Ioc_not_odd_vonMangoldt_le_log_t187 {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) :
    ∑ m ∈ (Finset.Ioc a b).filter (fun m ↦ ¬ Odd m), ArithmeticFunction.vonMangoldt m ≤
      Real.log (b : ℝ) := by
  have h1 := (psi_sub_psiOdd_bounds hab hb).2
  have hpsi : (∑ m ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt m) =
      Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) := by
    have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
    have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
    have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
    rw [hsdiff] at h
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
    linarith
  have hpsiOdd : (∑ m ∈ (Finset.Ioc a b).filter Odd, ArithmeticFunction.vonMangoldt m) =
      psiOdd (b : ℝ) - psiOdd (a : ℝ) := by
    have hsub : (Finset.Ioc 0 a).filter Odd ⊆ (Finset.Ioc 0 b).filter Odd :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hab)
    have hsdiff : (Finset.Ioc 0 b).filter Odd \ (Finset.Ioc 0 a).filter Odd =
        (Finset.Ioc a b).filter Odd := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hk0, hkb⟩, hkodd⟩, hnot⟩
        refine ⟨⟨?_, hkb⟩, hkodd⟩
        by_contra hle
        exact hnot ⟨⟨hk0, by omega⟩, hkodd⟩
      · rintro ⟨⟨hka, hkb⟩, hkodd⟩
        refine ⟨⟨⟨by omega, hkb⟩, hkodd⟩, ?_⟩
        rintro ⟨⟨_, hka'⟩, _⟩
        omega
    have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
    rw [hsdiff] at h
    rw [psiOdd, psiOdd, Nat.floor_natCast, Nat.floor_natCast]
    linarith
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc a b) Odd
    ArithmeticFunction.vonMangoldt).symm
  linarith

private lemma theta_sub_theta_le_log_of_sub_le_one_t187 {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b - a ≤ 1) (hB1 : 1 ≤ B) (hbB : b ≤ B) :
    Chebyshev.theta b - Chebyshev.theta a ≤ Real.log B := by
  have hfl_le : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hfl_le_succ : ⌊b⌋₊ ≤ ⌊a⌋₊ + 1 := by
    rw [← Nat.floor_add_one ha]
    exact Nat.floor_mono (by linarith)
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB1
  rcases Nat.le_iff_lt_or_eq.mp hfl_le with hlt | heq
  · have hsucc : ⌊b⌋₊ = ⌊a⌋₊ + 1 := by omega
    unfold Chebyshev.theta
    rw [hsucc, Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    simp only [add_sub_cancel_left]
    split_ifs
    · refine Real.log_le_log (by positivity) ?_
      have hcast : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ b := by
        rw [← hsucc]
        exact Nat.floor_le (le_trans ha hab)
      exact le_trans hcast hbB
    · exact hlogB_nonneg
  · unfold Chebyshev.theta
    rw [heq, sub_self]
    exact hlogB_nonneg

private lemma sum_counterexampleInterval_not_prime_vonMangoldt_le_t187 {n : ℕ}
    (hn : 1000000 ≤ nthPrime n) :
    ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m ≤
      2 * (Real.log ((Real.sqrt (nthPrime n : ℝ) + 1) ^ 2)) ^ 2 := by
  set p : ℝ := (nthPrime n : ℝ)
  set b : ℝ := (Real.sqrt p + 1) ^ 2
  have hp_ge : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hp_ge2 : 2 ≤ p := by linarith
  have hpb : p ≤ b := by
    dsimp [b]
    have : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith [Real.sqrt_nonneg p]
  have hb2 : 2 ≤ b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hfl_p : ⌊p⌋₊ = nthPrime n := Nat.floor_natCast (nthPrime n)
  have hfl_b : ⌊b⌋₊ = counterexampleUpper n := rfl
  have hpsi_Ioc :
      ∑ m ∈ counterexampleInterval n, ArithmeticFunction.vonMangoldt m =
        Chebyshev.psi b - Chebyshev.psi p := by
    have hsub : Finset.Ioc 0 ⌊p⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono hpb)
    have hsdiff : Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊p⌋₊ = counterexampleInterval n := by
      rw [hfl_p, hfl_b]
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_Ioc, counterexampleInterval]
      omega
    have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
    rw [hsdiff] at h
    rw [Chebyshev.psi, Chebyshev.psi]
    linarith
  have htheta_Ioc :
      ∑ m ∈ (counterexampleInterval n).filter Nat.Prime, ArithmeticFunction.vonMangoldt m =
        Chebyshev.theta b - Chebyshev.theta p := by
    have hprime_lam :
        ∑ m ∈ (counterexampleInterval n).filter Nat.Prime, ArithmeticFunction.vonMangoldt m =
          ∑ m ∈ counterexampleInterval n, if m.Prime then Real.log (m : ℝ) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hmP
      · exact ArithmeticFunction.vonMangoldt_apply_prime hmP
      · rfl
    rw [hprime_lam]
    have hsub : Finset.Ioc 0 ⌊p⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono hpb)
    have hsdiff : Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊p⌋₊ = counterexampleInterval n := by
      rw [hfl_p, hfl_b]
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_Ioc, counterexampleInterval]
      omega
    have h := Finset.sum_sdiff hsub (f := fun m ↦ if m.Prime then Real.log (m : ℝ) else 0)
    rw [hsdiff] at h
    rw [Chebyshev.theta, Chebyshev.theta, Finset.sum_filter, Finset.sum_filter]
    linarith
  have hpart := (Finset.sum_filter_add_sum_filter_not (counterexampleInterval n) Nat.Prime
    ArithmeticFunction.vonMangoldt).symm
  have hdiff_eq :
      (∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime),
          ArithmeticFunction.vonMangoldt m) =
        (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi p - Chebyshev.theta p) := by
    linarith [hpart, hpsi_Ioc, htheta_Ioc]
  rw [hdiff_eq]
  let N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNp : ⌊Real.log p / Real.log 2⌋₊ ≤ N := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log hp_pos hpb) (Real.log_pos (by norm_num)).le
  have hψ_b := Chebyshev.psi_eq_theta_add_sum_theta' hb2 (le_rfl : N ≤ N)
  have hψ_p := Chebyshev.psi_eq_theta_add_sum_theta' hp_ge2 hNp
  have hψ_sub :
      (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi p - Chebyshev.theta p) =
        ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k))) := by
    rw [hψ_b, hψ_p]
    have h1 : (Chebyshev.theta b + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n))) -
        Chebyshev.theta b = ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n)) := by ring
    have h2 : (Chebyshev.theta p + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n))) -
        Chebyshev.theta p = ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n)) := by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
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
          dsimp [b]; norm_num; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
        have h2 : p ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt p := by
          norm_num; rw [← Real.sqrt_eq_rpow]
        rw [h1, h2]; linarith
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
        calc b ^ ((1 : ℝ) / k) - p ^ ((1 : ℝ) / k)
            ≤ (1 / (k : ℝ)) * p ^ ((1 : ℝ) / k - 1) * (b - p) := hmvt
          _ ≤ (1 / 3) * (Real.sqrt p)⁻¹ * (2 * Real.sqrt p + 1) := by rw [hbp]; gcongr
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
    exact theta_sub_theta_le_log_of_sub_le_one_t187 (by positivity) hpow_le hdiff_le hb1 hpow_le_b
  have hlog_b_pos : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hN_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log b := by
    have hcard : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
    have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
      Nat.floor_le (div_nonneg hlog_b_pos (Real.log_pos (by norm_num)).le)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hinv_log2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.log_pos (by norm_num)) (by norm_num)]; linarith
    calc ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
      _ ≤ Real.log b / Real.log 2 := hN_real
      _ = Real.log b * (Real.log 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.log b * 2 := mul_le_mul_of_nonneg_left hinv_log2 hlog_b_pos
      _ = 2 * Real.log b := by ring
  rw [hψ_sub]
  calc ∑ k ∈ Finset.Icc 2 N,
        (Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k)))
      ≤ ∑ _k ∈ Finset.Icc 2 N, Real.log b := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 N).card : ℝ) * Real.log b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log b) * Real.log b := mul_le_mul_of_nonneg_right hN_le hlog_b_pos
    _ = 2 * (Real.log b) ^ 2 := by ring

end EndgameHelpers

/-- **T187.6 (Endgame Gateway `1G'` — Solved-GRH Dirichlet-Polynomial-Twisted Joint `(ζ, L(·, χ_{-4}))` Factorized Resonant Gateway)**:
For any finite odd Dirichlet polynomial twist `c` (`c_1 = 1`, `c_d ≤ 0` for `d ≥ 2`, `∑_{d=1}^{D₀} c_d / d > 0`),
bounding the `(M₁, M₄)`-twisted joint `(ζ, L(·, χ_{-4}))` resonant zero sum by `(μ_c / 2) * p` forces a `1 (mod 4)` prime
in `counterexampleInterval n` and `AndricaAt n` (`while keeping 100% of non-prime-power composites ≤ 0`). -/
theorem exists_twisted_one_mod_four_joint_factorized_resonant_gateway_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf]
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀) (c : ℕ → ℝ)
    (hc1 : c 1 = 1) (hc_neg : ∀ d : ℕ, 2 ≤ d → c d ≤ 0)
    (hμ_pos : 0 < ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d / (d : ℝ)) :
    let μ_c : ℝ := ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, c d / (d : ℝ)
    ∃ (C₀ A : ℝ) (N₀ : ℕ), 0 < C₀ ∧ 2 ≤ A ∧
      ∀ n : ℕ, N₀ ≤ n →
        let p : ℝ := (nthPrime n : ℝ)
        let h : ℝ := Real.sqrt p + 1 / 2
        (∀ (T₁' T₄' : ℝ) (L₁ L₄ : List ℂ) (G₁ G₄ : ℂ → ℂ),
          p ^ (4 : ℕ) ≤ T₁' → T₁' ≤ p ^ (4 : ℕ) + 1 →
          p ^ (4 : ℕ) ≤ T₄' → T₄' ≤ p ^ (4 : ℕ) + 1 →
          (∀ ρ ∈ L₁, ρ.re = 1 / 2 ∧ |ρ.im| < T₁' ∧
            entireL (1 : DirichletCharacter ℂ 1) ρ = 0) →
          (∀ ρ ∈ L₄, ρ.re = 1 / 2 ∧ |ρ.im| < T₄' ∧
            entireL chiFourDirichletChar ρ = 0) →
          (∀ k : ℤ,
            ((L₁.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) →
          (∀ k : ℤ,
            ((L₄.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) →
          DifferentiableOn ℂ G₁ (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁') T₁') →
          DifferentiableOn ℂ G₄ (Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄') →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁') T₁', G₁ w ≠ 0) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄', G₄ w ≠ 0) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₁') T₁',
            entireL (1 : DirichletCharacter ℂ 1) w =
              G₁ w * (L₁.map (fun ρ ↦ w - ρ)).prod) →
          (∀ w ∈ Set.Icc (1 / 4 : ℝ) 2 ×ℂ Set.Icc (-T₄') T₄',
            entireL chiFourDirichletChar w =
              G₄ w * (L₄.map (fun ρ ↦ w - ρ)).prod) →
          (((L₁.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦
                (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
                  (c d : ℂ) * ((d : ℂ) ^ (-ρ))) *
                  fejerTentKernel p h ρ)).sum +
            ((L₄.filter (fun ρ ↦
                Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧
                  |ρ.im| ≤ A * Real.sqrt p * Real.log p)).map
              (fun ρ ↦
                (∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
                  ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))) *
                  fejerTentKernel p h ρ)).sum).re ≤ (μ_c / 2) * p) →
        (∃ q ∈ counterexampleInterval n, q.Prime ∧ q % 4 = 1) ∧ AndricaAt n := by
  intro μ_c
  change 0 < μ_c at hμ_pos
  obtain ⟨C₁, B₁, hC₁, hB₁, hMain₁⟩ :=
    exists_twisted_fejerTent_factorized_resonant_zero_sum_of_rh riemannHypothesis hD₀ c
  obtain ⟨C₄, B₄, hC₄, hB₄, hMain₄⟩ :=
    exists_twisted_chiFour_fejerTent_factorized_resonant_zero_sum_of_grh_fixed Fact.out hD₀ c
  let S : Finset ℕ := (Finset.Icc 1 D₀).filter Odd
  let C_abs : ℝ := ∑ d ∈ S, |c d|
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hD₀⟩, by decide⟩
  have hC_abs_ge1 : 1 ≤ C_abs := by
    have hterm : |c 1| ≤ C_abs :=
      Finset.single_le_sum (fun d _ ↦ abs_nonneg (c d)) h1_mem
    rw [hc1, abs_one] at hterm
    exact hterm
  have hC_abs_pos : 0 < C_abs := by linarith
  let C₀ : ℝ := max C₁ C₄
  let B : ℝ := B₁ + B₄
  let A : ℝ := 16 * B / μ_c + 2
  let N₀ : ℕ := max (D₀ * 1000000)
    (max (Nat.ceil ((128 * B / μ_c) ^ 8)) (Nat.ceil ((16384 * C_abs / μ_c) ^ 4)))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hB : 0 < B := add_pos hB₁ hB₄
  have hA2 : 2 ≤ A := by
    dsimp [A]
    have : 0 ≤ 16 * B / μ_c := by positivity
    linarith
  refine ⟨C₀, A, N₀, hC₀, hA2, fun n hn hBand ↦ ?_⟩
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  have hn_le_p : n ≤ nthPrime n :=
    Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)
  have hpD_nat : D₀ * 1000000 ≤ nthPrime n :=
    (le_max_left _ _).trans (hn.trans hn_le_p)
  have hpD : (D₀ : ℝ) * 1000000 ≤ p := by dsimp [p]; exact_mod_cast hpD_nat
  have hp_1M_nat : 1000000 ≤ nthPrime n := by
    have : 1 * 1000000 ≤ D₀ * 1000000 := Nat.mul_le_mul_right 1000000 hD₀
    omega
  have hp_1M : 1000000 ≤ p := by dsimp [p]; exact_mod_cast hp_1M_nat
  have hp_pos : 0 < p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by linarith)
  obtain ⟨T₁', L₁, G₁, hT₁'_lo, hT₁'_hi, hL₁, hL₁_cnt, hG₁_diff, hG₁_nz, hProd₁, hL₁_err⟩ :=
    hMain₁ hA2 hpD
  obtain ⟨T₄', L₄, G₄, hT₄'_lo, hT₄'_hi, hL₄, hL₄_cnt, hG₄_diff, hG₄_nz, hProd₄, hL₄_err⟩ :=
    hMain₄ hA2 hpD
  have hL₁_cnt' : ∀ k : ℤ,
      ((L₁.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|) := fun k ↦ by
    have hlog_nn : 0 ≤ Real.log (5 + |(k : ℝ)|) :=
      Real.log_nonneg (by linarith [abs_nonneg (k : ℝ)])
    exact (hL₁_cnt k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
  have hL₄_cnt' : ∀ k : ℤ,
      ((L₄.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|) := fun k ↦ by
    have hlog_nn : 0 ≤ Real.log (5 + |(k : ℝ)|) :=
      Real.log_nonneg (by linarith [abs_nonneg (k : ℝ)])
    exact (hL₄_cnt k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn)
  let L₁_res : List ℂ := L₁.filter (fun ρ ↦
    Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧ |ρ.im| ≤ A * Real.sqrt p * Real.log p)
  let L₄_res : List ℂ := L₄.filter (fun ρ ↦
    Real.sqrt p / (A * Real.log p) ≤ |ρ.im| ∧ |ρ.im| ≤ A * Real.sqrt p * Real.log p)
  let M₁ : ℂ → ℂ := fun ρ ↦ ∑ d ∈ S, (c d : ℂ) * ((d : ℂ) ^ (-ρ))
  let M₄ : ℂ → ℂ := fun ρ ↦ ∑ d ∈ S, ((c d * chiFourReal d : ℝ) : ℂ) * ((d : ℂ) ^ (-ρ))
  have hsum_le :
      ((L₁_res.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re +
        ((L₄_res.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re ≤ (μ_c / 2) * p := by
    have hBand' := hBand T₁' T₄' L₁ L₄ G₁ G₄ hT₁'_lo hT₁'_hi hT₄'_lo hT₄'_hi
      hL₁ hL₄ hL₁_cnt' hL₄_cnt' hG₁_diff hG₄_diff hG₁_nz hG₄_nz hProd₁ hProd₄
    simpa [L₁_res, L₄_res, M₁, M₄, S, Complex.add_re] using hBand'
  have hfl_p : ⌊p⌋₊ = nthPrime n := Nat.floor_natCast (nthPrime n)
  have hp2h_eq : p + 2 * h = (Real.sqrt p + 1) ^ 2 := by
    dsimp [h]
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith
  have hfl_U : ⌊p + 2 * h⌋₊ = counterexampleUpper n := by
    rw [hp2h_eq]
    rfl
  have hIoc_eq : Finset.Ioc ⌊p⌋₊ ⌊p + 2 * h⌋₊ = counterexampleInterval n := by
    rw [hfl_p, hfl_U]
    rfl
  have hBA : B * (p / A) < (μ_c / 16) * p := by
    have hA_pos : 0 < A := by linarith only [hA2]
    have hlt : 16 * B < μ_c * A := by
      dsimp [A]
      have hmul : μ_c * (16 * B / μ_c + 2) = 16 * B + 2 * μ_c := by
        field_simp [hμ_pos.ne']
      linarith only [hmul, hμ_pos]
    rw [mul_div_assoc', div_lt_iff₀ hA_pos]
    nlinarith only [hlt, hp_pos]
  have hB_p34 : B * (p ^ ((3 : ℝ) / 4) * Real.log p) ≤ (μ_c / 16) * p := by
    have hN1 : (Nat.ceil ((128 * B / μ_c) ^ 8) : ℝ) ≤ p := by
      dsimp [p]
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (hn.trans hn_le_p)
    have hp_thresh : (128 * B / μ_c) ^ 8 ≤ p := (Nat.le_ceil _).trans hN1
    have hp18 : 128 * B / μ_c ≤ p ^ (1 / 8 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hp_thresh (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    have h128 : 128 * B ≤ μ_c * p ^ (1 / 8 : ℝ) := by
      rw [div_le_iff₀ hμ_pos] at hp18
      calc 128 * B = B * 128 := mul_comm _ _
        _ ≤ p ^ (1 / 8 : ℝ) * μ_c := hp18
        _ = μ_c * p ^ (1 / 8 : ℝ) := mul_comm _ _
    have hlog_bnd := real_log_le_eight_rpow_one_eighth_t187 hp_pos
    have hp_prod : p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ) * p ^ (1 / 8 : ℝ) = p := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      norm_num
    calc B * (p ^ ((3 : ℝ) / 4) * Real.log p)
        ≤ B * (p ^ ((3 : ℝ) / 4) * (8 * p ^ (1 / 8 : ℝ))) := by gcongr
      _ = (128 * B) * (p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ)) / 16 := by ring
      _ ≤ (μ_c * p ^ (1 / 8 : ℝ)) * (p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ)) / 16 := by gcongr
      _ = (μ_c / 16) * (p ^ ((3 : ℝ) / 4) * p ^ (1 / 8 : ℝ) * p ^ (1 / 8 : ℝ)) := by ring
      _ = (μ_c / 16) * p := by rw [hp_prod]
  have hB_tot : B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) < (μ_c / 8) * p := by
    have : B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) =
        B * (p / A) + B * (p ^ ((3 : ℝ) / 4) * Real.log p) := by ring
    linarith
  have hN2 : (Nat.ceil ((16384 * C_abs / μ_c) ^ 4) : ℝ) ≤ p := by
    dsimp [p]
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans (hn.trans hn_le_p)
  have hp_thresh2 : (16384 * C_abs / μ_c) ^ 4 ≤ p := (Nat.le_ceil _).trans hN2
  have hp14 : 16384 * C_abs / μ_c ≤ p ^ (1 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hp_thresh2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have h16384 : 16384 * C_abs ≤ μ_c * p ^ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ hμ_pos] at hp14
    calc 16384 * C_abs = C_abs * 16384 := mul_comm _ _
      _ ≤ p ^ (1 / 4 : ℝ) * μ_c := hp14
      _ = μ_c * p ^ (1 / 4 : ℝ) := mul_comm _ _
  have hb_ge1 : 1 ≤ (Real.sqrt p + 1) ^ 2 := by
    have : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
    nlinarith only [this]
  have hb_le_p2 : (Real.sqrt p + 1) ^ 2 ≤ p ^ 2 := by
    have h1 : (Real.sqrt p + 1) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
      have : Real.sqrt p + 1 ≤ 2 * Real.sqrt p := by linarith only [hsqrt_ge]
      gcongr
    have h2 : (2 * Real.sqrt p) ^ 2 = 4 * p := by rw [mul_pow, Real.sq_sqrt hp_pos.le]; ring
    nlinarith only [h1, h2, hp_1M]
  have hlog_b_le : Real.log ((Real.sqrt p + 1) ^ 2) ≤ 2 * Real.log p := by
    calc Real.log ((Real.sqrt p + 1) ^ 2)
        ≤ Real.log (p ^ 2) := Real.log_le_log (by positivity) hb_le_p2
      _ = 2 * Real.log p := by rw [Real.log_pow, Nat.cast_ofNat]
  have hlog_b_nn : 0 ≤ Real.log ((Real.sqrt p + 1) ^ 2) := Real.log_nonneg hb_ge1
  have hlog_sq : (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 ≤ 256 * p ^ (1 / 4 : ℝ) := by
    have h1 := real_log_le_eight_rpow_one_eighth_t187 hp_pos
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
  have hlog_b_ge1 : 1 ≤ Real.log ((Real.sqrt p + 1) ^ 2) := by
    have hexp : Real.exp 1 ≤ (Real.sqrt p + 1) ^ 2 := by
      have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      nlinarith only [hlt, hsqrt_ge]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((Real.sqrt p + 1) ^ 2) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_le_sq : Real.log ((Real.sqrt p + 1) ^ 2) ≤ (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by
    nlinarith only [hlog_b_ge1]
  have hh_le_2sqrt : h ≤ 2 * Real.sqrt p := by dsimp [h]; linarith
  have hp_34_14 : p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) = p := by
    rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
    norm_num
  have h_prime_pow :
      4 * C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 ≤ (μ_c / 8) * p := by
    calc 4 * C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2
        ≤ 4 * C_abs * (2 * Real.sqrt p) * (256 * p ^ (1 / 4 : ℝ)) := by gcongr
      _ = (2048 * C_abs) * (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ ≤ (16384 * C_abs) * (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ)) / 8 := by
          have : 0 ≤ C_abs * (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ)) := by positivity
          linarith
      _ ≤ (μ_c * p ^ (1 / 4 : ℝ)) * (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ)) / 8 := by gcongr
      _ = (μ_c / 8) * (p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ)) := by ring
      _ = (μ_c / 8) * p := by rw [hp_34_14]
  have h_prime_pow1 :
      4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 ≤ (μ_c / 8) * p := by
    have : 4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 ≤
        4 * C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by
      have : 0 ≤ 4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by positivity
      calc 4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2
          = 1 * (4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2) := by ring
        _ ≤ C_abs * (4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2) := by gcongr
        _ = 4 * C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by ring
    exact this.trans h_prime_pow
  have h_even_bound :
      C_abs * h * Real.log ((Real.sqrt p + 1) ^ 2) ≤ (μ_c / 8) * p := by
    have h1 : C_abs * h * Real.log ((Real.sqrt p + 1) ^ 2) ≤
        4 * C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by
      have : 0 ≤ C_abs * h := by positivity
      calc C_abs * h * Real.log ((Real.sqrt p + 1) ^ 2)
          ≤ C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by gcongr
        _ ≤ 4 * (C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2) := by
            have : 0 ≤ C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by positivity
            linarith
        _ = 4 * C_abs * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by ring
    exact h1.trans h_prime_pow
  have hh_sq_gt : p < h ^ 2 := by
    dsimp [h]
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
    have hrt : 0 < Real.sqrt p := by linarith only [hsqrt_ge]
    nlinarith only [hsq, hrt]
  have hμh2_gt : μ_c * p < μ_c * h ^ 2 := by gcongr
  let W_c : ℕ → ℝ := fun m ↦
    ∑ d ∈ m.divisors.filter (fun d ↦ d ≤ D₀ ∧ Odd d),
      c d * ArithmeticFunction.vonMangoldt (m / d)
  set S_twist : ℝ :=
    ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ m % 4 = 1),
      W_c m * fejerTentWeight p h m
  have hS_twist_eq :
      S_twist =
        ∑ d ∈ S, c d * (d : ℝ) *
          (∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
              (fun k ↦ (d * k) % 4 = 1),
            ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k) := by
    dsimp [S_twist, S, W_c]
    rw [← hIoc_eq]
    exact (twisted_fejerTent_one_mod_four_sum_eq hp_pos.le hh_pos c).symm
  let S_even : ℝ :=
    ∑ d ∈ S, c d * (d : ℝ) *
      (∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
          (fun k ↦ ¬ Odd k),
        ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k)
  have hdecomp_mul :
      2 * S_twist =
        (∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) +
          (∑ d ∈ S, c d * (d : ℝ) * chiFourReal d *
            (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
              2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
              psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) -
          S_even := by
    rw [hS_twist_eq, Finset.mul_sum]
    dsimp [S_even]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd_odd : Odd d := (Finset.mem_filter.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_dec := fejerTent_mul_one_mod_four_decomp_t187
      (div_nonneg hp_pos.le hd_pos.le) (div_pos hh_pos hd_pos) hd_odd
    rw [show p / (d : ℝ) + 2 * (h / (d : ℝ)) = p / (d : ℝ) + 2 * (h / (d : ℝ)) from rfl] at hd_dec
    have hlin :
        c d * (d : ℝ) * (2 * ∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
            (fun k ↦ (d * k) % 4 = 1),
          ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k) =
        2 * (c d * (d : ℝ) * ∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
            (fun k ↦ (d * k) % 4 = 1),
          ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k) := by ring
    rw [← hlin, hd_dec]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have herr₁_lo := (abs_le.mp hL₁_err).1
  have herr₄_lo := (abs_le.mp hL₄_err).1
  change -(B₁ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p)) ≤
    ((∑ d ∈ S, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
        h ^ 2 * μ_c) +
      ((L₁_res.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re at herr₁_lo
  change -(B₄ * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p)) ≤
    (∑ d ∈ S, c d * (d : ℝ) * chiFourReal d *
        (psiOneChar chiFourDirichletChar (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
          2 * psiOneChar chiFourDirichletChar (p / (d : ℝ) + h / (d : ℝ)) +
          psiOneChar chiFourDirichletChar (p / (d : ℝ))).re) +
      ((L₄_res.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re at herr₄_lo
  have hcomb_gt :
      (μ_c / 4) * p < 2 * S_twist + S_even := by
    have hlin :
        μ_c * h ^ 2 -
            (((L₁_res.map (fun ρ ↦ M₁ ρ * fejerTentKernel p h ρ)).sum).re +
              ((L₄_res.map (fun ρ ↦ M₄ ρ * fejerTentKernel p h ρ)).sum).re) -
            B * (p / A + p ^ ((3 : ℝ) / 4) * Real.log p) ≤
          2 * S_twist + S_even := by
      have hB_eq : B = B₁ + B₄ := rfl
      rw [hB_eq]
      linarith only [herr₁_lo, herr₄_lo, hdecomp_mul]
    have hμp_pos : 0 < μ_c * p := mul_pos hμ_pos hp_pos
    calc (μ_c / 4) * p = (1 / 4 : ℝ) * (μ_c * p) := by ring
      _ < (3 / 8 : ℝ) * (μ_c * p) := by linarith only [hμp_pos]
      _ = μ_c * p - (μ_c / 2) * p - (μ_c / 8) * p := by ring
      _ < 2 * S_twist + S_even := by linarith only [hlin, hμh2_gt, hsum_le, hB_tot]
  have hEven_le : S_even ≤ (μ_c / 8) * p := by
    have hS_even_abs : |S_even| ≤ C_abs * h * Real.log ((Real.sqrt p + 1) ^ 2) := by
      dsimp [S_even]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_even : ∀ d ∈ S,
          |c d * (d : ℝ) *
            (∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
                (fun k ↦ ¬ Odd k),
              ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k)| ≤
            |c d| * (h * Real.log ((Real.sqrt p + 1) ^ 2)) := by
        intro d hd
        have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_mem.1
        have hdD₀ : (d : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd_mem.2
        have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
        have hx_ge : 1000000 ≤ p / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          calc 1000000 * (d : ℝ) = (d : ℝ) * 1000000 := mul_comm _ _
            _ ≤ (D₀ : ℝ) * 1000000 := by gcongr
            _ ≤ p := hpD
        have hW_d_nn : ∀ k : ℕ, 0 ≤ fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k := fun k ↦ by
          unfold fejerTentWeight; exact le_max_right _ _
        have hW_d_le : ∀ k : ℕ, fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k ≤ h / (d : ℝ) := fun k ↦ by
          unfold fejerTentWeight
          exact max_le (by linarith [abs_nonneg ((k : ℝ) - (p / (d : ℝ) + h / (d : ℝ)))])
            (div_nonneg hh_pos.le hd_pos.le)
        have hsum_nn :
            0 ≤ ∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
                (fun k ↦ ¬ Odd k),
              ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k :=
          Finset.sum_nonneg fun k _ ↦
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hW_d_nn k)
        have ha_le_b : ⌊p / (d : ℝ)⌋₊ ≤ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊ :=
          Nat.floor_mono (by linarith [div_pos hh_pos hd_pos])
        have hb_ge1 : 1 ≤ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊ :=
          Nat.le_floor (by linarith [div_pos hh_pos hd_pos])
        have hsum_le1 :
            ∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
                (fun k ↦ ¬ Odd k),
              ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k ≤
              (h / (d : ℝ)) *
                ∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
                  (fun k ↦ ¬ Odd k),
                  ArithmeticFunction.vonMangoldt k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k
              ≤ ArithmeticFunction.vonMangoldt k * (h / (d : ℝ)) :=
                mul_le_mul_of_nonneg_left (hW_d_le k) ArithmeticFunction.vonMangoldt_nonneg
            _ = (h / (d : ℝ)) * ArithmeticFunction.vonMangoldt k := mul_comm _ _
        have hlog_d :
            ∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
                (fun k ↦ ¬ Odd k),
              ArithmeticFunction.vonMangoldt k ≤
              Real.log (⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊ : ℝ) :=
          sum_Ioc_not_odd_vonMangoldt_le_log_t187 ha_le_b hb_ge1
        have hb_le_b0 : (⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊ : ℝ) ≤ (Real.sqrt p + 1) ^ 2 := by
          have h1 : (⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊ : ℝ) ≤ p / (d : ℝ) + 2 * (h / (d : ℝ)) :=
            Nat.floor_le (by positivity)
          have h2 : p / (d : ℝ) + 2 * (h / (d : ℝ)) = (p + 2 * h) / (d : ℝ) := by ring
          have h3 : (p + 2 * h) / (d : ℝ) ≤ p + 2 * h := div_le_self (by linarith) hd1
          linarith
        have hlog_b0 : Real.log (⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊ : ℝ) ≤
            Real.log ((Real.sqrt p + 1) ^ 2) :=
          Real.log_le_log (by exact_mod_cast hb_ge1) hb_le_b0
        have hsum_le2 :
            (d : ℝ) *
              (∑ k ∈ (Finset.Ioc ⌊p / (d : ℝ)⌋₊ ⌊p / (d : ℝ) + 2 * (h / (d : ℝ))⌋₊).filter
                  (fun k ↦ ¬ Odd k),
                ArithmeticFunction.vonMangoldt k * fejerTentWeight (p / (d : ℝ)) (h / (d : ℝ)) k) ≤
              h * Real.log ((Real.sqrt p + 1) ^ 2) := by
          calc (d : ℝ) * _
              ≤ (d : ℝ) * ((h / (d : ℝ)) * Real.log ((Real.sqrt p + 1) ^ 2)) := by
                gcongr
                exact hsum_le1.trans (mul_le_mul_of_nonneg_left (hlog_d.trans hlog_b0)
                  (div_nonneg hh_pos.le hd_pos.le))
            _ = h * Real.log ((Real.sqrt p + 1) ^ 2) := by field_simp [hd_pos.ne']
        rw [abs_mul, abs_mul, abs_of_nonneg hd_pos.le, abs_of_nonneg hsum_nn]
        calc |c d| * (d : ℝ) * _
            = |c d| * ((d : ℝ) * _) := by ring
          _ ≤ |c d| * (h * Real.log ((Real.sqrt p + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_le2 (abs_nonneg (c d))
      calc ∑ d ∈ S, |c d * (d : ℝ) * _|
          ≤ ∑ d ∈ S, |c d| * (h * Real.log ((Real.sqrt p + 1) ^ 2)) :=
            Finset.sum_le_sum hterm_even
        _ = (∑ d ∈ S, |c d|) * (h * Real.log ((Real.sqrt p + 1) ^ 2)) :=
            (Finset.sum_mul S (fun d ↦ |c d|) _).symm
        _ = C_abs * h * Real.log ((Real.sqrt p + 1) ^ 2) := by
            dsimp [C_abs]
            ring
    exact (le_abs_self S_even).trans (hS_even_abs.trans h_even_bound)
  have hS_twist_gt : (μ_c / 8) * p < 2 * S_twist := by
    calc (μ_c / 8) * p = (μ_c / 4) * p - (μ_c / 8) * p := by ring
      _ < 2 * S_twist := by linarith only [hcomb_gt, hEven_le]
  have hW_le : ∀ m : ℕ, fejerTentWeight p h m ≤ h := fun m ↦ by
    unfold fejerTentWeight
    exact max_le (sub_le_self h (abs_nonneg ((m : ℝ) - (p + h)))) hh_pos.le
  have hW_nn : ∀ m : ℕ, 0 ≤ fejerTentWeight p h m := fun m ↦ by
    unfold fejerTentWeight
    exact le_max_right _ _
  have hq : ∃ q ∈ counterexampleInterval n, q.Prime ∧ q % 4 = 1 := by
    by_contra hno
    have hsub : (counterexampleInterval n).filter (fun m ↦ m % 4 = 1) ⊆
        (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, fun hmP ↦ hno ⟨m, hm.1, hmP, hm.2⟩⟩
    have hWc_le := (twisted_vonMangoldt_conv_prime_and_composite hD₀ hc1 hc_neg).2.2
    have hS_le1 :
        S_twist ≤ ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ m % 4 = 1),
          ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m := by
      dsimp [S_twist]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hWc_le m) (hW_nn m)
    have hS_le2 :
        ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ m % 4 = 1),
            ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m ≤
          ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime),
            ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hW_nn m)
    have hS_le3 :
        ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime),
            ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m ≤
          h * ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime),
            ArithmeticFunction.vonMangoldt m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      calc ArithmeticFunction.vonMangoldt m * fejerTentWeight p h m
          ≤ ArithmeticFunction.vonMangoldt m * h :=
            mul_le_mul_of_nonneg_left (hW_le m) ArithmeticFunction.vonMangoldt_nonneg
        _ = h * ArithmeticFunction.vonMangoldt m := mul_comm _ _
    have hnp_le := sum_counterexampleInterval_not_prime_vonMangoldt_le_t187 hp_1M_nat
    have hS_le4 : 2 * S_twist ≤ 4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by
      have h2h : 0 ≤ 2 * h := by positivity
      calc 2 * S_twist
          ≤ 2 * (h * ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime),
              ArithmeticFunction.vonMangoldt m) := by linarith only [hS_le1, hS_le2, hS_le3]
        _ = (2 * h) * ∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ m.Prime),
              ArithmeticFunction.vonMangoldt m := by ring
        _ ≤ (2 * h) * (2 * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hnp_le h2h
        _ = 4 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 := by ring
    linarith only [hS_le4, h_prime_pow1, hS_twist_gt]
  refine ⟨hq, ?_⟩
  by_contra hnot
  rcases hq with ⟨q, hq_mem, hq_prime, _⟩
  exact not_prime_of_mem_counterexampleInterval hnot hq_mem hq_prime

end Andrica
