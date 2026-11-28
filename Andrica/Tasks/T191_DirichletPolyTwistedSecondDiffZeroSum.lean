import Andrica.FactorizedResonantGateway
import Andrica.JointModFourFactorizedResonantGateway

/-!
# Task `T191` — Global `D₀ ≤ ⌊p⌋₊` Dirichlet-Polynomial Twisted Second-Difference Critical-Line Zero-Sum Formula & Gateway `1H`

Isolated Neon proof task (`Andrica/Tasks/T191_DirichletPolyTwistedSecondDiffZeroSum.lean`).
Read `Andrica/FactorizedResonantGateway.lean` (`lines 1150–1440` and `1835–2016`),
`Andrica/SecondDiffKernel.lean` (`secondDiffPsiOne`, `secondDiffKernel`, `differentiableOn_secondDiffKernel`), and
`Andrica/QuarterLineResidue.lean` (`rect_shift_logDeriv_quarter_of_factorization`) first!

Gate-0 verified with **`0` violations** across primes and critical-line `ζ`-zeros in
`research/scratch/wave38_gate0_t175_t178_master.py`:
Establishes exact physical-to-spectral scaling `(d : ℂ) * secondDiffKernel (x / d) (h / d) s = (d : ℂ)^(-s) * secondDiffKernel x h s`
and proves the **shared-`(T', L_full, G)` Weierstrass-factorized critical-line zero-sum identity** for arbitrary finite
Dirichlet-polynomial twists `∑_{d ∈ 𝒟} c_d * d * (Δ²_{h/d} ψ_1(p / d) - (h / d)^2)` all the way up to `d ≤ ⌊p⌋₊`,
plus **Solved-GRH Twisted Critical-Line Endgame Gateway `1H`**.

### Exact Step-by-Step Proof Blueprint:
1. **`T191.1` (`mul_secondDiffKernel_div_eq_cpow_neg_mul`)**:
   For `0 < x`, `0 ≤ h`, `1 ≤ d`, and `s : ℂ`:
   `(d : ℂ) * secondDiffKernel (x / (d : ℝ)) (h / (d : ℝ)) s = ((d : ℂ) ^ (-s)) * secondDiffKernel x h s`!
   *18-Line Proof*:
   - Note `hd_pos : (0 : ℝ) < (d : ℝ)` and `hd_ne : (d : ℂ) ≠ 0`.
   - Prove `hpow : ∀ y : ℝ, 0 < y → ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (d : ℂ) ^ (-(s + 1)) * (y : ℂ) ^ (s + 1)`:
     Since `(d : ℂ) ^ (s + 1) * ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (y : ℂ) ^ (s + 1)`
     (`via ← Complex.mul_cpow_ofReal_nonneg hd_pos.le (div_nonneg hy.le hd_pos.le)` + `← Complex.ofReal_mul` + `mul_div_cancel₀`),
     multiply on the left by `(d : ℂ) ^ (-(s + 1))` using `← Complex.cpow_add _ _ hd_ne`!
   - Also `(d : ℂ) * (d : ℂ) ^ (-(s + 1)) = (d : ℂ) ^ (1 : ℂ) * (d : ℂ) ^ (-(s + 1)) = (d : ℂ) ^ (-s)` (`Complex.cpow_one`, `← Complex.cpow_add`).
   - Apply `hpow` at `x + 2 * h > 0`, `x + h > 0`, and `x > 0`, unfold `secondDiffKernel`, and `ring`!

2. **`T191.2` (`exists_dirichletPoly_twisted_secondDiffPsiOne_zeroSum_of_rh`)**:
   Let `M_twist (𝒟 : Finset ℕ) (c : ℕ → ℝ) (s : ℂ) : ℂ := ∑ d ∈ 𝒟, (c d : ℂ) * ((d : ℂ) ^ (-s))` and
   `K_twist (𝒟 : Finset ℕ) (c : ℕ → ℝ) (p h : ℝ) (s : ℂ) : ℂ := M_twist 𝒟 c s * secondDiffKernel p h s`.
   - Key uniform bound on `s.re ≥ 0` (`in particular 1 / 4 ≤ s.re ≤ 2`!):
     For every `d ∈ 𝒟` (`1 ≤ d`), `‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-s.re) ≤ 1`
     (`Complex.norm_cpow_eq_rpow_re_of_pos` + `Real.rpow_le_one_of_one_le_of_nonpos`)!
     Hence **`‖M_twist 𝒟 c s‖ ≤ ∑ d ∈ 𝒟, |c d|`** across ALL `s` with `0 ≤ s.re`!
   - Also `Differentiable ℂ (M_twist 𝒟 c)` holds globally (`each ((d : ℝ) : ℂ) ∈ Complex.slitPlane` since `1 ≤ d`,
     so `Differentiable.const_cpow` applies)!
   - For each `d ∈ 𝒟` (`1 ≤ d` and `(d : ℝ) ≤ p`, so `1 ≤ p / (d : ℝ)`!):
     Just as in `FactorizedResonantGateway.lean` lines `1153–1258`,
     `((secondDiffPsiOne (p / d) (h / d) - (h / d) ^ 2 : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (-logDeriv (entireL 1) (2 + t * I)) * secondDiffKernel (p / d) (h / d) (2 + t * I)`!
   - Multiply by `(c d : ℂ) * (d : ℂ)` and sum over `d ∈ 𝒟` (`MeasureTheory.integral_finset_sum` + `T191.1`):
     `((∑ d ∈ 𝒟, c d * (d : ℝ) * (secondDiffPsiOne (p / d) (h / d) - (h / d) ^ 2) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (-logDeriv (entireL 1) (2 + t * I)) * K_twist 𝒟 c p h (2 + t * I)`!
   - Now shift **ONCE** across `[1 / 4, 2] ×ℂ [-T', T']` (`where (L, T', G) := hDecomp (p ^ 4)` from `exists_quarterLine_zero_factorization_of_rh hRH`!)
     using `rect_shift_logDeriv_quarter_of_factorization` (`exact copy of FactorizedResonantGateway.lean lines 1259–1358` with `K := K_twist 𝒟 c p h`,
     noting `‖K_twist 𝒟 c p h s‖ ≤ (∑ d ∈ 𝒟, |c d|) * ‖secondDiffKernel p h s‖` on all three contour pieces: `Re s = 1 / 4`, `Im s = ±T'`, and `|t| > T'` on `Re s = 2`!)!
   - That yields the exact remainder bound `≤ B₁ * (∑ d ∈ 𝒟, |c d|) * (p ^ (3 / 4 : ℝ) * Real.log p)` for **ONE SHARED `(T', L_full, G)`**!

3. **`T191.3` (`exists_dirichletPoly_twisted_secondDiff_gateway_of_solvedGRH`, Endgame Gateway `1H`)**:
   - Specialize `T191.2` under `riemannHypothesis` (`from [Fact DirichletLNonvanishingRightOfHalf]`) at `p = nthPrime n`, `h = Real.sqrt p + 1 / 2`:
   - Suppose `1 ∈ 𝒟`, `c 1 = 1`, `∀ d ∈ 𝒟, 1 ≤ d ∧ (d : ℝ) ≤ p`, and `∀ d ∈ 𝒟, 2 ≤ d → c d ≤ 0`!
     Notice for EVERY `d ∈ 𝒟` with `2 ≤ d`:
     Since `0 < h / (d : ℝ)`, `0 ≤ secondDiffPsiOne (p / d) (h / d)` by `secondDiffPsiOne_nonneg` (`T39A.1`!),
     and since `c d ≤ 0` and `0 ≤ (d : ℝ)`, **`c d * (d : ℝ) * secondDiffPsiOne (p / d) (h / d) ≤ 0`**!!
   - Therefore:
     `∑ d ∈ 𝒟, c d * (d : ℝ) * secondDiffPsiOne (p / d) (h / d) ≤ secondDiffPsiOne p h`!!
   - Meanwhile the main term is `h ^ 2 * (∑ d ∈ 𝒟, c d / (d : ℝ))` (`since (d : ℝ) * (h / d)^2 = h^2 / d`)!
   - Hence whenever the twisted critical-line zero sum `((L_full.map (fun ρ ↦ (∑ d ∈ 𝒟, (c d : ℂ) * (d : ℂ) ^ (-ρ)) * secondDiffKernel p h ρ)).sum).re`
     is bounded below `(∑ d ∈ 𝒟, c d / (d : ℝ)) * h ^ 2 - 2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 - B₁ * (∑ d ∈ 𝒟, |c d|) * (p ^ (3 / 4 : ℝ) * Real.log p)`,
     we immediately get `2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 < secondDiffPsiOne p h`, forcing `AndricaAt n`
     (`exact same 15-line deduction via secondDiffPsiOne_le_mul_psi_sub + psi_sub_theta_le_explicit / andricaAt_iff_theta_lt_sq as CriticalLineZeroSum.lean lines 560–620`!)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T191.1 (Exact Spectral-Space `(x / d, h / d)` Dirichlet-Twist Scaling of `secondDiffKernel`)**:
For `0 < x`, `0 ≤ h`, `1 ≤ d`, and `s : ℂ`, `(d : ℂ) * secondDiffKernel (x / d) (h / d) s = (d : ℂ)^(-s) * secondDiffKernel x h s`. -/
theorem mul_secondDiffKernel_div_eq_cpow_neg_mul {x h : ℝ} {d : ℕ}
    (hx : 0 < x) (hh : 0 ≤ h) (hd : 1 ≤ d) (s : ℂ) :
    (d : ℂ) * secondDiffKernel (x / (d : ℝ)) (h / (d : ℝ)) s =
      ((d : ℂ) ^ (-s)) * secondDiffKernel x h s := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hpow : ∀ y : ℝ, 0 < y →
      ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (d : ℂ) ^ (-(s + 1)) * (y : ℂ) ^ (s + 1) := by
    intro y hy
    have hmul_eq : (d : ℂ) ^ (s + 1) * ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) = (y : ℂ) ^ (s + 1) := by
      have h1 : (d : ℂ) ^ (s + 1) * ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) =
          ((((d : ℝ) * (y / (d : ℝ)) : ℝ) : ℂ)) ^ (s + 1) := by
        rw [← Complex.ofReal_natCast d,
          ← Complex.mul_cpow_ofReal_nonneg hd_pos.le (div_nonneg hy.le hd_pos.le),
          Complex.ofReal_mul]
      rw [h1, mul_div_cancel₀ y hd_pos.ne']
    calc ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1)
        = (1 : ℂ) * ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) := (one_mul _).symm
      _ = ((d : ℂ) ^ (-(s + 1) + (s + 1))) * ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1) := by
          rw [neg_add_cancel, Complex.cpow_zero]
      _ = (d : ℂ) ^ (-(s + 1)) * ((d : ℂ) ^ (s + 1) * ((y / (d : ℝ) : ℝ) : ℂ) ^ (s + 1)) := by
          rw [Complex.cpow_add _ _ hd_ne]; ring
      _ = (d : ℂ) ^ (-(s + 1)) * (y : ℂ) ^ (s + 1) := by rw [hmul_eq]
  have hd_mul : (d : ℂ) * (d : ℂ) ^ (-(s + 1)) = (d : ℂ) ^ (-s) := by
    calc (d : ℂ) * (d : ℂ) ^ (-(s + 1))
        = (d : ℂ) ^ (1 : ℂ) * (d : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = (d : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (Complex.cpow_add _ _ hd_ne).symm
      _ = (d : ℂ) ^ (-s) := by ring_nf
  rw [secondDiffKernel, secondDiffKernel]
  rw [show x / (d : ℝ) + 2 * (h / (d : ℝ)) = (x + 2 * h) / (d : ℝ) by ring,
    show x / (d : ℝ) + h / (d : ℝ) = (x + h) / (d : ℝ) by ring]
  rw [hpow (x + 2 * h) (by linarith), hpow (x + h) (by linarith), hpow x hx]
  calc (d : ℂ) *
        (((d : ℂ) ^ (-(s + 1)) * ((x + 2 * h : ℝ) : ℂ) ^ (s + 1) -
            2 * ((d : ℂ) ^ (-(s + 1)) * ((x + h : ℝ) : ℂ) ^ (s + 1)) +
            (d : ℂ) ^ (-(s + 1)) * (x : ℂ) ^ (s + 1)) /
          (s * (s + 1)))
      = ((d : ℂ) * (d : ℂ) ^ (-(s + 1))) *
          (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
            (x : ℂ) ^ (s + 1)) /
          (s * (s + 1)) := by ring
    _ = (d : ℂ) ^ (-s) *
          (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
            (x : ℂ) ^ (s + 1)) /
          (s * (s + 1)) := by rw [hd_mul]
    _ = (d : ℂ) ^ (-s) *
          ((((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
              (x : ℂ) ^ (s + 1)) /
            (s * (s + 1))) := by ring

section Helpers

private noncomputable def M_twist (𝒟 : Finset ℕ) (c : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑ d ∈ 𝒟, (c d : ℂ) * ((d : ℂ) ^ (-s))

private noncomputable def K_twist (𝒟 : Finset ℕ) (c : ℕ → ℝ) (p h : ℝ) (s : ℂ) : ℂ :=
  M_twist 𝒟 c s * secondDiffKernel p h s

private lemma norm_M_twist_le {𝒟 : Finset ℕ} {c : ℕ → ℝ}
    (h𝒟 : ∀ d ∈ 𝒟, 1 ≤ d) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖M_twist 𝒟 c s‖ ≤ ∑ d ∈ 𝒟, |c d| := by
  refine (norm_sum_le 𝒟 _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd1 : 1 ≤ d := h𝒟 d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
    Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
  have hrpow : (d : ℝ) ^ (-s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd_ge1 (by linarith)
  calc |c d| * (d : ℝ) ^ (-s.re)
      ≤ |c d| * 1 := mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
    _ = |c d| := mul_one _

private lemma differentiable_M_twist {𝒟 : Finset ℕ} {c : ℕ → ℝ}
    (h𝒟 : ∀ d ∈ 𝒟, 1 ≤ d) :
    Differentiable ℂ (M_twist 𝒟 c) := by
  change Differentiable ℂ (fun s : ℂ ↦ ∑ d ∈ 𝒟, (c d : ℂ) * ((d : ℂ) ^ (-s)))
  rw [show (fun s : ℂ ↦ ∑ d ∈ 𝒟, (c d : ℂ) * ((d : ℂ) ^ (-s))) =
      ∑ d ∈ 𝒟, (fun s : ℂ ↦ (c d : ℂ) * ((d : ℂ) ^ (-s))) by ext s; simp]
  refine Differentiable.sum fun d hd ↦ ?_
  have hd1 : 1 ≤ d := h𝒟 d hd
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  exact ((differentiable_id.neg).const_cpow (Or.inl hd_ne)).const_mul _

private lemma differentiableOn_K_twist {𝒟 : Finset ℕ} {c : ℕ → ℝ} {p h : ℝ}
    (h𝒟 : ∀ d ∈ 𝒟, 1 ≤ d) (hp : 0 < p) (hh : 0 ≤ h) :
    DifferentiableOn ℂ (K_twist 𝒟 c p h) {s : ℂ | 0 < s.re} :=
  (differentiable_M_twist h𝒟).differentiableOn.mul (differentiableOn_secondDiffKernel hp hh)

private lemma real_log_add_five_le_eight_rpow_t191 (r : ℝ) (hr : 0 ≤ r) :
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

private lemma integral_Ioi_one_add_rpow_neg_seven_fourths_t191 {T' : ℝ} (hT' : 0 ≤ T') :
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

private lemma intervalIntegral_inv_sq_le_t191 {M T' : ℝ} (hM : 0 < M) (hMT : M ≤ T') :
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

private lemma norm_secondDiffKernel_strip_le_t191 {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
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

private lemma norm_secondDiffKernel_half_le_high_t191 {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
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

private lemma list_prod_sub_ne_zero_t191 (L : List ℂ) (w : ℂ) (hw : ∀ ρ ∈ L, w - ρ ≠ 0) :
    (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hw ρ (List.mem_cons_self ..))
        (ih fun r hr ↦ hw r (List.mem_cons_of_mem ρ hr))

private lemma list_prod_filter_partition_t191 (L : List ℂ) (P : ℂ → Bool) (φ : ℂ → ℂ) :
    (L.map φ).prod = ((L.filter P).map φ).prod * ((L.filter (fun x ↦ !P x)).map φ).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hPa : P a
    · simp [hPa, ih]
      ring
    · simp [hPa, ih]
      ring

private lemma integrable_smoothedPerron_one_re2_t191 {C₁ : ℝ}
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
    real_log_add_five_le_eight_rpow_t191 |t| (abs_nonneg t)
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

private lemma pieceB_twist_quarter_line_sharp {C₁ p T' S_abs : ℝ} {M_fn : ℂ → ℂ}
    (hC₁ : 0 < C₁) (hS : 0 ≤ S_abs) (hp : 1000000 ≤ p)
    (hT'_le : T' ≤ p ^ (4 : ℕ) + 1) (hT'_ge : p ^ (4 : ℕ) ≤ T')
    (hM_diff : Differentiable ℂ M_fn)
    (hM_bnd : ∀ s : ℂ, 0 ≤ s.re → ‖M_fn s‖ ≤ S_abs)
    (hVert14 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hlog_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc (-T') T')) :
    let h := Real.sqrt p + 1 / 2
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          (M_fn ((1 / 4 : ℂ) + (y : ℂ) * Complex.I) *
            secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      27 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by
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
      (M_fn ((1 / 4 : ℂ) + (y : ℂ) * Complex.I) *
        secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I))
  have hg_cont : ContinuousOn g (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hM_cont : Continuous (fun y : ℝ ↦ M_fn ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      hM_diff.continuous.comp hs_cont
    have hker_cont : Continuous (fun y : ℝ ↦
        secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      (differentiableOn_secondDiffKernel hp_pos hh_pos.le).continuousOn.comp_continuous
        hs_cont fun y ↦ by simp
    exact hlog_cont.mul (hM_cont.continuousOn.mul hker_cont.continuousOn)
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
  have hM_re14 : ∀ y : ℝ, ‖M_fn ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ S_abs := fun y ↦
    hM_bnd _ (by simp)
  have hlow : ‖∫ y : ℝ in (-M)..M, g y‖ ≤ 40 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by
    have hpt : ∀ y ∈ Set.uIoc (-M) M,
        ‖g y‖ ≤ 20 * C₁ * S_abs * p ^ (1 / 4 : ℝ) * Real.log p := by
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
      rw [norm_mul, norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            (‖M_fn ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
              ‖secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖)
          ≤ (5 * C₁ * Real.log p) * (S_abs * (4 * p ^ (1 / 4 : ℝ))) :=
            mul_le_mul hld (mul_le_mul (hM_re14 y) hker (norm_nonneg _) hS)
              (by positivity) (by positivity)
        _ = 20 * C₁ * S_abs * p ^ (1 / 4 : ℝ) * Real.log p := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |M - (-M)| = 2 * Real.sqrt p := by
      dsimp [M]; rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    calc ‖∫ y : ℝ in (-M)..M, g y‖
        ≤ (20 * C₁ * S_abs * p ^ (1 / 4 : ℝ) * Real.log p) * |M - (-M)| := hle
      _ = 40 * C₁ * S_abs * (Real.sqrt p * p ^ (1 / 4 : ℝ)) * Real.log p := by rw [hlen]; ring
      _ = 40 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by rw [hp_34]
  have hint_inv_sq : IntervalIntegrable
      (fun y : ℝ ↦ 60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹)
      MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.const_mul (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun y hy ↦ ?_) _
    rw [Set.uIcc_of_le hM_le_T'] at hy
    exact pow_ne_zero 2 (lt_of_lt_of_le hM_pos hy.1).ne'
  have hright : ‖∫ y : ℝ in M..T', g y‖ ≤ 60 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := g) hM_le_T'
    have h2 : (∫ y : ℝ in M..T', ‖g y‖) ≤
        ∫ y : ℝ in M..T', 60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by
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
        have hk := norm_secondDiffKernel_half_le_high_t191 (by linarith) hh_pos.le hh2
          (s := (1 / 4 : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp; norm_num)
          (by simp [hy_pos.ne'])
        have hre_eq : ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).re = 1 / 4 := by simp
        have him_eq : ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
        rw [hre_eq, him_eq, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num, div_eq_mul_inv] at hk
        exact hk
      dsimp [g]
      rw [norm_mul, norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            (‖M_fn ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
              ‖secondDiffKernel p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖)
          ≤ (5 * C₁ * Real.log p) * (S_abs * (12 * p ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹)) :=
            mul_le_mul hld (mul_le_mul (hM_re14 y) hker (norm_nonneg _) hS)
              (by positivity) (by positivity)
        _ = 60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by ring
    have h3 : (∫ y : ℝ in M..T', 60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹) =
        (60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_inv_sq_le_t191 hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g y‖
        ≤ ∫ y : ℝ in M..T', ‖g y‖ := h1
      _ ≤ (60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ := h2.trans_eq h3
      _ ≤ (60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p) * (Real.sqrt p)⁻¹ := by gcongr
      _ = 60 * C₁ * S_abs * (p ^ (5 / 4 : ℝ) * (Real.sqrt p)⁻¹) * Real.log p := by ring
      _ = 60 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by rw [hp_54_sqrt]
  have hleft : ‖∫ y : ℝ in (-T')..(-M), g y‖ ≤ 60 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by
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
        ∫ y : ℝ in M..T', 60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by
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
        have hk := norm_secondDiffKernel_half_le_high_t191 (by linarith) hh_pos.le hh2
          (s := (1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) (by simp) (by simp; norm_num)
          (by simp [hy_pos.ne'])
        have hre_eq : ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I).re = 1 / 4 := by simp
        have him_eq : ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I).im = -y := by simp
        rw [hre_eq, him_eq, neg_sq, show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num, div_eq_mul_inv] at hk
        exact hk
      dsimp [g]
      rw [Complex.ofReal_neg, norm_mul, norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖ *
            (‖M_fn ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖ *
              ‖secondDiffKernel p h ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖)
          ≤ (5 * C₁ * Real.log p) * (S_abs * (12 * p ^ (5 / 4 : ℝ) * (y ^ 2)⁻¹)) :=
            mul_le_mul (by simpa using hld)
              (mul_le_mul (by simpa using hM_re14 (-y)) (by simpa using hker) (norm_nonneg _) hS)
              (by positivity) (by positivity)
        _ = 60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹ := by ring
    have h3 : (∫ y : ℝ in M..T', 60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p * (y ^ 2)⁻¹) =
        (60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_inv_sq_le_t191 hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g (-y)‖
        ≤ ∫ y : ℝ in M..T', ‖g (-y)‖ := h1
      _ ≤ (60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p) * ∫ y : ℝ in M..T', (y ^ 2)⁻¹ := h2.trans_eq h3
      _ ≤ (60 * C₁ * S_abs * p ^ (5 / 4 : ℝ) * Real.log p) * (Real.sqrt p)⁻¹ := by gcongr
      _ = 60 * C₁ * S_abs * (p ^ (5 / 4 : ℝ) * (Real.sqrt p)⁻¹) * Real.log p := by ring
      _ = 60 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by rw [hp_54_sqrt]
  have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have htot : ‖∫ y : ℝ in (-T')..T', g y‖ ≤
      160 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by
    rw [hsplit1, hsplit2]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
    linarith
  rw [norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-T')..T', g y‖
      ≤ (1 / 6) * (160 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p) :=
        mul_le_mul hdiv_pi htot (norm_nonneg _) (by positivity)
    _ ≤ 27 * C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by
        have : 0 ≤ C₁ * S_abs * p ^ (3 / 4 : ℝ) * Real.log p := by positivity
        linarith

private lemma pieceC_twist_horiz_tail_bound {C₁ x h T' S_abs : ℝ} {M_fn : ℂ → ℂ}
    (hC₁ : 0 < C₁) (hS : 0 ≤ S_abs)
    (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4) (hT' : x ^ 4 ≤ T')
    (hM_bnd : ∀ s : ℂ, 0 ≤ s.re → ‖M_fn s‖ ≤ S_abs)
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
        (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
          secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)))) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
            (M_fn ((u : ℂ) + (T' : ℂ) * Complex.I) *
              secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I))) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            (M_fn ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) *
              secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I))) +
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
      20000 * C₁ * S_abs := by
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
            (M_fn ((u : ℂ) + (s_im : ℂ) * Complex.I) *
              secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I))‖ ≤ 5000 * C₁ * S_abs := by
    intro s_im hs_im hld
    have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int_bnd :
        ‖∫ u : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
              (M_fn ((u : ℂ) + (s_im : ℂ) * Complex.I) *
                secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I))‖ ≤
          (7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (S_abs * (1024 * x ^ 3 / x ^ 8))) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (28 * x ^ 4) * (S_abs * (1024 * x ^ 3 / x ^ 8))) fun u hu ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hu
        have hu1 : 1 / 4 ≤ u := hu.1.le
        have hu2 : u ≤ 2 := hu.2
        rw [norm_mul, norm_mul, norm_neg]
        have h1 : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            C₁ * (28 * x ^ 4) :=
          (hld u hu1 hu2).trans (mul_le_mul_of_nonneg_left hlog6T_sq hC₁.le)
        have hM_u : ‖M_fn ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ S_abs :=
          hM_bnd _ (by simp; linarith)
        have hker := norm_secondDiffKernel_strip_le_t191 (x := x) (h := h)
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
              (‖M_fn ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ *
                ‖secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖)
            ≤ (C₁ * (28 * x ^ 4)) * (S_abs * (1024 * x ^ 3 / x ^ 8)) :=
              mul_le_mul h1 (mul_le_mul hM_u hker' (norm_nonneg _) hS)
                (by positivity) (by positivity)
          _ = C₁ * (28 * x ^ 4) * (S_abs * (1024 * x ^ 3 / x ^ 8)) := by ring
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
        ≤ (1 / 6) * ((7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (S_abs * (1024 * x ^ 3 / x ^ 8)))) :=
          mul_le_mul hdiv_pi h_int_bnd (norm_nonneg _) (by positivity)
      _ = C₁ * S_abs * (7 / 24 * (28 * x ^ 4 * (1024 * x ^ 3 / x ^ 8))) := by ring
      _ ≤ C₁ * S_abs * (7 / 24 * 1024) := by gcongr
      _ ≤ 5000 * C₁ * S_abs := by
          have : 0 ≤ C₁ * S_abs := mul_nonneg hC₁.le hS
          linarith
  have h_top := h_edge T' (abs_of_pos hT'_pos) fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).1
  have h_bot := h_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos])
    fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).2
  have h_tail :
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 5000 * C₁ * S_abs := by
    have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h_integrand_bnd : ∀ t : ℝ,
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          (8192 * C₁ * S_abs * x ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
      intro t
      have h1t_pos : 0 < 1 + |t| := by positivity
      rw [norm_mul, norm_mul, norm_neg]
      have hld := (hVert2 t).trans
        (mul_le_mul_of_nonneg_left (real_log_add_five_le_eight_rpow_t191 |t| (abs_nonneg t)) hC₁.le)
      have hM_t : ‖M_fn ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ S_abs :=
        hM_bnd _ (by simp)
      have hker := norm_secondDiffKernel_strip_le_t191 (x := x) (h := h)
        (s := (2 : ℂ) + (t : ℂ) * Complex.I)
        (by linarith) hh_pos.le hh2 (by simp; norm_num) (by simp)
      have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him] at hker
      have hker' : ‖secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
        rwa [Real.rpow_neg h1t_pos.le, Real.rpow_two, ← div_eq_mul_inv]
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            (‖M_fn ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
              ‖secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖)
          ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) *
              (S_abs * (1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ))) :=
            mul_le_mul hld (mul_le_mul hM_t hker' (norm_nonneg _) hS)
              (by positivity) (by positivity)
        _ = (8192 * C₁ * S_abs * x ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
        _ = (8192 * C₁ * S_abs * x ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add h1t_pos]; norm_num
    obtain ⟨hIoi74_int, hIoi74_val⟩ := integral_Ioi_one_add_rpow_neg_seven_fourths_t191 hT'_pos.le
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
              (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
                secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 11000 * C₁ * S_abs := by
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
                secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
            (8192 * C₁ * S_abs * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := hT'_pos.trans ht
        simpa [abs_of_pos ht_pos] using h_integrand_bnd t
      calc ‖∫ t : ℝ in Set.Ioi T', _‖
          ≤ ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
                    secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * S_abs * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * S_abs * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * S_abs * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * S_abs * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * S_abs * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ * S_abs := by rw [hxx, mul_one]
    have h_Iio_tail :
        ‖∫ t : ℝ in Set.Iio (-T'),
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
                secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 11000 * C₁ * S_abs := by
      have himg_neg : Neg.neg '' Set.Ioi T' = Set.Iio (-T') := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨v, hv, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
                    secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖) =
            ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                    ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
                  (M_fn ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
                    secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))‖ := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
              (M_fn ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
                secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))‖ ≤
            (8192 * C₁ * S_abs * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (hT'_pos.trans ht)]
        simpa [ht_abs] using h_integrand_bnd (-t)
      calc ‖∫ t : ℝ in Set.Iio (-T'), _‖
          ≤ ∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
                    secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ in Set.Ioi T', _ := hcov_neg
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * S_abs * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.comp_neg.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * S_abs * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * S_abs * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * S_abs * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * S_abs * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ * S_abs := by rw [hxx, mul_one]
    have h_total_tail :
        ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              (M_fn ((2 : ℂ) + (t : ℂ) * Complex.I) *
                secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 22000 * C₁ * S_abs := by
      rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hF₂_int.integrableOn hF₂_int.integrableOn]
      exact (norm_add_le _ _).trans (by linarith)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    rw [norm_mul, hnorm_pre]
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ, _‖
        ≤ (1 / 6) * (22000 * C₁ * S_abs) := mul_le_mul hdiv_pi h_total_tail (norm_nonneg _) (by positivity)
      _ ≤ 5000 * C₁ * S_abs := by
          have : 0 ≤ C₁ * S_abs := mul_nonneg hC₁.le hS
          linarith
  have hCS_nn : 0 ≤ C₁ * S_abs := mul_nonneg hC₁.le hS
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  linarith [h_top, h_bot, h_tail, hCS_nn]

private lemma quarterLine_twist_zeroSum_rem
    {C₁ p T' : ℝ} {L : List ℂ} {G : ℂ → ℂ} (𝒟 : Finset ℕ) (c : ℕ → ℝ)
    (hC₁ : 0 < C₁) (hp : 1000000 ≤ p)
    (h𝒟 : ∀ d ∈ 𝒟, 1 ≤ d ∧ (d : ℝ) ≤ p)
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
    |(∑ d ∈ 𝒟, c d * (d : ℝ) *
        (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2)) +
      (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (K_twist 𝒟 c p h)).sum).re| ≤
      20027 * C₁ * (∑ d ∈ 𝒟, |c d|) * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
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
    fun y hy ↦ integrable_smoothedPerron_one_re2_t191 (fun t ↦ (hVert t).2) hC₁ hy
  have hterm_d : ∀ d ∈ 𝒟,
      MeasureTheory.Integrable (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          ((c d : ℂ) * ((d : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
            secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I))) ∧
      ((c d * (d : ℝ) *
          (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((c d : ℂ) * ((d : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
              secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro d hd
    have hd1 : 1 ≤ d := (h𝒟 d hd).1
    have hdp : (d : ℝ) ≤ p := (h𝒟 d hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hpd1 : 1 ≤ p / (d : ℝ) := by rw [le_div_iff₀ hd_pos]; linarith
    have hhd_pos : 0 < h / (d : ℝ) := div_pos hh_pos hd_pos
    have hi0 := hsp_int (p / (d : ℝ)) hpd1
    have hi1 := hsp_int (p / (d : ℝ) + h / (d : ℝ)) (by linarith)
    have hi2 := hsp_int (p / (d : ℝ) + 2 * (h / (d : ℝ))) (by linarith)
    have hF_d_int : MeasureTheory.Integrable (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      have heq : (fun t : ℝ ↦
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦
            (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p / (d : ℝ) + 2 * (h / (d : ℝ)))
                ((2 : ℂ) + (t : ℂ) * Complex.I) -
              2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p / (d : ℝ) + h / (d : ℝ))
                ((2 : ℂ) + (t : ℂ) * Complex.I)) +
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (p / (d : ℝ))
                ((2 : ℂ) + (t : ℂ) * Complex.I) := by
        ext t
        dsimp [smoothedPerronIntegrand, secondDiffKernel]
        ring
      rw [heq]
      exact (hi2.sub (hi1.const_mul 2)).add hi0
    have hcomb_d :
        ((secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2 : ℝ) : ℂ) =
          (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      have hp0 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two hpd1
      have hp1 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two
        (by linarith : 1 ≤ p / (d : ℝ) + h / (d : ℝ))
      have hp2 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two
        (by linarith : 1 ≤ p / (d : ℝ) + 2 * (h / (d : ℝ)))
      have h_lhs_real :
          secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2 =
            (psiOne (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                (p / (d : ℝ) + 2 * (h / (d : ℝ))) ^ 2 / 2) -
              2 * (psiOne (p / (d : ℝ) + h / (d : ℝ)) -
                (p / (d : ℝ) + h / (d : ℝ)) ^ 2 / 2) +
              (psiOne (p / (d : ℝ)) - (p / (d : ℝ)) ^ 2 / 2) +
              ((p / (d : ℝ) + 2 * (h / (d : ℝ))) - 2 * (p / (d : ℝ) + h / (d : ℝ)) +
                p / (d : ℝ)) := by
        have hmt := secondDiffPsiOne_mainTerm_eq (p / (d : ℝ)) (h / (d : ℝ))
        dsimp [secondDiffPsiOne]
        linarith
      have h_lhs :
          ((secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2 : ℝ) : ℂ) =
            ((psiOne (p / (d : ℝ) + 2 * (h / (d : ℝ))) -
                (p / (d : ℝ) + 2 * (h / (d : ℝ))) ^ 2 / 2 : ℝ) : ℂ) -
              2 * ((psiOne (p / (d : ℝ) + h / (d : ℝ)) -
                (p / (d : ℝ) + h / (d : ℝ)) ^ 2 / 2 : ℝ) : ℂ) +
              ((psiOne (p / (d : ℝ)) - (p / (d : ℝ)) ^ 2 / 2 : ℝ) : ℂ) +
              (((p / (d : ℝ) + 2 * (h / (d : ℝ)) : ℝ) : ℂ) -
                2 * ((p / (d : ℝ) + h / (d : ℝ) : ℝ) : ℂ) + ((p / (d : ℝ) : ℝ) : ℂ)) := by
        simpa using congrArg ((↑) : ℝ → ℂ) h_lhs_real
      have h_int_comb :
          (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                  (p / (d : ℝ) + 2 * (h / (d : ℝ))) ((2 : ℂ) + (t : ℂ) * Complex.I)) -
            2 * ((1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                  (p / (d : ℝ) + h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I))) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                  (p / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) =
            (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I) := by
        have hfactor :
            (1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ) + 2 * (h / (d : ℝ))) ((2 : ℂ) + (t : ℂ) * Complex.I)) -
              2 * ((1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ) + h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I))) +
              (1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) =
              (1 / (2 * Real.pi) : ℂ) *
                ((∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ) + 2 * (h / (d : ℝ))) ((2 : ℂ) + (t : ℂ) * Complex.I)) -
                  2 * (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ) + h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) +
                  (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
        rw [hfactor]
        congr 1
        rw [← MeasureTheory.integral_const_mul (2 : ℂ),
          ← MeasureTheory.integral_sub hi2 (hi1.const_mul 2)]
        have hadd_eq :
            (∫ a : ℝ,
                smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ) + 2 * (h / (d : ℝ))) ((2 : ℂ) + (a : ℂ) * Complex.I) -
                  2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                    (p / (d : ℝ) + h / (d : ℝ)) ((2 : ℂ) + (a : ℂ) * Complex.I)) +
              ∫ a : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                  (p / (d : ℝ)) ((2 : ℂ) + (a : ℂ) * Complex.I) =
            ∫ a : ℝ,
              (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                  (p / (d : ℝ) + 2 * (h / (d : ℝ))) ((2 : ℂ) + (a : ℂ) * Complex.I) -
                2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                  (p / (d : ℝ) + h / (d : ℝ)) ((2 : ℂ) + (a : ℂ) * Complex.I)) +
                smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                  (p / (d : ℝ)) ((2 : ℂ) + (a : ℂ) * Complex.I) :=
          (MeasureTheory.integral_add (hi2.sub (hi1.const_mul 2)) hi0).symm
        rw [hadd_eq]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp [smoothedPerronIntegrand, secondDiffKernel]
        ring
      rw [h_lhs, hp2, hp1, hp0, ← h_int_comb]
      push_cast
      ring
    have hscale_fn :
        (fun t : ℝ ↦
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((c d : ℂ) * ((d : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
              secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I))) =
        (fun t : ℝ ↦
          ((c d : ℂ) * (d : ℂ)) *
            ((-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
      ext t
      have hsc := mul_secondDiffKernel_div_eq_cpow_neg_mul hp_pos hh_pos.le hd1
        ((2 : ℂ) + (t : ℂ) * Complex.I)
      calc (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((c d : ℂ) * ((d : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
              secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I))
          = (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              ((c d : ℂ) * (((d : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
                secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
        _ = (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              ((c d : ℂ) * ((d : ℂ) *
                secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
            rw [← hsc]
        _ = ((c d : ℂ) * (d : ℂ)) *
              ((-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
            ring
    refine ⟨?_, ?_⟩
    · rw [hscale_fn]
      exact hF_d_int.const_mul ((c d : ℂ) * (d : ℂ))
    · rw [hscale_fn, MeasureTheory.integral_const_mul]
      calc ((c d * (d : ℝ) *
              (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ)
          = ((c d : ℂ) * (d : ℂ)) *
              ((secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = ((c d : ℂ) * (d : ℂ)) * ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
            rw [hcomb_d]
        _ = (1 / (2 * Real.pi) : ℂ) * (((c d : ℂ) * (d : ℂ)) * ∫ t : ℝ,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel (p / (d : ℝ)) (h / (d : ℝ)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
            ring
  have hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        K_twist 𝒟 c p h ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          K_twist 𝒟 c p h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ ∑ d ∈ 𝒟,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((c d : ℂ) * ((d : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
              secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      ext t
      dsimp [K_twist, M_twist]
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [heq]
    exact MeasureTheory.integrable_finsetSum 𝒟 fun d hd ↦ (hterm_d d hd).1
  have hcomb :
      ((∑ d ∈ 𝒟, c d * (d : ℝ) *
          (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            K_twist 𝒟 c p h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    have hsum_cast :
        ((∑ d ∈ 𝒟, c d * (d : ℝ) *
            (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ) =
          ∑ d ∈ 𝒟, ((c d * (d : ℝ) *
            (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum_cast]
    have hsum_eq :
        ∑ d ∈ 𝒟, ((c d * (d : ℝ) *
            (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ) =
          (1 / (2 * Real.pi) : ℂ) * ∑ d ∈ 𝒟, ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              ((c d : ℂ) * ((d : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
                secondDiffKernel p h ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d hd ↦ (hterm_d d hd).2
    rw [hsum_eq, ← MeasureTheory.integral_finsetSum 𝒟 fun d hd ↦ (hterm_d d hd).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [K_twist, M_twist]
    rw [Finset.sum_mul, Finset.mul_sum]
  have h𝒟_1 : ∀ d ∈ 𝒟, 1 ≤ d := fun d hd ↦ (h𝒟 d hd).1
  have hK_diff : DifferentiableOn ℂ (K_twist 𝒟 c p h)
      (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
    refine (differentiableOn_K_twist h𝒟_1 hp_pos hh_pos.le).mono fun s hs ↦ ?_
    have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at hre
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
  have hsplit :
      (∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          K_twist 𝒟 c p h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T')..T',
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            K_twist 𝒟 c p h ((2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              K_twist 𝒟 c p h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hF₂_int]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  have hsh := rect_shift_logDeriv_quarter_of_factorization
    (f := entireL (1 : DirichletCharacter ℂ 1)) (G := G) (K := K_twist 𝒟 c p h)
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
      (list_prod_sub_ne_zero_t191 L w fun ρ hρ h0 ↦ ?_)
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  let S_abs : ℝ := ∑ d ∈ 𝒟, |c d|
  have hS_nn : 0 ≤ S_abs := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_diff : Differentiable ℂ (M_twist 𝒟 c) := differentiable_M_twist h𝒟_1
  have hM_bnd : ∀ s : ℂ, 0 ≤ s.re → ‖M_twist 𝒟 c s‖ ≤ S_abs := fun _ hs ↦
    norm_M_twist_le h𝒟_1 hs
  have hB := pieceB_twist_quarter_line_sharp hC₁ hS_nn hp hT'_le hT_le
    hM_diff hM_bnd (fun t ↦ (hVert t).1) hlog_re14_cont
  have hC := pieceC_twist_horiz_tail_bound hC₁ hS_nn (by linarith) hh1 hh2 hT_le
    hM_bnd (fun t ↦ (hVert t).2) hHoriz hF₂_int
  have h1_le_p34log : 1 ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by
    have hp34_ge1 : 1 ≤ p ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog1 : 1 ≤ Real.log p := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ p ^ ((3 : ℝ) / 4) * Real.log p := by gcongr
  have hC' : 20000 * C₁ * S_abs ≤ 20000 * C₁ * S_abs * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
    calc 20000 * C₁ * S_abs = 20000 * C₁ * S_abs * 1 := by ring
      _ ≤ 20000 * C₁ * S_abs * (p ^ ((3 : ℝ) / 4) * Real.log p) := by gcongr
  have hsum_eq :
      ((∑ d ∈ 𝒟, c d * (d : ℝ) *
          (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ) +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (K_twist 𝒟 c p h)).sum) =
        (1 / (2 * Real.pi) : ℂ) *
            (∫ y : ℝ in (-T')..T',
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                K_twist 𝒟 c p h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                  K_twist 𝒟 c p h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ u : ℝ in (1 / 4 : ℝ)..2,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                    ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                  K_twist 𝒟 c p h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  K_twist 𝒟 c p h ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [hcomb, hsplit, mul_add, hsh]
    ring
  have hre_eq :
      (∑ d ∈ 𝒟, c d * (d : ℝ) *
          (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2)) +
          (((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (K_twist 𝒟 c p h)).sum).re =
        (((∑ d ∈ 𝒟, c d * (d : ℝ) *
            (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2) : ℝ) : ℂ) +
          ((L.filter (fun ρ ↦ decide (|ρ.im| < T'))).map (K_twist 𝒟 c p h)).sum).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
  rw [hre_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hsum_eq]
  refine (norm_add_le _ _).trans ?_
  dsimp only [K_twist] at hB hC ⊢
  linarith [hB, hC, hC']

private lemma theta_sub_theta_le_log_of_sub_le_one_t191 {a b B : ℝ}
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
    rw [hsucc, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_Ioc_succ_top (Nat.zero_le _)]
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

private lemma andricaAt_of_secondDiffPsiOne_gt {n : ℕ} (hn : 1000000 ≤ nthPrime n)
    (hsd_gt : 2 * (Real.sqrt (nthPrime n : ℝ) + 1 / 2) *
        (Real.log ((Real.sqrt (nthPrime n : ℝ) + 1) ^ 2)) ^ 2 <
      secondDiffPsiOne (nthPrime n : ℝ) (Real.sqrt (nthPrime n : ℝ) + 1 / 2)) :
    AndricaAt n := by
  by_contra hnot
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  set b : ℝ := (Real.sqrt p + 1) ^ 2
  have hp_ge : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hp_ge2 : 2 ≤ p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by dsimp [h]; linarith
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
        (Chebyshev.theta p + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n))) -
            (Chebyshev.theta p + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n))) =
          (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n))) -
            (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n))) := by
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
    exact theta_sub_theta_le_log_of_sub_le_one_t191 (by positivity) hpow_le hdiff_le hb1 hpow_le_b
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
  have hsd_le : secondDiffPsiOne p h ≤ h * (Chebyshev.psi b - Chebyshev.psi p) := by
    rw [← hb_eq]
    exact secondDiffPsiOne_le_mul_psi_sub p hh_pos
  have hcontr : h * (Chebyshev.psi b - Chebyshev.psi p) ≤ 2 * h * (Real.log b) ^ 2 := by
    calc h * (Chebyshev.psi b - Chebyshev.psi p)
        ≤ h * (2 * (Real.log b) ^ 2) := mul_le_mul_of_nonneg_left hψ_jump hh_pos.le
      _ = 2 * h * (Real.log b) ^ 2 := by ring
  dsimp [p, h, b] at hsd_gt hsd_le hcontr
  linarith

end Helpers

/-- **T191.2 (Shared-Factorization Global `D₀ ≤ ⌊p⌋₊` Dirichlet-Polynomial Twisted Critical-Line Zero-Sum Formula)**:
Under `RiemannHypothesis`, for any finite set `𝒟 : Finset ℕ` (`∀ d ∈ 𝒟, 1 ≤ d ∧ d ≤ p`) and real weights `c : ℕ → ℝ`,
twisting `secondDiffPsiOne (p / d) (h / d) - (h / d)^2` by `c d * d` equals the negative real part of the
`M_c(ρ) = ∑_{d ∈ 𝒟} c_d d^{-ρ}`-twisted critical-line zero sum on a **single Weierstrass-factorized zero list `L_full`**
up to `O((∑ |c_d|) * p^{3/4} log p)`. -/
theorem exists_dirichletPoly_twisted_secondDiffPsiOne_zeroSum_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ B₁ : ℝ, 0 < C₀ ∧ 0 < B₁ ∧
      ∀ {p : ℝ} (𝒟 : Finset ℕ) (c : ℕ → ℝ),
        1000000 ≤ p →
        (∀ d ∈ 𝒟, 1 ≤ d ∧ (d : ℝ) ≤ p) →
        let h : ℝ := Real.sqrt p + 1 / 2
        ∃ (T' : ℝ) (L_full : List ℂ) (G : ℂ → ℂ),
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
          |(∑ d ∈ 𝒟, c d * (d : ℝ) *
              (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2)) +
            ((L_full.map (fun ρ ↦
              (∑ d ∈ 𝒟, (c d : ℂ) * ((d : ℂ) ^ (-ρ))) * secondDiffKernel p h ρ)).sum).re| ≤
            B₁ * (∑ d ∈ 𝒟, |c d|) * (p ^ ((3 : ℝ) / 4) * Real.log p) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hVert, hDecomp⟩ := exists_quarterLine_zero_factorization_of_rh hRH
  refine ⟨C₀, 20027 * C₁, hC₀, by positivity, ?_⟩
  intro p 𝒟 c hp h𝒟
  dsimp only
  set h : ℝ := Real.sqrt p + 1 / 2
  have hT_ge2 : 2 ≤ p ^ (4 : ℕ) := by
    have h2p : 2 ≤ p := by linarith
    have h4p2 : 4 ≤ p ^ 2 := by nlinarith
    calc (2 : ℝ) ≤ 4 * 4 := by norm_num
      _ ≤ p ^ 2 * p ^ 2 := by nlinarith
      _ = p ^ (4 : ℕ) := by ring
  obtain ⟨L, T', G, hT_le, hT'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp (p ^ (4 : ℕ)) hT_ge2
  have hT'_pos : 0 < T' := by
    have : (0 : ℝ) < p ^ (4 : ℕ) := by positivity
    linarith
  let L_full : List ℂ := L.filter (fun ρ ↦ decide (|ρ.im| < T'))
  let L_out : List ℂ := L.filter (fun ρ ↦ !decide (|ρ.im| < T'))
  let G_full : ℂ → ℂ := fun w ↦ G w * (L_out.map (fun ρ ↦ w - ρ)).prod
  have hL_full_sub_L : List.Sublist L_full L := List.filter_sublist
  have hG_full_diff : Differentiable ℂ G_full := by
    refine hG_diff.fun_mul ?_
    induction L_out with
    | nil => simp
    | cons ρ L₁ ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (differentiable_id.sub_const ρ).fun_mul ih
  have hrem := quarterLine_twist_zeroSum_rem 𝒟 c hC₁ hp h𝒟 hT_le hT'_le
    hVert hG_diff hG_nz hProd hL_mem hHoriz
  refine ⟨T', L_full, G_full, hT_le, hT'_le, ?_, ?_, hG_full_diff.differentiableOn, ?_, ?_, ?_⟩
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
      refine list_prod_sub_ne_zero_t191 L_out w fun ρ hρ h0 ↦ ?_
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
    have hpart := list_prod_filter_partition_t191 L (fun ρ ↦ decide (|ρ.im| < T')) (fun ρ ↦ w - ρ)
    rw [hProd w, hpart]
    dsimp [G_full, L_full, L_out]
    ring
  · dsimp [K_twist, M_twist] at hrem
    exact hrem

/-- **T191.3 (Solved-GRH Composite-Nonpositive Dirichlet-Polynomial Twisted Critical-Line Gateway `1H`)**:
Under `[Fact DirichletLNonvanishingRightOfHalf]`, for any `1 ∈ 𝒟` with `c 1 = 1` and `c d ≤ 0` (`d ≥ 2`, `d ≤ p_n`),
`secondDiffPsiOne_nonneg` drops all `d ≥ 2` physical terms cleanly (`≤ secondDiffPsiOne p h`), so bounding the
`M_c(ρ)`-twisted critical-line zero sum forces `AndricaAt n`. -/
theorem exists_dirichletPoly_twisted_secondDiff_gateway_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C₀ B₁ : ℝ, 0 < C₀ ∧ 0 < B₁ ∧
      ∀ {n : ℕ} (𝒟 : Finset ℕ) (c : ℕ → ℝ),
        1000000 ≤ nthPrime n →
        1 ∈ 𝒟 →
        c 1 = 1 →
        (∀ d ∈ 𝒟, 1 ≤ d ∧ d ≤ nthPrime n) →
        (∀ d ∈ 𝒟, 2 ≤ d → c d ≤ 0) →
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
          ((L_full.map (fun ρ ↦
              (∑ d ∈ 𝒟, (c d : ℂ) * ((d : ℂ) ^ (-ρ))) * secondDiffKernel p h ρ)).sum).re <
            (∑ d ∈ 𝒟, c d / (d : ℝ)) * h ^ 2 -
              2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 -
              B₁ * (∑ d ∈ 𝒟, |c d|) * (p ^ ((3 : ℝ) / 4) * Real.log p)) →
        AndricaAt n := by
  obtain ⟨C₀, B₁, hC₀, hB₁, hMain⟩ :=
    exists_dirichletPoly_twisted_secondDiffPsiOne_zeroSum_of_rh riemannHypothesis
  refine ⟨C₀, B₁, hC₀, hB₁, fun {n} 𝒟 c hn h1mem hc1 h𝒟 hc_nonpos hBand ↦ ?_⟩
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  have hp_1M : 1000000 ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have h𝒟_real : ∀ d ∈ 𝒟, 1 ≤ d ∧ (d : ℝ) ≤ p := fun d hd ↦
    ⟨(h𝒟 d hd).1, by dsimp [p]; exact_mod_cast (h𝒟 d hd).2⟩
  obtain ⟨T', L_full, G, hT'_lo, hT'_hi, hL_full, hL_cnt, hG_diff, hG_nz, hProd, hErr⟩ :=
    hMain 𝒟 c hp_1M h𝒟_real
  have hzero_lt := hBand T' L_full G hT'_lo hT'_hi hL_full hL_cnt hG_diff hG_nz hProd
  have hlow := (abs_le.mp hErr).1
  have hsum_split :
      (∑ d ∈ 𝒟, c d * (d : ℝ) *
          (secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) - (h / (d : ℝ)) ^ 2)) =
        (∑ d ∈ 𝒟, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) -
          (∑ d ∈ 𝒟, c d / (d : ℝ)) * h ^ 2 := by
    have hmain_eq :
        ∑ d ∈ 𝒟, c d * (d : ℝ) * (h / (d : ℝ)) ^ 2 = (∑ d ∈ 𝒟, c d / (d : ℝ)) * h ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (h𝒟 d hd).1
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      field_simp
    rw [← hmain_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hphys_gt :
      2 * h * (Real.log ((Real.sqrt p + 1) ^ 2)) ^ 2 <
        ∑ d ∈ 𝒟, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) := by
    dsimp [p, h] at hzero_lt hlow hsum_split ⊢
    linarith only [hzero_lt, hlow, hsum_split]
  have hphys_le :
      (∑ d ∈ 𝒟, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ))) ≤
        secondDiffPsiOne p h := by
    rw [← Finset.add_sum_erase 𝒟 _ h1mem, hc1, Nat.cast_one, mul_one, one_mul, div_one, div_one]
    have herase_le :
        ∑ d ∈ 𝒟.erase 1, c d * (d : ℝ) * secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) ≤ 0 := by
      refine Finset.sum_nonpos fun d hd ↦ ?_
      have hd_mem : d ∈ 𝒟 := (Finset.mem_erase.mp hd).2
      have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hd1 : 1 ≤ d := (h𝒟 d hd_mem).1
      have hd2 : 2 ≤ d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hcd : c d ≤ 0 := hc_nonpos d hd_mem hd2
      have hsd_nn : 0 ≤ secondDiffPsiOne (p / (d : ℝ)) (h / (d : ℝ)) :=
        secondDiffPsiOne_nonneg _ (div_pos hh_pos hd_pos)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcd hd_pos.le) hsd_nn
    exact add_le_of_nonpos_right herase_le
  exact andricaAt_of_secondDiffPsiOne_gt hn (lt_of_lt_of_le hphys_gt hphys_le)

end Andrica
