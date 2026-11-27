import Andrica.KusminLandauAndWeylDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Task `T92` — Elementary Finite Jackson–Fejér Sawtooth Majorant & Discrepancy Sum Bound

Isolated Neon proof task (`Andrica/Tasks/T92_JacksonFejerSawtoothMajorant.lean`).
Read `Andrica/KusminLandauAndWeylDiff.lean` (`T90.1` `two_mul_le_abs_sin_pi_of_mem_Icc`,
`T90.2` `norm_sum_e_mul_le_inv_two_mul`), `Andrica/Vendor/ExpAdditive.lean` (`e`, `e_add`, `norm_e`, `conj_e`),
and `Andrica/Vendor/LargeSieveMV.lean` (`e_int`, `e_half_sub`, `kernel_mul`) first!

Establishes an elementary, `HurwitzZeta`-free, infinite-series-free finite trigonometric sawtooth
approximation (`0` Gate-0 violations in `wave21_sawtooth_majorant_check.py` & `wave21_gate0_t92_t94_constants.py`):
1. `abs_sum_fract_sub_half_le_trig_sum`: For any finite index set `S : Finset ℕ`, phase `f : ℕ → ℝ`, and
   `J ≥ 2`, `|∑ d ∈ S, (Int.fract (f d) - 1 / 2)|` is bounded by
   `200 * (S.card / J) + 1200 * ∑ h ∈ Finset.Icc 1 (2 * J), (1 / h) * ‖∑ d ∈ S, e (h * f d)‖`!

Complete Elementary Proof Guide (Zero Infinite Series!):
1. **Normalized Jackson Kernel `K_J(t)` (`J ≥ 2`)**:
   - Let `Q_J := ((Finset.range J ×ˢ Finset.range J) ×ˢ (Finset.range J ×ˢ Finset.range J))` and
     `ω (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := (q.1.1 : ℤ) - q.1.2 + q.2.1 - q.2.2`.
   - Observe `‖∑ j ∈ Finset.range J, e (j * t)‖ ^ 4 = ∑ q ∈ Q_J, Real.cos (2 * Real.pi * (ω q : ℝ) * t)`:
     expand `‖Z‖ ^ 2 = (Z * star Z).re` twice using `conj_e` and `e_add`, taking `.re` (`(e θ).re = Real.cos (2 * Real.pi * θ)`).
   - Let `Q₀ := Q_J.filter (fun q ↦ ω q = 0)`.
     * **Lower bound `(J / 2) ^ 3 ≤ Q₀.card`**: inject `(a, b, r) ∈ (range (J / 2) ×ˢ range (J / 2)) ×ˢ range (J / 2)`
       to `((a, b), (b + r, a + r)) ∈ Q₀` (`omega` proves membership and injectivity!). Since `2 ≤ J`, `J / 2 ≥ J / 3`
       (check `3 * (J / 2) ≥ J` for `J ≥ 2` by `omega`!), so `(Q₀.card : ℝ) ≥ (J : ℝ) ^ 3 / 27 > 0`!
     * **Coefficient bound `≤ 2`**: for `h ∈ Finset.Icc 1 (2 * J)`, define
       `a_J h := ((Q_J.filter (fun q ↦ (ω q).natAbs = h)).card : ℝ) / (Q₀.card : ℝ)`.
       Prove `0 ≤ a_J h ≤ 2`: note `(ω q).natAbs = h ↔ ω q = h ∨ ω q = -h`. For any `m : ℤ` (`m = ±h`),
       `ω q = m ↔ (q.1.1 + q.2.1 : ℤ) = (q.1.2 + q.2.2 : ℤ) + m`. Grouping by `s = q.1.2 + q.2.2 ∈ range (2 * J)`
       with `c(s) := #{p ∈ range J ×ˢ range J : p.1 + p.2 = s}`, Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`)
       gives `#{ω = m} ≤ ∑ s ∈ range (2 * J), c(s)^2 = Q₀.card`! (Or even simpler: `0 = ∫ t in (0:ℝ)..1, ...` — wait:
       `Finset.sum_mul_sq_le_sq_mul_sq` is purely finite and takes 15 lines!)
   - Grouping `Q_J` by `n = (ω q).natAbs ∈ Finset.Icc 0 (2 * J)` (since `|(ω q)| ≤ 2 * (J - 1) ≤ 2 * J` and `cos(-x) = cos x`) gives:
     `K_J t := (1 / (Q₀.card : ℝ)) * ‖∑ j ∈ Finset.range J, e (j * t)‖ ^ 4 = 1 + ∑ h ∈ Finset.Icc 1 (2 * J), a_J h * Real.cos (2 * Real.pi * h * t)`.
2. **Smooth Antiderivative `G_J(u)` on `ℝ`**:
   - Define `P_J (x : ℝ) : ℝ := -∑ h ∈ Finset.Icc 1 (2 * J), a_J h * Real.sin (2 * Real.pi * h * x) / (2 * Real.pi * h)`
     and `G_J (u : ℝ) : ℝ := (u - 1 / 2) - P_J u`.
   - Differentiate `G_J` (`HasDerivAt.fun_sum` + `HasDerivAt.sin`): `HasDerivAt G_J (K_J u) u` for all `u : ℝ`!
   - Check `G_J (1 / 2) = 0` (`sin (π * h) = 0` via `Real.sin_nat_mul_pi`), `G_J (1 - u) = -G_J u`, and `G_J 1 - G_J 0 = 1`,
     so `∫ t in (0 : ℝ)..1, K_J t = 1`, and by `K_J (1 - t) = K_J t`, `∫ t in (0 : ℝ)..(1 / 2), K_J t = 1 / 2`!
   - Hence for `u ∈ [0, 1 / 2]`, `|G_J u| = ∫ t in u..(1 / 2), K_J t ≤ 1 / 2`, AND for `u ∈ (0, 1 / 2]`, since
     `‖∑_{j < J} e(j t)‖ ≤ 1 / (2 t)` (`kernel_mul` + `T90.1`), `K_J t ≤ 27 / (J^3 * 16 * t^4) ≤ 2 / (J^3 * t^4)`,
     so FTC (`HasDerivAt` of `t ↦ -2 / (3 * J^3 * t^3)`) gives `|G_J u| ≤ 2 / (3 * (J : ℝ) ^ 3 * u ^ 3) ≤ 1 / ((J : ℝ) ^ 2 * u ^ 2)` when `1 / (J : ℝ) ≤ u`!
3. **Positive Majorant `W_J(x)`**:
   - Define `W_J (x : ℝ) : ℝ := (1 / (2 * (J : ℝ) ^ 2)) * ∑ m ∈ Finset.Icc 1 (2 * J), ‖∑ j ∈ Finset.range m, e (j * x)‖ ^ 2`.
   - Expand `‖∑_{j < m} e(j x)‖ ^ 2 = m + 2 * ∑ h ∈ Icc 1 (m - 1), (m - h) * cos(2π h x)`, so
     `W_J x = c₀ + ∑ h ∈ Icc 1 (2 * J), b_J h * cos(2π h x)` with `0 ≤ c₀ ≤ 5 / 4` and `0 ≤ b_J h ≤ 4`!
   - Lower bound `W_J u` on `u ∈ [0, 1 / 2]` in 3 cases (`sin(π u) ≤ π u ≤ 4 u` via `Real.sin_le` + `Real.pi_lt_four`):
     * `0 ≤ u ≤ 1 / (4 * J)`: for `m ∈ Icc (J + 1) (2 * J)` (`J` terms), `‖∑_{j < m} e(j u)‖ ≥ m / 2` (check `u = 0` directly,
       and for `0 < u ≤ 1/(4J)`, `sin(π m u) ≥ 2 m u` via `Real.mul_le_sin` and `sin(π u) ≤ 4 u` gives `‖∑‖ = sin(π m u)/sin(π u) ≥ m / 2`!),
       so `W_J u ≥ (J * (J / 2)^2) / (2 * J^2) = J / 8`!
     * `1 / (4 * J) ≤ u ≤ 1 / (2 * J)`: for `m ∈ Icc J (J + J / 2)` (`J / 2 + 1 ≥ J / 2` terms), `π / 4 ≤ π * m * u ≤ 3 * π / 4`,
       where `Real.sin (π * m * u) ≥ Real.sin (π / 4) = √2 / 2` (`sin^2 ≥ 1 / 2`), while `sin(π u) ≤ 4 u`, so
       `W_J u ≥ ((J / 2) * (1 / 2)) / (2 * J^2 * 16 * u^2) = 1 / (128 * J * u^2)`!
     * `1 / (2 * J) ≤ u ≤ 1 / 2`: `∑_{m=1}^{2J} sin^2(π m u) = J - (1/2) Re (∑_{m ∈ Ioc 0 (2J)} e(m u)) ≥ J - (1/2)*(1/(2u)) ≥ J / 2`
       (using `T90.2` `norm_sum_e_mul_le_inv_two_mul` at `M = 0, N = 2 * J`, `δ = u`!), so `W_J u ≥ (J / 2) / (2 * J^2 * 16 * u^2) = 1 / (64 * J * u^2)`!
   - Thus for ALL `u ∈ [0, 1 / 2]`, `|G_J u| ≤ (128 / (J : ℝ)) * W_J u`, and by `1 - u` symmetry + `Int.fract` 1-periodicity,
     `|(Int.fract x - 1 / 2) - P_J x| ≤ (128 / (J : ℝ)) * W_J x` for ALL `x : ℝ`!
   - Sum over `d ∈ S`, use `|∑ d, sin(2π h f d)| ≤ ‖∑ d, e(h * f d)‖` and `|∑ d, cos(2π h f d)| ≤ ‖∑ d, e(h * f d)‖`
     (`|z.re| ≤ ‖z‖`, `|z.im| ≤ ‖z‖`) and `1 / (J : ℝ) ≤ 2 / (h : ℝ)` for `h ≤ 2 * J`:
     `128 * (5 / 4) = 160 ≤ 200`, and `2 / (2 * π * h) + (128 * 4 * 2) / h ≤ (1 + 1024) / h ≤ 1200 / h`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma e_re (x : ℝ) : (Andrica.Vendor.e x).re = Real.cos (2 * Real.pi * x) := by
  unfold Andrica.Vendor.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private lemma e_im (x : ℝ) : (Andrica.Vendor.e x).im = Real.sin (2 * Real.pi * x) := by
  unfold Andrica.Vendor.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

private lemma e_add_int (x : ℝ) (k : ℤ) : Andrica.Vendor.e (x + (k : ℝ)) = Andrica.Vendor.e x := by
  rw [Andrica.Vendor.e_add, Andrica.Vendor.Prelim.LS.e_int, mul_one]

private def Q_J (J : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range J ×ˢ Finset.range J) ×ˢ (Finset.range J ×ˢ Finset.range J)

private def omegaQ (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  (q.1.1 : ℤ) - q.1.2 + q.2.1 - q.2.2

private def Q0 (J : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Q_J J).filter (fun q => omegaQ q = 0)

private lemma norm_sum_e_range_sq_complex (m : ℕ) (x : ℝ) :
    ((‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range m ×ˢ Finset.range m,
        Andrica.Vendor.e ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * x) := by
  set Z := ∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)
  have hnorm : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * starRingEnd ℂ Z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
  rw [hnorm, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Andrica.Vendor.conj_e, ← Andrica.Vendor.e_add]
  congr 1
  push_cast
  ring

private lemma norm_sum_e_range_sq_re (m : ℕ) (x : ℝ) :
    ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)‖ ^ 2 =
      ∑ p ∈ Finset.range m ×ˢ Finset.range m,
        Real.cos (2 * Real.pi * (((p.1 : ℤ) - p.2 : ℤ) : ℝ) * x) := by
  have h := congrArg Complex.re (norm_sum_e_range_sq_complex m x)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e_re]
  ring_nf

private lemma norm_sum_e_pow_four (J : ℕ) (t : ℝ) :
    ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4 =
      ∑ q ∈ Q_J J, Real.cos (2 * Real.pi * (omegaQ q : ℝ) * t) := by
  set Z := ∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)
  have h2 : ((‖Z‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range J ×ˢ Finset.range J,
        Andrica.Vendor.e ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * t) :=
    norm_sum_e_range_sq_complex J t
  have h4 : ((‖Z‖ ^ 4 : ℝ) : ℂ) =
      ∑ q ∈ Q_J J, Andrica.Vendor.e ((omegaQ q : ℝ) * t) := by
    rw [show (‖Z‖ ^ 4 : ℝ) = (‖Z‖ ^ 2) * (‖Z‖ ^ 2) by ring, Complex.ofReal_mul, h2,
      Finset.sum_mul_sum, Q_J, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Andrica.Vendor.e_add]
    congr 1
    simp only [omegaQ]
    push_cast
    ring
  have hre := congrArg Complex.re h4
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [e_re]
  ring_nf

private lemma card_Q0_ge_half_cube (J : ℕ) : (J / 2) ^ 3 ≤ (Q0 J).card := by
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    (Finset.range (J / 2) ×ˢ Finset.range (J / 2)) ×ˢ Finset.range (J / 2)
  let φ : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
    ((x.1.1, x.1.2), (x.1.2 + x.2, x.1.1 + x.2))
  have hTcard : T.card = (J / 2) ^ 3 := by
    simp only [T, Finset.card_product, Finset.card_range]
    ring
  rw [← hTcard]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe] at hx
    simp only [T, Finset.mem_product, Finset.mem_range] at hx
    rw [Finset.mem_coe, Q0, Finset.mem_filter, Q_J, Finset.mem_product, Finset.mem_product,
      Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    dsimp only [φ]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp only [omegaQ]; omega⟩
  · intro x hx y hy hxy
    simp only [φ, Prod.mk.injEq] at hxy
    ext <;> omega

private lemma card_Q0_pos {J : ℕ} (hJ : 2 ≤ J) : 0 < (Q0 J).card := by
  have h1 : 1 ≤ J / 2 := by omega
  have h2 : 1 ≤ (J / 2) ^ 3 := Nat.one_le_pow 3 (J / 2) h1
  exact lt_of_lt_of_le Nat.zero_lt_one (h2.trans (card_Q0_ge_half_cube J))

private lemma card_Q0_ge {J : ℕ} (hJ : 2 ≤ J) : (J : ℝ) ^ 3 / 27 ≤ ((Q0 J).card : ℝ) := by
  have hdiv : J ≤ 3 * (J / 2) := by omega
  have hdivR : (J : ℝ) / 3 ≤ ((J / 2 : ℕ) : ℝ) := by
    have : (J : ℝ) ≤ 3 * ((J / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) / 3 := by positivity
  have hpow : ((J : ℝ) / 3) ^ 3 ≤ (((J / 2 : ℕ) : ℝ)) ^ 3 := by
    gcongr
  have hQ : (((J / 2) ^ 3 : ℕ) : ℝ) ≤ ((Q0 J).card : ℝ) := by
    exact_mod_cast card_Q0_ge_half_cube J
  push_cast at hQ
  linarith [show ((J : ℝ) / 3) ^ 3 = (J : ℝ) ^ 3 / 27 by ring]

private lemma card_filter_omegaQ_eq_le (J : ℕ) (m : ℤ) :
    ((Q_J J).filter (fun q => omegaQ q = m)).card ≤ (Q0 J).card := by
  let R : Finset (ℕ × ℕ) := Finset.range J ×ˢ Finset.range J
  let T : Finset ℤ := Finset.Ico 0 (2 * (J : ℤ))
  let c : ℤ → ℝ := fun k => ((R.filter (fun p => (p.1 : ℤ) + (p.2 : ℤ) = k)).card : ℝ)
  have hcount : ∀ n : ℤ,
      (((Q_J J).filter (fun q => omegaQ q = n)).card : ℝ) = ∑ s ∈ T, c s * c (s + n) := by
    intro n
    rw [Finset.card_filter]
    push_cast
    have hswap : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℝ),
        (∑ q ∈ Q_J J, f q.1.1 q.1.2 q.2.1 q.2.2) =
        ∑ p₂ ∈ R, ∑ p₁ ∈ R, f p₁.1 p₂.1 p₁.2 p₂.2 := by
      intro f
      simp only [Q_J, R, Finset.sum_product]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      trans (∑ a ∈ Finset.range J, ∑ d ∈ Finset.range J, ∑ c' ∈ Finset.range J, f a b c' d)
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap (fun a b c' d => if omegaQ ((a, b), (c', d)) = n then (1 : ℝ) else 0)]
    have hinner : ∀ p₂ ∈ R,
        (∑ p₁ ∈ R, if omegaQ ((p₁.1, p₂.1), (p₁.2, p₂.2)) = n then (1 : ℝ) else 0) =
          c ((p₂.1 : ℤ) + (p₂.2 : ℤ) + n) := by
      intro p₂ _
      have hpred : ∀ p₁ : ℕ × ℕ,
          (omegaQ ((p₁.1, p₂.1), (p₁.2, p₂.2)) = n) ↔
            ((p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) + n) := by
        intro p₁; simp only [omegaQ]; omega
      simp_rw [hpred]
      have hnat : (∑ p₁ ∈ R, if (p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) + n
            then (1 : ℝ) else 0) =
          ((∑ p₁ ∈ R, if (p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) + n
            then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hnat, ← Finset.card_filter]
    rw [Finset.sum_congr rfl hinner]
    have hmaps : ∀ p₂ ∈ R, (p₂.1 : ℤ) + (p₂.2 : ℤ) ∈ T := by
      intro p₂ hp₂
      simp only [R, Finset.mem_product, Finset.mem_range] at hp₂
      simp only [T, Finset.mem_Ico]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p₂ => c ((p₂.1 : ℤ) + (p₂.2 : ℤ) + n))]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hconst : ∀ p₂ ∈ R.filter (fun p₂ => (p₂.1 : ℤ) + (p₂.2 : ℤ) = s),
        c ((p₂.1 : ℤ) + (p₂.2 : ℤ) + n) = c (s + n) := by
      intro p₂ hp₂
      rw [(Finset.mem_filter.mp hp₂).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hQ0 : ((Q0 J).card : ℝ) = ∑ s ∈ T, c s ^ 2 := by
    have h0 := hcount 0
    simp only [add_zero] at h0
    dsimp only [Q0]
    rw [h0]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hc_zero : ∀ k ∉ T, c k = 0 := by
    intro k hk
    have hfilt : R.filter (fun p => (p.1 : ℤ) + (p.2 : ℤ) = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hk_eq
      simp only [R, Finset.mem_product, Finset.mem_range] at hp
      apply hk
      simp only [T, Finset.mem_Ico]
      omega
    simp [c, hfilt]
  have hshift : ∑ s ∈ T, c (s + m) ^ 2 ≤ ∑ k ∈ T, c k ^ 2 := by
    have h1 : ∑ s ∈ T, c (s + m) ^ 2 =
        ∑ s ∈ T, (if s + m ∈ T then c (s + m) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with hs
      · rfl
      · rw [hc_zero _ hs, zero_pow two_ne_zero]
    rw [h1, ← Finset.sum_filter]
    have hinj : ∀ s₁ ∈ T.filter (fun s => s + m ∈ T),
        ∀ s₂ ∈ T.filter (fun s => s + m ∈ T), s₁ + m = s₂ + m → s₁ = s₂ := by
      intro s₁ _ s₂ _ h; omega
    rw [← Finset.sum_image (g := fun s => s + m) (f := fun k => c k ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp hs).2
  have hbound : 2 * (((Q_J J).filter (fun q => omegaQ q = m)).card : ℝ) ≤ 2 * ((Q0 J).card : ℝ) := by
    rw [hcount m, hQ0, Finset.mul_sum]
    calc ∑ s ∈ T, 2 * (c s * c (s + m))
        ≤ ∑ s ∈ T, (c s ^ 2 + c (s + m) ^ 2) := by
          refine Finset.sum_le_sum fun s _ => ?_
          linarith [sq_nonneg (c s - c (s + m))]
      _ = ∑ s ∈ T, c s ^ 2 + ∑ s ∈ T, c (s + m) ^ 2 := Finset.sum_add_distrib
      _ ≤ ∑ s ∈ T, c s ^ 2 + ∑ k ∈ T, c k ^ 2 := add_le_add le_rfl hshift
      _ = 2 * ∑ s ∈ T, c s ^ 2 := by ring
  exact_mod_cast (by linarith : (((Q_J J).filter (fun q => omegaQ q = m)).card : ℝ) ≤ ((Q0 J).card : ℝ))

private noncomputable def a_J (J h : ℕ) : ℝ :=
  (((Q_J J).filter (fun q => (omegaQ q).natAbs = h)).card : ℝ) / ((Q0 J).card : ℝ)

private lemma a_J_nonneg (J h : ℕ) : 0 ≤ a_J J h := by
  unfold a_J; positivity

private lemma a_J_le_two {J : ℕ} (hJ : 2 ≤ J) (h : ℕ) : a_J J h ≤ 2 := by
  unfold a_J
  have hpos : (0 : ℝ) < (Q0 J).card := by exact_mod_cast card_Q0_pos hJ
  rw [div_le_iff₀ hpos]
  have hsub : (Q_J J).filter (fun q => (omegaQ q).natAbs = h) ⊆
      (Q_J J).filter (fun q => omegaQ q = (h : ℤ)) ∪
        (Q_J J).filter (fun q => omegaQ q = -(h : ℤ)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_union] at hq ⊢
    rcases Int.natAbs_eq (omegaQ q) with hpos_eq | hneg_eq
    · left; exact ⟨hq.1, by rw [hpos_eq, hq.2]⟩
    · right; exact ⟨hq.1, by rw [hneg_eq, hq.2]⟩
  have hcard : ((Q_J J).filter (fun q => (omegaQ q).natAbs = h)).card ≤ 2 * (Q0 J).card := by
    calc ((Q_J J).filter (fun q => (omegaQ q).natAbs = h)).card
        ≤ (((Q_J J).filter (fun q => omegaQ q = (h : ℤ))) ∪
            ((Q_J J).filter (fun q => omegaQ q = -(h : ℤ)))).card := Finset.card_le_card hsub
      _ ≤ ((Q_J J).filter (fun q => omegaQ q = (h : ℤ))).card +
            ((Q_J J).filter (fun q => omegaQ q = -(h : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Q0 J).card + (Q0 J).card :=
            Nat.add_le_add (card_filter_omegaQ_eq_le J h) (card_filter_omegaQ_eq_le J (-h))
      _ = 2 * (Q0 J).card := by ring
  exact_mod_cast hcard

private noncomputable def K_J (J : ℕ) (t : ℝ) : ℝ :=
  (1 / ((Q0 J).card : ℝ)) * ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4

private lemma K_J_nonneg (J : ℕ) (t : ℝ) : 0 ≤ K_J J t := by
  unfold K_J; positivity

private lemma K_J_eq_sum {J : ℕ} (hJ : 2 ≤ J) (t : ℝ) :
    K_J J t = 1 + ∑ h ∈ Finset.Icc 1 (2 * J), a_J J h * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
  unfold K_J
  rw [norm_sum_e_pow_four]
  have hmaps : ∀ q ∈ Q_J J, (omegaQ q).natAbs ∈ Finset.Icc 0 (2 * J) := by
    intro q hq
    simp only [Q_J, Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_Icc, omegaQ]
    exact ⟨Nat.zero_le _, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun q => Real.cos (2 * Real.pi * (omegaQ q : ℝ) * t))]
  have hfiber : ∀ n ∈ Finset.Icc 0 (2 * J),
      ∑ q ∈ (Q_J J).filter (fun q => (omegaQ q).natAbs = n),
        Real.cos (2 * Real.pi * (omegaQ q : ℝ) * t) =
      (((Q_J J).filter (fun q => (omegaQ q).natAbs = n)).card : ℝ) *
        Real.cos (2 * Real.pi * (n : ℝ) * t) := by
    intro n _
    have hconst : ∀ q ∈ (Q_J J).filter (fun q => (omegaQ q).natAbs = n),
        Real.cos (2 * Real.pi * (omegaQ q : ℝ) * t) = Real.cos (2 * Real.pi * (n : ℝ) * t) := by
      intro q hq
      have hna : (omegaQ q).natAbs = n := (Finset.mem_filter.mp hq).2
      rcases Int.natAbs_eq (omegaQ q) with hpos_eq | hneg_eq
      · rw [hpos_eq, hna]; norm_cast
      · rw [hneg_eq, hna]
        push_cast
        rw [show 2 * Real.pi * -(n : ℝ) * t = -(2 * Real.pi * (n : ℝ) * t) by ring, Real.cos_neg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfiber]
  have hsplit : Finset.Icc 0 (2 * J) = insert 0 (Finset.Icc 1 (2 * J)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hzero_filt : (Q_J J).filter (fun q => (omegaQ q).natAbs = 0) = Q0 J := by
    ext q; simp [Q0]
  rw [hzero_filt]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  have hQ0_ne : ((Q0 J).card : ℝ) ≠ 0 := by exact_mod_cast (card_Q0_pos hJ).ne'
  rw [mul_add, one_div, inv_mul_cancel₀ hQ0_ne, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold a_J
  ring

private noncomputable def P_J (J : ℕ) (x : ℝ) : ℝ :=
  -∑ h ∈ Finset.Icc 1 (2 * J),
    a_J J h * Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ))

private noncomputable def G_J (J : ℕ) (u : ℝ) : ℝ :=
  (u - 1 / 2) - P_J J u

private lemma P_J_add_int (J : ℕ) (x : ℝ) (k : ℤ) : P_J J (x + (k : ℝ)) = P_J J x := by
  unfold P_J
  refine congrArg Neg.neg (Finset.sum_congr rfl fun h _ => ?_)
  have hsin : Real.sin (2 * Real.pi * (h : ℝ) * (x + (k : ℝ))) =
      Real.sin (2 * Real.pi * (h : ℝ) * x) := by
    rw [mul_assoc (2 * Real.pi), ← e_im ((h : ℝ) * (x + (k : ℝ))),
      mul_assoc (2 * Real.pi), ← e_im ((h : ℝ) * x)]
    have heq : (h : ℝ) * (x + (k : ℝ)) = (h : ℝ) * x + (((h : ℤ) * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [heq, e_add_int]
  rw [hsin]

private lemma P_J_neg (J : ℕ) (x : ℝ) : P_J J (-x) = -P_J J x := by
  unfold P_J
  rw [neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show 2 * Real.pi * (h : ℝ) * -x = -(2 * Real.pi * (h : ℝ) * x) by ring, Real.sin_neg]
  ring

private lemma P_J_one_sub (J : ℕ) (u : ℝ) : P_J J (1 - u) = -P_J J u := by
  rw [show (1 : ℝ) - u = -u + ((1 : ℤ) : ℝ) by ring, P_J_add_int, P_J_neg]

private lemma P_J_zero (J : ℕ) : P_J J 0 = 0 := by
  simp [P_J]

private lemma P_J_half (J : ℕ) : P_J J (1 / 2) = 0 := by
  unfold P_J
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [show 2 * Real.pi * (h : ℝ) * (1 / 2) = (h : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
  simp

private lemma G_J_zero (J : ℕ) : G_J J 0 = -1 / 2 := by
  rw [G_J, P_J_zero]; norm_num

private lemma G_J_half (J : ℕ) : G_J J (1 / 2) = 0 := by
  rw [G_J, P_J_half]; norm_num

private lemma hasDerivAt_G_J {J : ℕ} (hJ : 2 ≤ J) (u : ℝ) : HasDerivAt (G_J J) (K_J J u) u := by
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ h ∈ Finset.Icc 1 (2 * J),
        a_J J h * Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ)))
      (∑ h ∈ Finset.Icc 1 (2 * J), a_J J h * Real.cos (2 * Real.pi * (h : ℝ) * u)) u := by
    apply HasDerivAt.fun_sum
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hden : 2 * Real.pi * (h : ℝ) ≠ 0 := by
      have : (0 : ℝ) < h := by exact_mod_cast hh1
      positivity [Real.pi_pos]
    have hinner : HasDerivAt (fun x : ℝ => 2 * Real.pi * (h : ℝ) * x) (2 * Real.pi * (h : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * (h : ℝ))
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * (h : ℝ) * x))
        (Real.cos (2 * Real.pi * (h : ℝ) * u) * (2 * Real.pi * (h : ℝ))) u :=
      hinner.sin
    have hterm : HasDerivAt
        (fun x : ℝ => a_J J h * Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ)))
        (a_J J h * (Real.cos (2 * Real.pi * (h : ℝ) * u) * (2 * Real.pi * (h : ℝ))) /
          (2 * Real.pi * (h : ℝ))) u :=
      (hsin.const_mul (a_J J h)).div_const (2 * Real.pi * (h : ℝ))
    convert hterm using 1
    field_simp [hden]
  have hP : HasDerivAt (P_J J)
      (-∑ h ∈ Finset.Icc 1 (2 * J), a_J J h * Real.cos (2 * Real.pi * (h : ℝ) * u)) u := by
    have hcomp := (hasDerivAt_neg _).comp u hsum
    rw [neg_one_mul] at hcomp
    exact hcomp
  have hlin : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := by
    simpa using (hasDerivAt_id u).sub_const (1 / 2)
  have hG : HasDerivAt (G_J J)
      (1 - -∑ h ∈ Finset.Icc 1 (2 * J), a_J J h * Real.cos (2 * Real.pi * (h : ℝ) * u)) u :=
    hlin.sub hP
  rw [sub_neg_eq_add, ← K_J_eq_sum hJ u] at hG
  exact hG

private lemma G_J_bounds_Icc {J : ℕ} (hJ : 2 ≤ J) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -1 / 2 ≤ G_J J u ∧ G_J J u ≤ 0 := by
  have hdiff : Differentiable ℝ (G_J J) := fun x => (hasDerivAt_G_J hJ x).differentiableAt
  have hderiv_nonneg : ∀ x : ℝ, 0 ≤ deriv (G_J J) x := by
    intro x
    rw [(hasDerivAt_G_J hJ x).deriv]
    exact K_J_nonneg J x
  have hmono : Monotone (G_J J) := monotone_of_deriv_nonneg hdiff hderiv_nonneg
  constructor
  · have h0 := hmono hu0; rwa [G_J_zero] at h0
  · have h1 := hmono hu1; rwa [G_J_half] at h1

private lemma norm_sum_e_range_le_inv_two_mul (J : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ≤ 1 / (2 * t) := by
  have he : ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ =
      ‖∑ n ∈ Finset.Ioc 0 (0 + J), Andrica.Vendor.e (t * (n : ℝ))‖ := by
    have hmul : Andrica.Vendor.e t * ∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t) =
        ∑ n ∈ Finset.Ioc 0 (0 + J), Andrica.Vendor.e (t * (n : ℝ)) := by
      rw [Finset.mul_sum, zero_add]
      trans (∑ j ∈ Finset.range J, Andrica.Vendor.e (t * ((j + 1 : ℕ) : ℝ)))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Andrica.Vendor.e_add]
        congr 1; push_cast; ring
      · symm
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Ioc] at hn
          simp only [Finset.mem_range]; omega
        · intro n₁ hn₁ n₂ hn₂ h
          simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          simp only [Finset.mem_Ioc] at hn
          have h1 : 1 ≤ n := hn.1
          have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub h1]; push_cast; ring
          rw [hcast]
          congr 1; push_cast; ring
    rw [← hmul, norm_mul, Andrica.Vendor.norm_e, one_mul]
  rw [he]
  have hfract : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0.le, by linarith⟩
  exact norm_sum_e_mul_le_inv_two_mul 0 J ht0 ht1 (by linarith) (by linarith)

private lemma K_J_le_of_pos {J : ℕ} (hJ : 2 ≤ J) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    K_J J t ≤ 2 / ((J : ℝ) ^ 3 * t ^ 4) := by
  unfold K_J
  have hQ0 : (J : ℝ) ^ 3 / 27 ≤ ((Q0 J).card : ℝ) := card_Q0_ge hJ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hQpos : (0 : ℝ) < (Q0 J).card := by exact_mod_cast card_Q0_pos hJ
  have hinv : 1 / ((Q0 J).card : ℝ) ≤ 27 / (J : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ hQpos (by positivity)]
    linarith
  have hsum : ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4 ≤ (1 / (2 * t)) ^ 4 := by
    gcongr
    exact norm_sum_e_range_le_inv_two_mul J ht0 ht1
  calc (1 / ((Q0 J).card : ℝ)) * ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4
      ≤ (27 / (J : ℝ) ^ 3) * (1 / (2 * t)) ^ 4 := by
        gcongr
    _ = (27 / 16) / ((J : ℝ) ^ 3 * t ^ 4) := by ring
    _ ≤ 2 / ((J : ℝ) ^ 3 * t ^ 4) := by
        gcongr
        norm_num

private lemma abs_G_J_le_tail {J : ℕ} (hJ : 2 ≤ J) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |G_J J u| ≤ 2 / (3 * (J : ℝ) ^ 3 * u ^ 3) := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  let F : ℝ → ℝ := fun t => -2 / (3 * (J : ℝ) ^ 3 * t ^ 3)
  let H : ℝ → ℝ := fun t => F t - G_J J t
  have hF_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt F (2 / ((J : ℝ) ^ 3 * t ^ 4)) t := by
    intro t ht
    have hpow : HasDerivAt (fun x : ℝ => 3 * (J : ℝ) ^ 3 * x ^ 3)
        (3 * (J : ℝ) ^ 3 * (3 * t ^ 2)) t := by
      simpa using ((hasDerivAt_pow 3 t).const_mul (3 * (J : ℝ) ^ 3))
    have hden_ne : 3 * (J : ℝ) ^ 3 * t ^ 3 ≠ 0 := by positivity
    have hinv : HasDerivAt (fun x : ℝ => (-2 : ℝ) / (3 * (J : ℝ) ^ 3 * x ^ 3))
        ((0 * (3 * (J : ℝ) ^ 3 * t ^ 3) - (-2 : ℝ) * (3 * (J : ℝ) ^ 3 * (3 * t ^ 2))) /
          (3 * (J : ℝ) ^ 3 * t ^ 3) ^ 2) t :=
      (hasDerivAt_const t (-2 : ℝ)).div hpow hden_ne
    convert hinv using 1
    field_simp [ht, hJpos.ne']
    ring
  have hcontF : ContinuousOn F (Set.Ioc 0 (1 / 2)) :=
    fun t ht => (hF_deriv t ht.1.ne').continuousAt.continuousWithinAt
  have hcontG : ContinuousOn (G_J J) (Set.Ioc 0 (1 / 2)) :=
    (show Differentiable ℝ (G_J J) from fun x => (hasDerivAt_G_J hJ x).differentiableAt).continuous.continuousOn
  have hcont : ContinuousOn H (Set.Ioc 0 (1 / 2)) := hcontF.sub hcontG
  have hderiv : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt H (2 / ((J : ℝ) ^ 3 * t ^ 4) - K_J J t)
        (interior (Set.Ioc (0 : ℝ) (1 / 2))) t := by
    intro t ht
    rw [interior_Ioc] at ht
    exact ((hF_deriv t ht.1.ne').sub (hasDerivAt_G_J hJ t)).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
      0 ≤ 2 / ((J : ℝ) ^ 3 * t ^ 4) - K_J J t := by
    intro t ht
    rw [interior_Ioc] at ht
    linarith [K_J_le_of_pos hJ ht.1 ht.2.le]
  have hmono : MonotoneOn H (Set.Ioc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (1 / 2)) hcont hderiv hnonneg
  have hle : H u ≤ H (1 / 2) :=
    hmono ⟨hu0, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
  have hHhalf : H (1 / 2) ≤ 0 := by
    simp only [H, F, G_J_half, sub_zero]
    have : (0 : ℝ) < 3 * (J : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 3 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
  have hGbd := G_J_bounds_Icc hJ hu0.le hu1
  rw [abs_of_nonpos hGbd.2]
  have : F u - G_J J u ≤ 0 := hle.trans hHhalf
  linarith [show -F u = 2 / (3 * (J : ℝ) ^ 3 * u ^ 3) by simp only [F]; ring]

private noncomputable def W_J (J : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 * (J : ℝ) ^ 2)) *
    ∑ m ∈ Finset.Icc 1 (2 * J), ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)‖ ^ 2

private lemma W_J_nonneg (J : ℕ) (x : ℝ) : 0 ≤ W_J J x := by
  unfold W_J
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma W_J_add_int (J : ℕ) (x : ℝ) (k : ℤ) : W_J J (x + (k : ℝ)) = W_J J x := by
  unfold W_J
  refine congrArg ((1 / (2 * (J : ℝ) ^ 2)) * ·) (Finset.sum_congr rfl fun m _ => ?_)
  have hsum : ∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * (x + (k : ℝ))) =
      ∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (j : ℝ) * (x + (k : ℝ)) = (j : ℝ) * x + (((j : ℤ) * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [heq, e_add_int]
  rw [hsum]

private lemma W_J_neg (J : ℕ) (x : ℝ) : W_J J (-x) = W_J J x := by
  unfold W_J
  refine congrArg ((1 / (2 * (J : ℝ) ^ 2)) * ·) (Finset.sum_congr rfl fun m _ => ?_)
  have hconj : ∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * -x) =
      starRingEnd ℂ (∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Andrica.Vendor.conj_e]
    congr 1; ring
  rw [hconj, Complex.norm_conj]

private lemma W_J_one_sub (J : ℕ) (x : ℝ) : W_J J (1 - x) = W_J J x := by
  rw [show (1 : ℝ) - x = -x + ((1 : ℤ) : ℝ) by ring, W_J_add_int, W_J_neg]

private lemma two_mul_sum_Icc_one (M : ℕ) : 2 * ∑ m ∈ Finset.Icc 1 M, m = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M), mul_add, ih]
    ring

private noncomputable def c_J (J : ℕ) : ℝ :=
  (1 / (2 * (J : ℝ) ^ 2)) * ∑ m ∈ Finset.Icc 1 (2 * J), (m : ℝ)

private noncomputable def b_J (J h : ℕ) : ℝ :=
  (1 / (2 * (J : ℝ) ^ 2)) * ∑ m ∈ Finset.Icc 1 (2 * J),
    (((Finset.range m ×ˢ Finset.range m).filter
      (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = h)).card : ℝ)

private lemma c_J_bounds {J : ℕ} (hJ : 2 ≤ J) : 0 ≤ c_J J ∧ c_J J ≤ 5 / 4 := by
  unfold c_J
  constructor
  · positivity
  · have hsum_nat : 2 * ∑ m ∈ Finset.Icc 1 (2 * J), m = (2 * J) * (2 * J + 1) :=
      two_mul_sum_Icc_one (2 * J)
    have hsum_le : ∑ m ∈ Finset.Icc 1 (2 * J), (m : ℝ) ≤ (5 / 2) * (J : ℝ) ^ 2 := by
      have h1 : ((2 * ∑ m ∈ Finset.Icc 1 (2 * J), m : ℕ) : ℝ) = ((2 * J * (2 * J + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hsum_nat
      push_cast at h1
      have h2 : (2 * (J : ℝ)) * (2 * (J : ℝ) + 1) ≤ 5 * (J : ℝ) ^ 2 := by
        have hJ_real : (2 : ℝ) ≤ J := by exact_mod_cast hJ
        nlinarith
      linarith
    have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    calc (1 / (2 * (J : ℝ) ^ 2)) * ∑ m ∈ Finset.Icc 1 (2 * J), (m : ℝ)
        ≤ (1 / (2 * (J : ℝ) ^ 2)) * ((5 / 2) * (J : ℝ) ^ 2) := by gcongr
      _ = 5 / 4 := by field_simp [hJpos.ne']; ring

private lemma b_J_bounds {J : ℕ} (hJ : 2 ≤ J) (h : ℕ) : 0 ≤ b_J J h ∧ b_J J h ≤ 4 := by
  unfold b_J
  constructor
  · positivity
  · have hcard : ∀ m : ℕ,
        ((Finset.range m ×ˢ Finset.range m).filter
          (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = h)).card ≤ 2 * m := by
      intro m
      have hsub : (Finset.range m ×ˢ Finset.range m).filter
          (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = h) ⊆
          (Finset.range m).image (fun k => (k + h, k)) ∪
            (Finset.range m).image (fun k => (k, k + h)) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image] at hp ⊢
        rcases Int.natAbs_eq ((p.1 : ℤ) - (p.2 : ℤ)) with h1 | h2
        · left
          refine ⟨p.2, hp.1.2, Prod.ext ?_ rfl⟩
          omega
        · right
          refine ⟨p.1, hp.1.1, Prod.ext rfl ?_⟩
          omega
      calc ((Finset.range m ×ˢ Finset.range m).filter
            (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = h)).card
          ≤ ((Finset.range m).image (fun k => (k + h, k)) ∪
              (Finset.range m).image (fun k => (k, k + h))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.range m).image (fun k => (k + h, k))).card +
              ((Finset.range m).image (fun k => (k, k + h))).card := Finset.card_union_le _ _
        _ ≤ (Finset.range m).card + (Finset.range m).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * m := by simp [Finset.card_range]; ring
    have hsum_le : ∑ m ∈ Finset.Icc 1 (2 * J),
          (((Finset.range m ×ˢ Finset.range m).filter
            (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = h)).card : ℝ) ≤
          2 * ∑ m ∈ Finset.Icc 1 (2 * J), (m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      exact_mod_cast hcard m
    calc (1 / (2 * (J : ℝ) ^ 2)) * ∑ m ∈ Finset.Icc 1 (2 * J),
          (((Finset.range m ×ˢ Finset.range m).filter
            (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = h)).card : ℝ)
        ≤ (1 / (2 * (J : ℝ) ^ 2)) * (2 * ∑ m ∈ Finset.Icc 1 (2 * J), (m : ℝ)) := by gcongr
      _ = 2 * c_J J := by unfold c_J; ring
      _ ≤ 2 * (5 / 4) := by linarith [(c_J_bounds hJ).2]
      _ ≤ 4 := by norm_num

private lemma W_J_eq_sum (J : ℕ) (x : ℝ) :
    W_J J x = c_J J + ∑ h ∈ Finset.Icc 1 (2 * J), b_J J h * Real.cos (2 * Real.pi * (h : ℝ) * x) := by
  unfold W_J
  have hm_eq : ∀ m ∈ Finset.Icc 1 (2 * J),
      ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)‖ ^ 2 =
        (m : ℝ) + ∑ h ∈ Finset.Icc 1 (2 * J),
          (((Finset.range m ×ˢ Finset.range m).filter
            (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = h)).card : ℝ) *
            Real.cos (2 * Real.pi * (h : ℝ) * x) := by
    intro m hm
    have hm_le : m ≤ 2 * J := (Finset.mem_Icc.mp hm).2
    rw [norm_sum_e_range_sq_re]
    have hmaps : ∀ p ∈ Finset.range m ×ˢ Finset.range m,
        ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ∈ Finset.Icc 0 (2 * J) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      exact ⟨Nat.zero_le _, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun p => Real.cos (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x))]
    have hfib : ∀ n ∈ Finset.Icc 0 (2 * J),
        ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter
            (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = n),
          Real.cos (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
        (((Finset.range m ×ˢ Finset.range m).filter
            (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = n)).card : ℝ) *
          Real.cos (2 * Real.pi * (n : ℝ) * x) := by
      intro n _
      have hconst : ∀ p ∈ (Finset.range m ×ˢ Finset.range m).filter
            (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = n),
          Real.cos (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
            Real.cos (2 * Real.pi * (n : ℝ) * x) := by
        intro p hp
        have hna : ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = n := (Finset.mem_filter.mp hp).2
        rcases Int.natAbs_eq ((p.1 : ℤ) - (p.2 : ℤ)) with h1 | h2
        · rw [h1, hna]; norm_cast
        · rw [h2, hna]
          push_cast
          rw [show 2 * Real.pi * -(n : ℝ) * x = -(2 * Real.pi * (n : ℝ) * x) by ring, Real.cos_neg]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfib]
    have hsplit : Finset.Icc 0 (2 * J) = insert 0 (Finset.Icc 1 (2 * J)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hdiag : (Finset.range m ×ˢ Finset.range m).filter
        (fun p => ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = 0) =
        (Finset.range m).image (fun k => (k, k)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Int.natAbs_eq_zero]
      constructor
      · rintro ⟨⟨hp1, _⟩, hp_eq⟩
        exact ⟨p.1, hp1, Prod.ext rfl (by omega)⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨hk, hk⟩, by omega⟩
    rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_range]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  rw [Finset.sum_congr rfl hm_eq, Finset.sum_add_distrib, Finset.sum_comm, mul_add]
  unfold c_J b_J
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]

private lemma norm_sum_e_range_eq_div (m : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ =
      |Real.sin (Real.pi * (m : ℝ) * u)| / Real.sin (Real.pi * u) := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0) (by nlinarith [Real.pi_pos])
  have hmul : Andrica.Vendor.e u * ∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u) =
      ∑ n ∈ Finset.Ioc 0 (0 + m), Andrica.Vendor.e (u * (n : ℝ)) := by
    rw [Finset.mul_sum, zero_add]
    symm
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      rw [← Andrica.Vendor.e_add]
      congr 1
      have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have h1 : 1 ≤ n := hn.1
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [this]; ring
  have hker := Andrica.Vendor.Prelim.LS.kernel_mul u 0 m
  rw [← hmul, Andrica.Vendor.Prelim.LS.e_half_sub] at hker
  have hrhs : Andrica.Vendor.e (u * ((0 + m : ℕ) : ℝ) + u / 2) -
      Andrica.Vendor.e (u * (0 : ℕ) + u / 2) =
      Andrica.Vendor.e (u * ((m : ℝ) + 1) / 2) *
        (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * ((u * (m : ℝ) : ℝ) : ℂ))) := by
    rw [← Andrica.Vendor.Prelim.LS.e_half_sub, mul_sub, ← Andrica.Vendor.e_add,
      ← Andrica.Vendor.e_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hrhs] at hker
  have hnorm_eq := congrArg (‖·‖) hker
  have hsin_cast1 : Complex.sin ((Real.pi : ℂ) * (u : ℂ)) = ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_sin]
  have hsin_cast2 : Complex.sin ((Real.pi : ℂ) * ((u * (m : ℝ) : ℝ) : ℂ)) =
      ((Real.sin (Real.pi * (m : ℝ) * u) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_sin,
      show Real.pi * (u * (m : ℝ)) = Real.pi * (m : ℝ) * u by ring]
  rw [hsin_cast1, hsin_cast2] at hnorm_eq
  simp only [norm_mul, Andrica.Vendor.norm_e, one_mul, mul_one, Complex.norm_two,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos] at hnorm_eq
  have hdiv : ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ * (2 * Real.sin (Real.pi * u)) =
      2 * |Real.sin (Real.pi * (m : ℝ) * u)| := by
    linarith
  rw [eq_div_iff hsin_pos.ne']
  linarith

private lemma abs_G_J_le_W_J {J : ℕ} (hJ : 2 ≤ J) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |G_J J u| ≤ (128 / (J : ℝ)) * W_J J u := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hGbd := G_J_bounds_Icc hJ hu0 hu1
  have hGabs : |G_J J u| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  by_cases hcase1 : u ≤ 1 / (4 * (J : ℝ))
  · -- Case 1: `0 ≤ u ≤ 1 / (4 * J)`
    have hm_lb : ∀ m ∈ Finset.Icc (J + 1) (2 * J),
        ((m : ℝ) / 2) ^ 2 ≤ ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 := by
      intro m hm
      have hm_mem := Finset.mem_Icc.mp hm
      have hm_le : (m : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hm_mem.2
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rcases hu0.eq_or_lt with rfl | hu_pos
      · simp only [mul_zero, Andrica.Vendor.e_zero, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, Complex.norm_natCast]
        have : (m : ℝ) / 2 ≤ m := by linarith
        gcongr
      · rw [norm_sum_e_range_eq_div m hu_pos hu1]
        have hsin_den_pos : 0 < Real.sin (Real.pi * u) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu_pos) (by nlinarith [Real.pi_pos])
        have hsin_den_le : Real.sin (Real.pi * u) ≤ 4 * u := by
          have h1 := Real.sin_le (mul_nonneg Real.pi_pos.le hu_pos.le)
          have hpi : Real.pi < 4 := Real.pi_lt_four
          nlinarith
        have hpi_mu_le : Real.pi * (m : ℝ) * u ≤ Real.pi / 2 := by
          have hmu : (m : ℝ) * u ≤ (2 * (J : ℝ)) * (1 / (4 * (J : ℝ))) := by
            exact mul_le_mul hm_le hcase1 hu_pos.le (by positivity)
          have hmu' : (m : ℝ) * u ≤ 1 / 2 := by
            calc (m : ℝ) * u ≤ (2 * (J : ℝ)) * (1 / (4 * (J : ℝ))) := hmu
              _ = 1 / 2 := by field_simp [hJpos.ne']; norm_num
          nlinarith [Real.pi_pos]
        have hsin_num_lb : 2 * (m : ℝ) * u ≤ Real.sin (Real.pi * (m : ℝ) * u) := by
          have hJor := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * (m : ℝ) * u) hpi_mu_le
          have : 2 / Real.pi * (Real.pi * (m : ℝ) * u) = 2 * (m : ℝ) * u := by
            field_simp [Real.pi_ne_zero]
          linarith
        have hnorm_lb : (m : ℝ) / 2 ≤ |Real.sin (Real.pi * (m : ℝ) * u)| / Real.sin (Real.pi * u) := by
          rw [le_div_iff₀ hsin_den_pos]
          calc (m : ℝ) / 2 * Real.sin (Real.pi * u)
              ≤ (m : ℝ) / 2 * (4 * u) := mul_le_mul_of_nonneg_left hsin_den_le (by positivity)
            _ = 2 * (m : ℝ) * u := by ring
            _ ≤ Real.sin (Real.pi * (m : ℝ) * u) := hsin_num_lb
            _ ≤ |Real.sin (Real.pi * (m : ℝ) * u)| := le_abs_self _
        gcongr
    have hsub : Finset.Icc (J + 1) (2 * J) ⊆ Finset.Icc 1 (2 * J) := by
      intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    have hW_lb : (J : ℝ) / 8 ≤ W_J J u := by
      unfold W_J
      have hsum_lb : (J : ℝ) * ((J : ℝ) / 2) ^ 2 ≤
          ∑ m ∈ Finset.Icc 1 (2 * J), ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 := by
        calc (J : ℝ) * ((J : ℝ) / 2) ^ 2
            = ∑ _ ∈ Finset.Icc (J + 1) (2 * J), ((J : ℝ) / 2) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have : 2 * J + 1 - (J + 1) = J := by omega
              rw [this]
          _ ≤ ∑ m ∈ Finset.Icc (J + 1) (2 * J), ((m : ℝ) / 2) ^ 2 := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm1' : (J : ℝ) ≤ m := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega)
              gcongr
          _ ≤ ∑ m ∈ Finset.Icc (J + 1) (2 * J),
                ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 :=
              Finset.sum_le_sum hm_lb
          _ ≤ ∑ m ∈ Finset.Icc 1 (2 * J),
                ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      calc (J : ℝ) / 8
          = (1 / (2 * (J : ℝ) ^ 2)) * ((J : ℝ) * ((J : ℝ) / 2) ^ 2) := by
            field_simp [hJpos.ne']; ring
        _ ≤ (1 / (2 * (J : ℝ) ^ 2)) *
              ∑ m ∈ Finset.Icc 1 (2 * J),
                ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 := by gcongr
    calc |G_J J u| ≤ 1 / 2 := hGabs
      _ ≤ 16 := by norm_num
      _ = (128 / (J : ℝ)) * ((J : ℝ) / 8) := by field_simp [hJpos.ne']; ring
      _ ≤ (128 / (J : ℝ)) * W_J J u := by gcongr
  · push Not at hcase1
    have hu_pos : 0 < u := lt_of_le_of_lt (by positivity) hcase1
    have hsin_den_pos : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu_pos) (by nlinarith [Real.pi_pos])
    have hsin_den_le : Real.sin (Real.pi * u) ≤ 4 * u := by
      have h1 := Real.sin_le (mul_nonneg Real.pi_pos.le hu_pos.le)
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    by_cases hcase2 : u ≤ 1 / (2 * (J : ℝ))
    · -- Case 2: `1 / (4 * J) < u ≤ 1 / (2 * J)`
      let S2 := Finset.Icc J (J + J / 2)
      have hsub : S2 ⊆ Finset.Icc 1 (2 * J) := by
        intro m hm; simp only [S2, Finset.mem_Icc] at hm ⊢; omega
      have hS2_card : (J : ℝ) / 2 ≤ (S2.card : ℝ) := by
        have hc : J / 2 + 1 ≤ S2.card := by simp only [S2, Nat.card_Icc]; omega
        have h1 : (J : ℝ) / 2 ≤ ((J / 2 + 1 : ℕ) : ℝ) := by
          have : J ≤ 2 * (J / 2 + 1) := by omega
          have : (J : ℝ) ≤ 2 * ((J / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        exact h1.trans (by exact_mod_cast hc)
      have hm_lb : ∀ m ∈ S2, 1 / (32 * u ^ 2) ≤
          ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 := by
        intro m hm
        have hm_mem := Finset.mem_Icc.mp hm
        have hm_ge : (J : ℝ) ≤ m := by exact_mod_cast hm_mem.1
        have hm_le : (m : ℝ) ≤ 3 / 2 * (J : ℝ) := by
          have h1 : m ≤ J + J / 2 := hm_mem.2
          have h2 : 2 * m ≤ 3 * J := by omega
          have h3 : 2 * (m : ℝ) ≤ 3 * (J : ℝ) := by exact_mod_cast h2
          linarith
        have hx1 : Real.pi / 4 ≤ Real.pi * (m : ℝ) * u := by
          have hmu : 1 / 4 ≤ (m : ℝ) * u := by
            calc 1 / 4 = (J : ℝ) * (1 / (4 * (J : ℝ))) := by field_simp [hJpos.ne']
              _ ≤ (m : ℝ) * u := mul_le_mul hm_ge hcase1.le (by positivity) (by positivity)
          nlinarith [Real.pi_pos]
        have hx2 : Real.pi * (m : ℝ) * u ≤ 3 * Real.pi / 4 := by
          have hmu : (m : ℝ) * u ≤ 3 / 4 := by
            calc (m : ℝ) * u ≤ (3 / 2 * (J : ℝ)) * (1 / (2 * (J : ℝ))) :=
                  mul_le_mul hm_le hcase2 hu_pos.le (by positivity)
              _ = 3 / 4 := by field_simp [hJpos.ne']; ring
          nlinarith [Real.pi_pos]
        have hsin_sq : 1 / 2 ≤ (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2 := by
          have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi * (m : ℝ) * u) := by
            rcases le_total (Real.pi * (m : ℝ) * u) (Real.pi / 2) with hx | hx
            · exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], hx⟩ hx1
            · rw [← Real.sin_pi_sub (Real.pi * (m : ℝ) * u)]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
          rw [Real.sin_pi_div_four] at hsin_ge
          have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2 := by
            gcongr
          have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          linarith
        rw [norm_sum_e_range_eq_div m hu_pos hu1, div_pow, sq_abs]
        have hden_sq : (Real.sin (Real.pi * u)) ^ 2 ≤ 16 * u ^ 2 := by
          calc (Real.sin (Real.pi * u)) ^ 2 ≤ (4 * u) ^ 2 := by gcongr
            _ = 16 * u ^ 2 := by ring
        calc 1 / (32 * u ^ 2) = (1 / 2) / (16 * u ^ 2) := by ring
          _ ≤ (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2 / (16 * u ^ 2) := by gcongr
          _ ≤ (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2 / (Real.sin (Real.pi * u)) ^ 2 := by
              gcongr
      have hW_lb : 1 / (128 * (J : ℝ) * u ^ 2) ≤ W_J J u := by
        unfold W_J
        have hsum_lb : ((J : ℝ) / 2) * (1 / (32 * u ^ 2)) ≤
            ∑ m ∈ Finset.Icc 1 (2 * J),
              ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 := by
          calc ((J : ℝ) / 2) * (1 / (32 * u ^ 2))
              ≤ (S2.card : ℝ) * (1 / (32 * u ^ 2)) := by gcongr
            _ = ∑ _ ∈ S2, 1 / (32 * u ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ m ∈ S2, ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 :=
                Finset.sum_le_sum hm_lb
            _ ≤ ∑ m ∈ Finset.Icc 1 (2 * J),
                  ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        calc 1 / (128 * (J : ℝ) * u ^ 2)
            = (1 / (2 * (J : ℝ) ^ 2)) * (((J : ℝ) / 2) * (1 / (32 * u ^ 2))) := by
              field_simp [hJpos.ne', hu_pos.ne']; ring
          _ ≤ (1 / (2 * (J : ℝ) ^ 2)) *
                ∑ m ∈ Finset.Icc 1 (2 * J),
                  ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 := by gcongr
      have hJu : (J : ℝ) ^ 2 * u ^ 2 ≤ 1 / 4 := by
        have h1 : (J : ℝ) * u ≤ 1 / 2 := by
          calc (J : ℝ) * u ≤ (J : ℝ) * (1 / (2 * (J : ℝ))) := by gcongr
            _ = 1 / 2 := by field_simp [hJpos.ne']
        nlinarith [mul_nonneg hJpos.le hu_pos.le]
      calc |G_J J u| ≤ 1 / 2 := hGabs
        _ ≤ 1 / ((J : ℝ) ^ 2 * u ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
        _ = (128 / (J : ℝ)) * (1 / (128 * (J : ℝ) * u ^ 2)) := by
            field_simp [hJpos.ne', hu_pos.ne']
        _ ≤ (128 / (J : ℝ)) * W_J J u := by gcongr
    · -- Case 3: `1 / (2 * J) < u ≤ 1 / 2`
      push Not at hcase2
      have hsin_sum : (J : ℝ) / 2 ≤
          ∑ m ∈ Finset.Icc 1 (2 * J), (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2 := by
        have hcos_id : ∀ m : ℕ,
            (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2 =
              1 / 2 - (1 / 2) * Real.cos (2 * Real.pi * (m : ℝ) * u) := by
          intro m
          have h2 := Real.cos_two_mul' (Real.pi * (m : ℝ) * u)
          have hsc := Real.sin_sq_add_cos_sq (Real.pi * (m : ℝ) * u)
          rw [show 2 * Real.pi * (m : ℝ) * u = 2 * (Real.pi * (m : ℝ) * u) by ring, h2]
          linarith
        simp_rw [hcos_id, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hcard_eq : ((2 * J + 1 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = (J : ℝ) := by
          simp only [Nat.add_sub_cancel]; push_cast; ring
        rw [hcard_eq]
        have hcos_eq : ∑ m ∈ Finset.Icc 1 (2 * J), Real.cos (2 * Real.pi * (m : ℝ) * u) =
            (∑ m ∈ Finset.Ioc 0 (0 + 2 * J), Andrica.Vendor.e (u * (m : ℝ))).re := by
          rw [zero_add, Complex.re_sum, show Finset.Ioc 0 (2 * J) = Finset.Icc 1 (2 * J) by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [e_re]; congr 1; ring
        have hfract : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu_pos.le, by linarith⟩
        have hT90 := norm_sum_e_mul_le_inv_two_mul 0 (2 * J) hu_pos hu1 (by linarith) (by linarith)
        have hcos_bd : ∑ m ∈ Finset.Icc 1 (2 * J), Real.cos (2 * Real.pi * (m : ℝ) * u) ≤ (J : ℝ) := by
          calc ∑ m ∈ Finset.Icc 1 (2 * J), Real.cos (2 * Real.pi * (m : ℝ) * u)
              ≤ |∑ m ∈ Finset.Icc 1 (2 * J), Real.cos (2 * Real.pi * (m : ℝ) * u)| := le_abs_self _
            _ ≤ ‖∑ m ∈ Finset.Ioc 0 (0 + 2 * J), Andrica.Vendor.e (u * (m : ℝ))‖ := by
                rw [hcos_eq]; exact Complex.abs_re_le_norm _
            _ ≤ 1 / (2 * u) := hT90
            _ ≤ (J : ℝ) := by
                rw [div_le_iff₀ (by positivity)]
                have : 1 < 2 * (J : ℝ) * u := by
                  have h1 := mul_lt_mul_of_pos_left hcase2 (by positivity : (0 : ℝ) < 2 * (J : ℝ))
                  calc 1 = (2 * (J : ℝ)) * (1 / (2 * (J : ℝ))) := by field_simp [hJpos.ne']
                    _ < 2 * (J : ℝ) * u := by linarith
                linarith
        linarith
      have hW_lb : 1 / (64 * (J : ℝ) * u ^ 2) ≤ W_J J u := by
        unfold W_J
        have hterm_eq : ∀ m ∈ Finset.Icc 1 (2 * J),
            ‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * u)‖ ^ 2 =
              (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2 / (Real.sin (Real.pi * u)) ^ 2 := by
          intro m _
          rw [norm_sum_e_range_eq_div m hu_pos hu1, div_pow, sq_abs]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div]
        have hden_sq : (Real.sin (Real.pi * u)) ^ 2 ≤ 16 * u ^ 2 := by
          calc (Real.sin (Real.pi * u)) ^ 2 ≤ (4 * u) ^ 2 := by gcongr
            _ = 16 * u ^ 2 := by ring
        have hdiv_lb : ((J : ℝ) / 2) / (16 * u ^ 2) ≤
            (∑ m ∈ Finset.Icc 1 (2 * J), (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2) /
              (Real.sin (Real.pi * u)) ^ 2 := by
          calc ((J : ℝ) / 2) / (16 * u ^ 2)
              ≤ (∑ m ∈ Finset.Icc 1 (2 * J), (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2) /
                  (16 * u ^ 2) := by gcongr
            _ ≤ (∑ m ∈ Finset.Icc 1 (2 * J), (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2) /
                  (Real.sin (Real.pi * u)) ^ 2 := by
                gcongr
        calc 1 / (64 * (J : ℝ) * u ^ 2)
            = (1 / (2 * (J : ℝ) ^ 2)) * (((J : ℝ) / 2) / (16 * u ^ 2)) := by
              field_simp [hJpos.ne', hu_pos.ne']; ring
          _ ≤ (1 / (2 * (J : ℝ) ^ 2)) *
                ((∑ m ∈ Finset.Icc 1 (2 * J), (Real.sin (Real.pi * (m : ℝ) * u)) ^ 2) /
                  (Real.sin (Real.pi * u)) ^ 2) := by gcongr
      have hG_le : |G_J J u| ≤ 2 / ((J : ℝ) ^ 2 * u ^ 2) := by
        by_cases hJu : u ≤ 1 / (J : ℝ)
        · have hJu2 : (J : ℝ) ^ 2 * u ^ 2 ≤ 1 := by
            have : (J : ℝ) * u ≤ 1 := by
              calc (J : ℝ) * u ≤ (J : ℝ) * (1 / (J : ℝ)) := by gcongr
                _ = 1 := by field_simp [hJpos.ne']
            nlinarith [mul_nonneg hJpos.le hu_pos.le]
          calc |G_J J u| ≤ 1 / 2 := hGabs
            _ ≤ 2 := by norm_num
            _ ≤ 2 / ((J : ℝ) ^ 2 * u ^ 2) := by
                rw [le_div_iff₀ (by positivity)]
                linarith
        · push Not at hJu
          have hJu1 : 1 ≤ (J : ℝ) * u := by
            have : 1 = (J : ℝ) * (1 / (J : ℝ)) := by field_simp [hJpos.ne']
            nlinarith
          calc |G_J J u| ≤ 2 / (3 * (J : ℝ) ^ 3 * u ^ 3) := abs_G_J_le_tail hJ hu_pos hu1
            _ ≤ 2 / ((J : ℝ) ^ 2 * u ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [mul_nonneg (sq_nonneg (J : ℝ)) (sq_nonneg u)]
      calc |G_J J u| ≤ 2 / ((J : ℝ) ^ 2 * u ^ 2) := hG_le
        _ = (128 / (J : ℝ)) * (1 / (64 * (J : ℝ) * u ^ 2)) := by
            field_simp [hJpos.ne', hu_pos.ne']; ring
        _ ≤ (128 / (J : ℝ)) * W_J J u := by gcongr

private lemma abs_fract_sub_half_sub_P_J_le {J : ℕ} (hJ : 2 ≤ J) (x : ℝ) :
    |(Int.fract x - 1 / 2) - P_J J x| ≤ (128 / (J : ℝ)) * W_J J x := by
  have hP_eq : P_J J x = P_J J (Int.fract x) := by
    conv_lhs => rw [← Int.floor_add_fract x, add_comm]
    exact P_J_add_int J (Int.fract x) ⌊x⌋
  have hW_eq : W_J J x = W_J J (Int.fract x) := by
    conv_lhs => rw [← Int.floor_add_fract x, add_comm]
    exact W_J_add_int J (Int.fract x) ⌊x⌋
  rw [hP_eq, hW_eq]
  set u := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  rcases le_or_gt u (1 / 2) with hu_le | hu_gt
  · simpa [G_J] using abs_G_J_le_W_J hJ hu0 hu_le
  · set v := 1 - u
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 / 2 := by linarith
    have hsub : (u - 1 / 2) - P_J J u = -G_J J v := by
      have : P_J J u = -P_J J v := by rw [show u = 1 - v by ring, P_J_one_sub]
      simp only [G_J, v, this]; ring
    have hWv : W_J J u = W_J J v := by rw [show u = 1 - v by ring, W_J_one_sub]
    rw [hsub, abs_neg, hWv]
    exact abs_G_J_le_W_J hJ hv0 hv1

/-- **T92.1 (Elementary Finite Jackson–Fejér Sawtooth & Discrepancy Inequality)**:
For every finite index set `S : Finset ℕ`, phase `f : ℕ → ℝ`, and cutoff `J ≥ 2`, the sawtooth sum
`|∑_{d ∈ S} (Int.fract (f d) - 1 / 2)|` is bounded by `200 * (S.card / J)` plus a `1 / h`-weighted
exponential sum of length `2 * J`. -/
theorem abs_sum_fract_sub_half_le_trig_sum (S : Finset ℕ) (f : ℕ → ℝ) {J : ℕ} (hJ : 2 ≤ J) :
    |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
      200 * ((S.card : ℝ) / (J : ℝ)) +
        1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hdecomp : ∑ d ∈ S, (Int.fract (f d) - 1 / 2) =
      ∑ d ∈ S, ((Int.fract (f d) - 1 / 2) - P_J J (f d)) + ∑ d ∈ S, P_J J (f d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have htri : |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
      (128 / (J : ℝ)) * ∑ d ∈ S, W_J J (f d) + |∑ d ∈ S, P_J J (f d)| := by
    rw [hdecomp]
    calc |∑ d ∈ S, ((Int.fract (f d) - 1 / 2) - P_J J (f d)) + ∑ d ∈ S, P_J J (f d)|
        ≤ |∑ d ∈ S, ((Int.fract (f d) - 1 / 2) - P_J J (f d))| + |∑ d ∈ S, P_J J (f d)| :=
            abs_add_le _ _
      _ ≤ ∑ d ∈ S, |(Int.fract (f d) - 1 / 2) - P_J J (f d)| + |∑ d ∈ S, P_J J (f d)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S, ((128 / (J : ℝ)) * W_J J (f d)) + |∑ d ∈ S, P_J J (f d)| := by
            gcongr with d _
            exact abs_fract_sub_half_sub_P_J_le hJ (f d)
      _ = (128 / (J : ℝ)) * ∑ d ∈ S, W_J J (f d) + |∑ d ∈ S, P_J J (f d)| := by
            rw [Finset.mul_sum]
  have hcos_bd : ∀ h : ℕ, |∑ d ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * f d)| ≤
      ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    intro h
    have heq : ∑ d ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * f d) =
        (∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [e_re, mul_assoc]
    rw [heq]
    exact Complex.abs_re_le_norm _
  have hsin_bd : ∀ h : ℕ, |∑ d ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * f d)| ≤
      ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    intro h
    have heq : ∑ d ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * f d) =
        (∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)).im := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [e_im, mul_assoc]
    rw [heq]
    exact Complex.abs_im_le_norm _
  have hW_bd : (128 / (J : ℝ)) * ∑ d ∈ S, W_J J (f d) ≤
      160 * ((S.card : ℝ) / (J : ℝ)) +
        1024 * ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    have hW_expand : ∑ d ∈ S, W_J J (f d) =
        (S.card : ℝ) * c_J J +
          ∑ h ∈ Finset.Icc 1 (2 * J),
            b_J J h * ∑ d ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * f d) := by
      simp_rw [W_J_eq_sum]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => by rw [Finset.mul_sum]
    rw [hW_expand, mul_add]
    have hc_le : (128 / (J : ℝ)) * ((S.card : ℝ) * c_J J) ≤ 160 * ((S.card : ℝ) / (J : ℝ)) := by
      calc (128 / (J : ℝ)) * ((S.card : ℝ) * c_J J)
          ≤ (128 / (J : ℝ)) * ((S.card : ℝ) * (5 / 4)) := by
            gcongr; exact (c_J_bounds hJ).2
        _ = 160 * ((S.card : ℝ) / (J : ℝ)) := by ring
    have hsum_le : (128 / (J : ℝ)) * ∑ h ∈ Finset.Icc 1 (2 * J),
          b_J J h * ∑ d ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * f d) ≤
        1024 * ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      have hh1 : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
      have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
      have hinvJ : 1 / (J : ℝ) ≤ 2 / (h : ℝ) := by
        rw [div_le_div_iff₀ hJpos hh1]; linarith
      have hterm := (b_J_bounds hJ h)
      calc (128 / (J : ℝ)) * (b_J J h * ∑ d ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * f d))
          ≤ |(128 / (J : ℝ)) * (b_J J h * ∑ d ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * f d))| :=
            le_abs_self _
        _ = ((128 / (J : ℝ)) * b_J J h) * |∑ d ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * f d)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hterm.1]; ring
        _ ≤ ((128 * (2 / (h : ℝ))) * 4) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
            have h128 : 128 / (J : ℝ) ≤ 128 * (2 / (h : ℝ)) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_left hinvJ (by norm_num)
            exact mul_le_mul (mul_le_mul h128 hterm.2 hterm.1 (by positivity))
              (hcos_bd h) (abs_nonneg _) (by positivity)
        _ = 1024 * ((1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖) := by ring
    exact add_le_add hc_le hsum_le
  have hP_bd : |∑ d ∈ S, P_J J (f d)| ≤
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    have hP_expand : ∑ d ∈ S, P_J J (f d) =
        -∑ h ∈ Finset.Icc 1 (2 * J),
          (a_J J h / (2 * Real.pi * (h : ℝ))) * ∑ d ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * f d) := by
      unfold P_J
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hP_expand, abs_neg]
    calc |∑ h ∈ Finset.Icc 1 (2 * J),
          (a_J J h / (2 * Real.pi * (h : ℝ))) * ∑ d ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * f d)|
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
            |(a_J J h / (2 * Real.pi * (h : ℝ))) *
              ∑ d ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * f d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh1 : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
          have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          have ha : a_J J h / (2 * Real.pi * (h : ℝ)) ≤ 1 / (h : ℝ) := by
            calc a_J J h / (2 * Real.pi * (h : ℝ))
                ≤ 2 / (2 * Real.pi * (h : ℝ)) := by
                  gcongr; exact a_J_le_two hJ h
              _ = 1 / (Real.pi * (h : ℝ)) := by ring
              _ ≤ 1 / (1 * (h : ℝ)) := by gcongr
              _ = 1 / (h : ℝ) := by ring
          rw [abs_mul, abs_of_nonneg (div_nonneg (a_J_nonneg J h) (by positivity [Real.pi_pos]))]
          exact mul_le_mul ha (hsin_bd h) (abs_nonneg _) (by positivity)
  have hS_nonneg : 0 ≤ (S.card : ℝ) / (J : ℝ) := by positivity
  have hE_nonneg : 0 ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)
  linarith

/-- **T92.2 (Nonnegative-Weighted Jackson–Fejér Sawtooth Discrepancy Inequality)**:
For every finite index set `S : Finset ℕ`, nonnegative weight `w : ℕ → ℝ` (`∀ d ∈ S, 0 ≤ w d`),
phase `f : ℕ → ℝ`, and cutoff `J ≥ 2`, `|∑_{d ∈ S} w d * (Int.fract (f d) - 1 / 2)|` is bounded by
`200 * ((∑_{d ∈ S} w d) / J) + 1200 * ∑_{h=1}^{2J} (1 / h) * ‖∑_{d ∈ S} (w d : ℂ) * e (h * f d)‖`. -/
theorem abs_sum_mul_fract_sub_half_le_trig_sum (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ S, 0 ≤ w d) (f : ℕ → ℝ) {J : ℕ} (hJ : 2 ≤ J) :
    |∑ d ∈ S, w d * (Int.fract (f d) - 1 / 2)| ≤
      200 * ((∑ d ∈ S, w d) / (J : ℝ)) +
        1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hw_sum_nn : 0 ≤ ∑ d ∈ S, w d := Finset.sum_nonneg hw
  have hdecomp : ∑ d ∈ S, w d * (Int.fract (f d) - 1 / 2) =
      ∑ d ∈ S, w d * ((Int.fract (f d) - 1 / 2) - P_J J (f d)) +
        ∑ d ∈ S, w d * P_J J (f d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have htri : |∑ d ∈ S, w d * (Int.fract (f d) - 1 / 2)| ≤
      (128 / (J : ℝ)) * ∑ d ∈ S, w d * W_J J (f d) + |∑ d ∈ S, w d * P_J J (f d)| := by
    rw [hdecomp]
    calc |∑ d ∈ S, w d * ((Int.fract (f d) - 1 / 2) - P_J J (f d)) + ∑ d ∈ S, w d * P_J J (f d)|
        ≤ |∑ d ∈ S, w d * ((Int.fract (f d) - 1 / 2) - P_J J (f d))| +
            |∑ d ∈ S, w d * P_J J (f d)| := abs_add_le _ _
      _ ≤ ∑ d ∈ S, |w d * ((Int.fract (f d) - 1 / 2) - P_J J (f d))| +
            |∑ d ∈ S, w d * P_J J (f d)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S, (w d * ((128 / (J : ℝ)) * W_J J (f d))) +
            |∑ d ∈ S, w d * P_J J (f d)| := by
            gcongr with d hd
            rw [abs_mul, abs_of_nonneg (hw d hd)]
            exact mul_le_mul_of_nonneg_left (abs_fract_sub_half_sub_P_J_le hJ (f d)) (hw d hd)
      _ = (128 / (J : ℝ)) * ∑ d ∈ S, w d * W_J J (f d) + |∑ d ∈ S, w d * P_J J (f d)| := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun d _ => by ring
  have hcos_bd : ∀ h : ℕ, |∑ d ∈ S, w d * Real.cos (2 * Real.pi * (h : ℝ) * f d)| ≤
      ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    intro h
    have heq : ∑ d ∈ S, w d * Real.cos (2 * Real.pi * (h : ℝ) * f d) =
        (∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, e_re, mul_assoc]
    rw [heq]
    exact Complex.abs_re_le_norm _
  have hsin_bd : ∀ h : ℕ, |∑ d ∈ S, w d * Real.sin (2 * Real.pi * (h : ℝ) * f d)| ≤
      ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    intro h
    have heq : ∑ d ∈ S, w d * Real.sin (2 * Real.pi * (h : ℝ) * f d) =
        (∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)).im := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, e_im, mul_assoc]
    rw [heq]
    exact Complex.abs_im_le_norm _
  have hW_bd : (128 / (J : ℝ)) * ∑ d ∈ S, w d * W_J J (f d) ≤
      160 * ((∑ d ∈ S, w d) / (J : ℝ)) +
        1024 * ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    have hW_expand : ∑ d ∈ S, w d * W_J J (f d) =
        (∑ d ∈ S, w d) * c_J J +
          ∑ h ∈ Finset.Icc 1 (2 * J),
            b_J J h * ∑ d ∈ S, w d * Real.cos (2 * Real.pi * (h : ℝ) * f d) := by
      have h1 : ∀ d ∈ S, w d * W_J J (f d) =
          w d * c_J J + ∑ h ∈ Finset.Icc 1 (2 * J),
            b_J J h * (w d * Real.cos (2 * Real.pi * (h : ℝ) * f d)) := by
        intro d _
        rw [W_J_eq_sum, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => by rw [Finset.mul_sum]
    rw [hW_expand, mul_add]
    have hc_le : (128 / (J : ℝ)) * ((∑ d ∈ S, w d) * c_J J) ≤
        160 * ((∑ d ∈ S, w d) / (J : ℝ)) := by
      calc (128 / (J : ℝ)) * ((∑ d ∈ S, w d) * c_J J)
          ≤ (128 / (J : ℝ)) * ((∑ d ∈ S, w d) * (5 / 4)) := by
            gcongr; exact (c_J_bounds hJ).2
        _ = 160 * ((∑ d ∈ S, w d) / (J : ℝ)) := by ring
    have hsum_le : (128 / (J : ℝ)) * ∑ h ∈ Finset.Icc 1 (2 * J),
          b_J J h * ∑ d ∈ S, w d * Real.cos (2 * Real.pi * (h : ℝ) * f d) ≤
        1024 * ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      have hh1 : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
      have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
      have hinvJ : 1 / (J : ℝ) ≤ 2 / (h : ℝ) := by
        rw [div_le_div_iff₀ hJpos hh1]; linarith
      have hterm := (b_J_bounds hJ h)
      calc (128 / (J : ℝ)) * (b_J J h * ∑ d ∈ S, w d * Real.cos (2 * Real.pi * (h : ℝ) * f d))
          ≤ |(128 / (J : ℝ)) * (b_J J h * ∑ d ∈ S, w d * Real.cos (2 * Real.pi * (h : ℝ) * f d))| :=
            le_abs_self _
        _ = ((128 / (J : ℝ)) * b_J J h) *
              |∑ d ∈ S, w d * Real.cos (2 * Real.pi * (h : ℝ) * f d)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hterm.1]; ring
        _ ≤ ((128 * (2 / (h : ℝ))) * 4) *
              ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
            have h128 : 128 / (J : ℝ) ≤ 128 * (2 / (h : ℝ)) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_left hinvJ (by norm_num)
            exact mul_le_mul (mul_le_mul h128 hterm.2 hterm.1 (by positivity))
              (hcos_bd h) (abs_nonneg _) (by positivity)
        _ = 1024 * ((1 / (h : ℝ)) *
              ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖) := by ring
    exact add_le_add hc_le hsum_le
  have hP_bd : |∑ d ∈ S, w d * P_J J (f d)| ≤
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
    have hP_expand : ∑ d ∈ S, w d * P_J J (f d) =
        -∑ h ∈ Finset.Icc 1 (2 * J),
          (a_J J h / (2 * Real.pi * (h : ℝ))) *
            ∑ d ∈ S, w d * Real.sin (2 * Real.pi * (h : ℝ) * f d) := by
      have h1 : ∀ d ∈ S, w d * P_J J (f d) =
          -∑ h ∈ Finset.Icc 1 (2 * J),
            (a_J J h / (2 * Real.pi * (h : ℝ))) *
              (w d * Real.sin (2 * Real.pi * (h : ℝ) * f d)) := by
        intro d _
        unfold P_J
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => by rw [Finset.mul_sum]
    rw [hP_expand, abs_neg]
    calc |∑ h ∈ Finset.Icc 1 (2 * J),
          (a_J J h / (2 * Real.pi * (h : ℝ))) *
            ∑ d ∈ S, w d * Real.sin (2 * Real.pi * (h : ℝ) * f d)|
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
            |(a_J J h / (2 * Real.pi * (h : ℝ))) *
              ∑ d ∈ S, w d * Real.sin (2 * Real.pi * (h : ℝ) * f d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh1 : (0 : ℝ) < h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
          have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          have ha : a_J J h / (2 * Real.pi * (h : ℝ)) ≤ 1 / (h : ℝ) := by
            calc a_J J h / (2 * Real.pi * (h : ℝ))
                ≤ 2 / (2 * Real.pi * (h : ℝ)) := by
                  gcongr; exact a_J_le_two hJ h
              _ = 1 / (Real.pi * (h : ℝ)) := by ring
              _ ≤ 1 / (1 * (h : ℝ)) := by gcongr
              _ = 1 / (h : ℝ) := by ring
          rw [abs_mul, abs_of_nonneg (div_nonneg (a_J_nonneg J h) (by positivity [Real.pi_pos]))]
          exact mul_le_mul ha (hsin_bd h) (abs_nonneg _) (by positivity)
  have hS_nonneg : 0 ≤ (∑ d ∈ S, w d) / (J : ℝ) := by positivity
  have hE_nonneg : 0 ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) * ‖∑ d ∈ S, (w d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f d)‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)
  linarith

end Andrica
