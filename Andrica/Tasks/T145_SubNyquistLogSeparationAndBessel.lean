import Andrica.AllScaleSawtoothAndDisjointCofactors

/-!
# Task `T145` — Sub-Nyquist Exact Log-Separation & Disjoint-Window Bessel Inequality

Isolated Neon proof task (`Andrica/Tasks/T145_SubNyquistLogSeparationAndBessel.lean`).
Read `research/mathlib_kb/INDEX.md`, `research/mathlib_kb/04_discovered_patterns.md`, and
`Andrica/AllScaleSawtoothAndDisjointCofactors.lean` (`cofactor_upper_div_le_lower_div_below_div_span`,
`cofactor_windows_pairwise_disjoint_below_div_span`) first!

Formalizes the exact spectral dual of `T127` (`explaining why sub-Nyquist log-space Fejér MVT has 0.00e+00
off-diagonal correlation across u ≤ p_n / H`) and the exact disjoint-window Bessel / Cauchy–Schwarz inequality:
1. `mul_counterexampleUpper_add_span_le_of_le_div_span`:
   For all `1 ≤ u₁ < u₂ ≤ nthPrime n / andricaSpan n`, `counterexampleUpper n * u₁ + andricaSpan n ≤ nthPrime n * u₂`.
2. `log_div_gt_log_counterexampleUpper_div_of_le_div_span`:
   Strict logarithmic frequency separation `Real.log (U_n / p_n) < Real.log (u₂ / u₁)` for all `1 ≤ u₁ < u₂ ≤ p_n / H`.
3. `sum_mul_disjoint_cofactor_window_sq_le_bessel`:
   Exact disjoint-window Bessel inequality `(∑ u, a u * ∑ v ∈ J_u, b v)^2 ≤ (∑ u, a u^2 * |J_u|) * (∑ u, ∑ v ∈ J_u, b v^2)`.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T145.1 (Strict Cross-Multiplication Margin Below `⌊p_n / H⌋`)**:
For all `1 ≤ u₁ < u₂ ≤ nthPrime n / andricaSpan n`, `counterexampleUpper n * u₁ + andricaSpan n ≤ nthPrime n * u₂`. -/
theorem mul_counterexampleUpper_add_span_le_of_le_div_span {n u₁ u₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hlt : u₁ < u₂) (hu₂ : u₂ ≤ nthPrime n / andricaSpan n) :
    counterexampleUpper n * u₁ + andricaSpan n ≤ nthPrime n * u₂ := by
  set p := nthPrime n
  set H := andricaSpan n
  set U := counterexampleUpper n
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hu2H_le_p : u₂ * H ≤ p :=
    (Nat.mul_le_mul_right H hu₂).trans (Nat.div_mul_le_self p H)
  have h1 : U * u₁ + H = p * u₁ + (u₁ + 1) * H := by
    rw [hU_eq]
    ring
  have h2 : (u₁ + 1) * H ≤ u₂ * H := Nat.mul_le_mul_right H hlt
  have h3 : p * u₁ + p ≤ p * u₂ := by
    calc p * u₁ + p = p * (u₁ + 1) := by ring
      _ ≤ p * u₂ := Nat.mul_le_mul_left p hlt
  have _ : 1 ≤ u₁ := hu₁
  omega

/-- **T145.2 (Sub-Nyquist Exact Logarithmic Frequency Separation)**:
Every distinct pair `1 ≤ u₁ < u₂ ≤ nthPrime n / andricaSpan n` has logarithmic spacing `log(u₂ / u₁)`
strictly exceeding the short-interval log-width `log(counterexampleUpper n / nthPrime n)`. -/
theorem log_div_gt_log_counterexampleUpper_div_of_le_div_span {n u₁ u₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hlt : u₁ < u₂) (hu₂ : u₂ ≤ nthPrime n / andricaSpan n) :
    Real.log ((counterexampleUpper n : ℝ) / (nthPrime n : ℝ)) <
      Real.log ((u₂ : ℝ) / (u₁ : ℝ)) := by
  have hmul_le : counterexampleUpper n * u₁ + andricaSpan n ≤ nthPrime n * u₂ :=
    mul_counterexampleUpper_add_span_le_of_le_div_span hu₁ hlt hu₂
  have hH_pos : 1 ≤ andricaSpan n := by
    unfold andricaSpan
    omega
  have hmul_lt : counterexampleUpper n * u₁ < nthPrime n * u₂ := by omega
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by
    exact_mod_cast (by linarith [two_le_nthPrime n] : 0 < nthPrime n)
  have hu₁_pos : (0 : ℝ) < (u₁ : ℝ) := by exact_mod_cast (by omega : 0 < u₁)
  have hU_pos : (0 : ℝ) < (counterexampleUpper n : ℝ) := by
    have hU_ge : 1 ≤ counterexampleUpper n := by
      rw [counterexampleUpper_eq]
      omega
    exact_mod_cast (by omega : 0 < counterexampleUpper n)
  have hmul_lt_R : (counterexampleUpper n : ℝ) * (u₁ : ℝ) < (u₂ : ℝ) * (nthPrime n : ℝ) := by
    have : (counterexampleUpper n : ℝ) * (u₁ : ℝ) < (nthPrime n : ℝ) * (u₂ : ℝ) := by
      exact_mod_cast hmul_lt
    linarith
  have hdiv_lt : (counterexampleUpper n : ℝ) / (nthPrime n : ℝ) < (u₂ : ℝ) / (u₁ : ℝ) :=
    (div_lt_div_iff₀ hp_pos hu₁_pos).mpr hmul_lt_R
  exact Real.log_lt_log (div_pos hU_pos hp_pos) hdiv_lt

/-- **T145.3 (Exact Disjoint-Window Bessel / Cauchy–Schwarz Inequality)**:
Bounds any bilinear cofactor-window sum below `⌊p_n / H⌋` by the weighted `L^2` norm of `a` times
the disjoint `L^2` norm of `b`. -/
theorem sum_mul_disjoint_cofactor_window_sq_le_bessel (n : ℕ) (a b : ℕ → ℝ) :
    (∑ u ∈ Finset.Icc 1 (nthPrime n / andricaSpan n),
        a u * ∑ v ∈ Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u), b v) ^ 2 ≤
      (∑ u ∈ Finset.Icc 1 (nthPrime n / andricaSpan n),
        (a u) ^ 2 * ((counterexampleUpper n / u - nthPrime n / u : ℕ) : ℝ)) *
      (∑ u ∈ Finset.Icc 1 (nthPrime n / andricaSpan n),
        ∑ v ∈ Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u), (b v) ^ 2) := by
  let S : Finset ℕ := Finset.Icc 1 (nthPrime n / andricaSpan n)
  let J : ℕ → Finset ℕ := fun u ↦ Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)
  have hlhs :
      (∑ u ∈ S, a u * ∑ v ∈ J u, b v) =
        ∑ x ∈ S.sigma J, a x.1 * b x.2 := by
    calc (∑ u ∈ S, a u * ∑ v ∈ J u, b v)
        = ∑ u ∈ S, ∑ v ∈ J u, a u * b v := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
      _ = ∑ x ∈ S.sigma J, a x.1 * b x.2 :=
          Finset.sum_sigma' S J (fun u v ↦ a u * b v)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S.sigma J) (fun x ↦ a x.1) (fun x ↦ b x.2)
  have ha_eq :
      (∑ x ∈ S.sigma J, (a x.1) ^ 2) =
        ∑ u ∈ S, (a u) ^ 2 * ((counterexampleUpper n / u - nthPrime n / u : ℕ) : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [J]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.card_Ioc]
  have hb_eq :
      (∑ x ∈ S.sigma J, (b x.2) ^ 2) = ∑ u ∈ S, ∑ v ∈ J u, (b v) ^ 2 :=
    Finset.sum_sigma S J (fun x ↦ (b x.2) ^ 2)
  rw [← hlhs, ha_eq, hb_eq] at hcs
  exact hcs

end Andrica
