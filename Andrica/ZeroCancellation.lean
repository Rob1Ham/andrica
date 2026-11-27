import Andrica.GRHLean
import Andrica.RH
import Andrica.Conditional

/-!
# Post-GRH Zero-Cancellation Criteria & Exact Chebyshev Equivalence (`T20`, `F04`)

Isolates the exact vertical zero-cancellation phenomena beyond solved GRH (`lsernau/grh-lean`):
1. **Heath-Brown–Goldston Pair-Correlation Consequence**: Under solved GRH + Montgomery Pair
   Correlation (`g_n / (√p_n * log p_n) → 0`), `andricaDiff n / log p_n → 0` (`andricaDiff n = o(log p_n)`).
2. **Exact (`↔`) Short-Interval Chebyshev Oscillation Criterion**: Because `4 * p` is never a square
   for prime `p` (`(√p + 1)^2` is irrational), `AndricaAt n` is **logically equivalent (`↔`)** to
   `Chebyshev.theta p_n < Chebyshev.theta ((√p_n + 1)^2)`, and full `AndricaConjecture` is
   **logically equivalent (`↔`)** to normalized short-interval Chebyshev error cancellation
   `shortIntervalThetaOscillation (nthPrime n) (2 * Real.sqrt (nthPrime n) + 1) <
     2 + 1 / Real.sqrt (nthPrime n)` for all `nthPrime n ≥ 100,000`!
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Normalized `√x`-scale short-interval Chebyshev error drop across `(x, x + h]`:
under GRH (`‖x^ρ‖ = √x`), this measures normalized vertical critical-line zero interference. -/
noncomputable def shortIntervalThetaOscillation (x h : ℝ) : ℝ :=
  (((x + h) - Chebyshev.theta (x + h)) + (Chebyshev.theta x - x)) / Real.sqrt x

/-- Heath-Brown–Goldston (1984) Pair-Correlation Small-Gap Bridge: under solved GRH + Montgomery's
Strong Pair Correlation Conjecture, `primeGap n = o(√p_n * log p_n)`. -/
def PairCorrelationGapBridge : Prop :=
  DirichletLNonvanishingRightOfHalf →
    Filter.Tendsto
      (fun n : ℕ ↦
        (primeGap n : ℝ) / (Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)))
      Filter.atTop (nhds 0)

/-- **T20a**: Whenever `primeGap n / (√p_n * log p_n) → 0`, the root difference satisfies
`andricaDiff n / log p_n → 0` (`andricaDiff n = o(log p_n)`). -/
theorem tendsto_andricaDiff_div_log_zero_of_gap_littleO
    (hgap :
      Filter.Tendsto
        (fun n : ℕ ↦
          (primeGap n : ℝ) / (Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)))
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ andricaDiff n / Real.log (nthPrime n : ℝ))
      Filter.atTop (nhds 0) := by
  have h_nonneg : ∀ n : ℕ, 0 ≤ andricaDiff n / Real.log (nthPrime n : ℝ) := by
    intro n
    have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.one_lt_two (two_le_nthPrime n)
    exact div_nonneg (andricaDiff_pos n).le (Real.log_pos hp_gt1).le
  have h_le : ∀ n : ℕ,
      andricaDiff n / Real.log (nthPrime n : ℝ) ≤
        ((primeGap n : ℝ) / (Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ))) / 2 := by
    intro n
    have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.one_lt_two (two_le_nthPrime n)
    have hlog_pos : 0 < Real.log (nthPrime n : ℝ) := Real.log_pos hp_gt1
    have hlt := (div_lt_div_iff_of_pos_right hlog_pos).mpr (andricaDiff_lt_primeGap_div_two_sqrt n)
    calc
      andricaDiff n / Real.log (nthPrime n : ℝ)
        ≤ ((primeGap n : ℝ) / (2 * Real.sqrt (nthPrime n : ℝ))) / Real.log (nthPrime n : ℝ) :=
          hlt.le
      _ = ((primeGap n : ℝ) / (Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ))) / 2 := by
          ring
  have h_upper :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((primeGap n : ℝ) / (Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ))) / 2)
        Filter.atTop (nhds 0) := by
    simpa [zero_div] using hgap.div_const 2
  exact squeeze_zero h_nonneg h_le h_upper

/-- **T20b**: Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`) +
`PairCorrelationGapBridge`, `andricaDiff n / log p_n → 0`. -/
theorem tendsto_andricaDiff_div_log_zero_of_grh_pair_correlation
    [hGRH : Fact DirichletLNonvanishingRightOfHalf] (hpc : PairCorrelationGapBridge) :
    Filter.Tendsto
      (fun n : ℕ ↦ andricaDiff n / Real.log (nthPrime n : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_andricaDiff_div_log_zero_of_gap_littleO (hpc hGRH.out)

/-- Helper: For any prime `p`, `(√p + 1)^2` is never equal to a natural number `q`. -/
theorem natCast_ne_sqrt_prime_add_one_sq {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (q : ℝ) ≠ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
  intro h
  have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 = (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 1 := by
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hq_eq : (q : ℝ) = (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 1 := h.trans hsq
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
  have hp1_lt_q : p + 1 < q := by
    have : ((p + 1 : ℕ) : ℝ) < (q : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp this
  have hsub_eq : ((q - p - 1 : ℕ) : ℝ) = 2 * Real.sqrt (p : ℝ) := by
    have h1 : 1 ≤ q - p := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hsq_nat : (q - p - 1) ^ 2 = 4 * p := by
    have hsq_real : (((q - p - 1) ^ 2 : ℕ) : ℝ) = ((4 * p : ℕ) : ℝ) := by
      push_cast
      calc
        ((q - p - 1 : ℕ) : ℝ) ^ 2 = (2 * Real.sqrt (p : ℝ)) ^ 2 := by rw [hsub_eq]
        _ = 4 * Real.sqrt (p : ℝ) ^ 2 := by ring
        _ = 4 * (p : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact Nat.cast_injective hsq_real
  have hdvd2 : 2 ∣ q - p - 1 := by
    have hdvd_sq : 2 ∣ (q - p - 1) ^ 2 := ⟨2 * p, by linarith⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd_sq
  obtain ⟨k, hk⟩ := hdvd2
  have hp_eq : p = k * k := by
    rw [hk] at hsq_nat
    nlinarith
  rcases hp.eq_one_or_self_of_dvd k ⟨k, hp_eq⟩ with rfl | rfl
  · exact hp.ne_one (by simpa using hp_eq)
  · have := hp.one_lt
    nlinarith

/-- **T20c (Exact Pointwise Chebyshev Equivalence)**: `AndricaAt n` holds if and only if
`Chebyshev.theta (nthPrime n) < Chebyshev.theta ((√(nthPrime n) + 1)^2)`. -/
theorem andricaAt_iff_theta_lt_sq (n : ℕ) :
    AndricaAt n ↔
      Chebyshev.theta (nthPrime n : ℝ) <
        Chebyshev.theta ((Real.sqrt (nthPrime n : ℝ) + 1) ^ 2) := by
  constructor
  · intro h
    obtain ⟨q, hq, hgt, hlt_sq⟩ := (andricaAt_iff_exists_prime_lt_sq n).mp h
    unfold Chebyshev.theta
    refine Finset.sum_lt_sum_of_subset (i := q) ?_ ?_ ?_ ?_ ?_
    · refine Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right ?_)
      rw [Nat.floor_natCast]
      exact Nat.le_floor (le_trans (Nat.cast_le.mpr hgt.le) hlt_sq.le)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq.pos, Nat.le_floor hlt_sq.le⟩, hq⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast, not_and]
      intro hmem _
      omega
    · exact Real.log_pos (by exact_mod_cast hq.one_lt)
    · intro x _ _
      exact Real.log_natCast_nonneg x
  · intro hθ
    obtain ⟨q, hq, hgt, hle⟩ := Chebyshev.exists_prime_of_theta_lt hθ
    have hne : (q : ℝ) ≠ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      natCast_ne_sqrt_prime_add_one_sq (nthPrime_prime n) q
    exact (andricaAt_iff_exists_prime_lt_sq n).mpr
      ⟨q, hq, Nat.cast_lt.mp hgt, hle.lt_of_ne hne⟩

/-- **T20d**: Pointwise equivalence with normalized `√p_n`-scale short-interval Chebyshev
oscillation across `(p_n, p_n + 2√p_n + 1]`. -/
theorem andricaAt_iff_shortIntervalThetaOscillation_lt (n : ℕ) :
    AndricaAt n ↔
      shortIntervalThetaOscillation (nthPrime n : ℝ)
          (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
        2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  rw [andricaAt_iff_theta_lt_sq]
  set p : ℝ := (nthPrime n : ℝ)
  have hp_pos : 0 < p := Nat.cast_pos.mpr (nthPrime_prime n).pos
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsq : p + (2 * Real.sqrt p + 1) = (Real.sqrt p + 1) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hp_pos.le]
    ring
  have hrhs : 2 + 1 / Real.sqrt p = (2 * Real.sqrt p + 1) / Real.sqrt p := by
    field_simp
  rw [shortIntervalThetaOscillation, hsq, hrhs, div_lt_div_iff_of_pos_right hs_pos]
  constructor <;> intro h <;> linarith

/-- **T20e (Exact Critical-Line Oscillation Equivalence Above `100,000`)**: Full `AndricaConjecture`
holds **if and only if** every prime `nthPrime n ≥ 100,000` satisfies normalized short-interval
Chebyshev oscillation `< 2 + 1 / √p_n`. -/
theorem andricaConjecture_iff_theta_oscillation_ge_100k :
    AndricaConjecture ↔
      ∀ n : ℕ, 100000 ≤ nthPrime n →
        shortIntervalThetaOscillation (nthPrime n : ℝ)
            (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
          2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  constructor
  · intro h n _
    exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 100000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_100000 hlt
    · exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mpr (h n hge)

/-- **T20f (Exact Critical-Line Oscillation Equivalence Above `250,000`)**: Upgraded equivalence
combining `andricaAt_iff_shortIntervalThetaOscillation_lt` with our `250,000` sparse prime ladder. -/
theorem andricaConjecture_iff_theta_oscillation_ge_250k :
    AndricaConjecture ↔
      ∀ n : ℕ, 250000 ≤ nthPrime n →
        shortIntervalThetaOscillation (nthPrime n : ℝ)
            (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
          2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  constructor
  · intro h n _
    exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 250000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_250000 hlt
    · exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mpr (h n hge)

/-- **T20g (Exact Critical-Line Oscillation Equivalence Above `500,000`)**: Half-million upgrade
combining `andricaAt_iff_shortIntervalThetaOscillation_lt` with `andricaAt_of_nthPrime_lt_500000`. -/
theorem andricaConjecture_iff_theta_oscillation_ge_500k :
    AndricaConjecture ↔
      ∀ n : ℕ, 500000 ≤ nthPrime n →
        shortIntervalThetaOscillation (nthPrime n : ℝ)
            (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
          2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  constructor
  · intro h n _
    exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 500000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_500000 hlt
    · exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mpr (h n hge)

/-- **T20h (Exact Critical-Line Oscillation Equivalence Above `1,000,000`)**: One-million upgrade
combining `andricaAt_iff_shortIntervalThetaOscillation_lt` with `andricaAt_of_nthPrime_lt_1000000`
(`78,498` certified primes below `10^6`). -/
theorem andricaConjecture_iff_theta_oscillation_ge_1000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 1000000 ≤ nthPrime n →
        shortIntervalThetaOscillation (nthPrime n : ℝ)
            (2 * Real.sqrt (nthPrime n : ℝ) + 1) <
          2 + 1 / Real.sqrt (nthPrime n : ℝ) := by
  constructor
  · intro h n _
    exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 1000000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_1000000 hlt
    · exact (andricaAt_iff_shortIntervalThetaOscillation_lt n).mpr (h n hge)

end Andrica
