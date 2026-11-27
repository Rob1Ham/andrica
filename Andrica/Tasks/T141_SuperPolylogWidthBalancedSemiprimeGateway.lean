import Andrica.ArbitraryRatioSemiprimeSieve
import Andrica.DisjointWindowBalancedSemiprimeReduction

/-!
# Task `T141` — `O_K(H log log p_n / log² p_n)` Polylog-Collar Cardinality & Super-Polylog-Width Semiprime Gateway (`3U''`)

Isolated Neon proof task (`Andrica/Tasks/T141_SuperPolylogWidthBalancedSemiprimeGateway.lean`).
Read `research/mathlib_kb/INDEX.md`, `research/mathlib_kb/04_discovered_patterns.md`,
`Andrica/ArbitraryRatioSemiprimeSieve.lean` (`exists_polylog_ratio_semiprime_log_sum_le`),
`Andrica/DisjointWindowBalancedSemiprimeReduction.lean` (`max_pred_div_eq_div_of_le_div_span`,
`exists_overlapping_octave_semiprime_card_le_div_log_sq`), and
`Andrica/BalancedSemiprimeRoughnessPartition.lean` (`card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced`) first!

Eliminates **100% of `O(1)`-width and `O((log p_n)^K)`-width cofactor windows** from balanced semiprimes
for **every** `K : ℕ`:
1. `polylog_collar_cofactor_window_width_ge`:
   Whenever `7 ≤ nthPrime n`, `1 ≤ q₁`, and `q₁ ≤ polylogBalancedCutoff K n`, the cofactor window
   `Ioc (p_n / q₁) (U_n / q₁)` has width `≥ (log p_n)^K - 1` (`diverging faster than any power of log p_n`).
2. `exists_polylog_collar_semiprime_card_le`:
   Upgrades `T130.2` (`exists_polylog_ratio_semiprime_log_sum_le`) from a `log`-sum bound to an
   `O_K(H * log(log p_n) / (log p_n)^2) = o(H / log p_n)` **cardinality** bound across the entire
   poly-logarithmic top collar `q₁ ∈ (polylogBalancedCutoff K n, ⌊√U_n⌋]`.
3. `exists_superPolylog_width_balanced_semiprime_gateway`:
   **Endgame Gateway `3U''`**: For any `K : ℕ` (`1 ≤ K`), saving `ε * H / log p_n` below `card(I_n^{210})`
   on unbalanced composites plus **only** super-polylog-width (`≥ (log p_n)^K - 1`) disjoint cofactor
   windows `q₁ ∈ [d n, polylogBalancedCutoff K n]` implies `∀ᶠ n in atTop, AndricaAt n` (`100%` GRH-free).

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Upper prime-factor cutoff `⌊⌊√U_n⌋ / (log p_n)^K⌋₊` below which every cofactor window has width `≥ (log p_n)^K - 1`. -/
noncomputable def polylogBalancedCutoff (K n : ℕ) : ℕ :=
  Nat.floor ((Nat.sqrt (counterexampleUpper n) : ℝ) / (Real.log (nthPrime n : ℝ)) ^ K)

/-- **T141.1 (Super-Polylogarithmic Cofactor Window Width Below `polylogBalancedCutoff K n`)**:
For every `7 ≤ nthPrime n` and `1 ≤ q₁ ≤ polylogBalancedCutoff K n`, the cofactor window
`Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)` has width at least `(Real.log (nthPrime n)) ^ K - 1`. -/
theorem polylog_collar_cofactor_window_width_ge {K n q₁ : ℕ}
    (hp7 : 7 ≤ nthPrime n) (hq1 : 1 ≤ q₁) (hle : q₁ ≤ polylogBalancedCutoff K n) :
    (Real.log (nthPrime n : ℝ)) ^ K - 1 ≤
      ((counterexampleUpper n / q₁ - nthPrime n / q₁ : ℕ) : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hU_eq : U = p + H := by
    dsimp only [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hdiv_le : p / q₁ ≤ U / q₁ := Nat.div_le_div_right hp_le_U
  have hsub_cast :
      ((U / q₁ - p / q₁ : ℕ) : ℝ) = ((U / q₁ : ℕ) : ℝ) - ((p / q₁ : ℕ) : ℝ) :=
    Nat.cast_sub hdiv_le
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1
  have hU_lt : (U : ℝ) < (((U / q₁ : ℕ) : ℝ) + 1) * (q₁ : ℝ) := by
    have hnat : U < q₁ * (U / q₁ + 1) := Nat.lt_mul_div_succ U hq1
    have hR : (U : ℝ) < (q₁ : ℝ) * (((U / q₁ : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith only [hR]
  have hp_ge : ((p / q₁ : ℕ) : ℝ) * (q₁ : ℝ) ≤ (p : ℝ) := by
    have hnat : (p / q₁) * q₁ ≤ p := Nat.div_mul_le_self p q₁
    exact_mod_cast hnat
  have hH_lt : (H : ℝ) < (((U / q₁ - p / q₁ : ℕ) : ℝ) + 1) * (q₁ : ℝ) := by
    have hH_cast : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
    rw [hsub_cast]
    linarith only [hH_cast, hU_lt, hp_ge]
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlogK_pos : 0 < (Real.log (p : ℝ)) ^ K := pow_pos hlogp_pos K
  have hq1_le_div : (q₁ : ℝ) ≤ (Nat.sqrt U : ℝ) / (Real.log (p : ℝ)) ^ K := by
    have hfl : (polylogBalancedCutoff K n : ℝ) ≤ (Nat.sqrt U : ℝ) / (Real.log (p : ℝ)) ^ K :=
      Nat.floor_le (by positivity)
    have hq1_R : (q₁ : ℝ) ≤ (polylogBalancedCutoff K n : ℝ) := by exact_mod_cast hle
    exact le_trans hq1_R hfl
  have hmul_le_sqrt : (q₁ : ℝ) * (Real.log (p : ℝ)) ^ K ≤ (Nat.sqrt U : ℝ) :=
    (le_div_iff₀ hlogK_pos).mp hq1_le_div
  have hsqrt_le_H : (Nat.sqrt U : ℝ) ≤ (H : ℝ) := by
    have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
    have h4p_lt : 4 * p < H ^ 2 := by
      rw [hH_eq, add_comm]
      exact Nat.lt_succ_sqrt' (4 * p)
    have hp_lt_H2 : p < H ^ 2 := by omega
    have hU_lt_sq : U < (H + 1) ^ 2 := by
      have : p + H < H ^ 2 + 2 * H + 1 := by omega
      nlinarith only [hU_eq, this]
    have hsqrt_lt : Nat.sqrt U < H + 1 := Nat.sqrt_lt'.mpr hU_lt_sq
    exact_mod_cast (by omega : Nat.sqrt U ≤ H)
  have hprod_lt : (q₁ : ℝ) * (Real.log (p : ℝ)) ^ K <
      (q₁ : ℝ) * (((U / q₁ - p / q₁ : ℕ) : ℝ) + 1) := by
    have h1 : (q₁ : ℝ) * (Real.log (p : ℝ)) ^ K < (((U / q₁ - p / q₁ : ℕ) : ℝ) + 1) * (q₁ : ℝ) :=
      lt_of_le_of_lt (le_trans hmul_le_sqrt hsqrt_le_H) hH_lt
    linarith only [h1]
  have hlt : (Real.log (p : ℝ)) ^ K < ((U / q₁ - p / q₁ : ℕ) : ℝ) + 1 :=
    lt_of_mul_lt_mul_left hprod_lt hq1_pos.le
  linarith only [hlt]

/-- **T141.2 (`O_K(H log log p_n / log² p_n) = o(H / log p_n)` Semiprime Cardinality Across `(L_K, ⌊√U_n⌋]`)**:
For every `K : ℕ`, the balanced-semiprime cardinality across `q₁ ∈ (polylogBalancedCutoff K n, ⌊√U_n⌋]`
is `O_K(H * log(log p_n) / (log p_n)^2) = o(H / log p_n)`. -/
theorem exists_polylog_collar_semiprime_card_le (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((((Finset.Ioc (polylogBalancedCutoff K n) (Nat.sqrt (counterexampleUpper n))).filter
          Nat.Prime).sigma
        (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (nthPrime n / q₁))
          (counterexampleUpper n / q₁)).filter Nat.Prime)).card : ℝ) ≤
        C * (andricaSpan n : ℝ) * Real.log (Real.log (nthPrime n : ℝ)) /
          (Real.log (nthPrime n : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, N₀, hlog_sum⟩ := exists_polylog_ratio_semiprime_log_sum_le K
  refine ⟨C₀, hC₀_pos, N₀, fun n hn ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set L := polylogBalancedCutoff K n
  set P₁ := (Finset.Ioc L (Nat.sqrt U)).filter Nat.Prime
  let A : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime
  let B : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime
  have hA_sub_B : ∀ q₁ : ℕ, A q₁ ⊆ B q₁ := by
    intro q₁ q₂ hq2
    simp only [A, B, Finset.mem_filter, Finset.mem_Ioc] at hq2 ⊢
    exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) hq2.1.1, hq2.1.2⟩, hq2.2⟩
  have hcard_le : ((P₁.sigma A).card : ℝ) ≤ ∑ q₁ ∈ P₁, ((B q₁).card : ℝ) := by
    have hnat : (P₁.sigma A).card ≤ ∑ q₁ ∈ P₁, (B q₁).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_le_sum fun q₁ _ ↦ Finset.card_le_card (hA_sub_B q₁)
    exact_mod_cast hnat
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hsum_B_mul_log :
      (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * Real.log (p : ℝ) ≤
        ∑ q₁ ∈ P₁, ∑ q₂ ∈ B q₁, Real.log ((q₁ * q₂ : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q₁ hq1 ↦ ?_
    have hq1P : q₁.Prime := (Finset.mem_filter.mp hq1).2
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q₂ hq2 ↦ ?_
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hq2
    have hp_lt_mul : p < q₁ * q₂ := by
      have h := (Nat.div_lt_iff_lt_mul hq1P.pos).mp hq2.1.1
      rwa [mul_comm] at h
    refine Real.log_le_log hp_pos ?_
    exact_mod_cast hp_lt_mul.le
  have hlog_n :
      (∑ q₁ ∈ P₁, ∑ q₂ ∈ B q₁, Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤
        C₀ * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) :=
    hlog_sum n hn
  have hsum_B_le :
      (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) ≤
        C₀ * (H : ℝ) * Real.log (Real.log (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 := by
    have hle_div :
        (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * Real.log (p : ℝ) ≤
          C₀ * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) :=
      le_trans hsum_B_mul_log hlog_n
    rw [le_div_iff₀ (sq_pos_of_pos hlogp_pos)]
    have hmul := (le_div_iff₀ hlogp_pos).mp hle_div
    linarith [show (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * (Real.log (p : ℝ)) ^ 2 =
        (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * Real.log (p : ℝ) * Real.log (p : ℝ) by ring]
  exact le_trans hcard_le hsum_B_le

/-- **T141.3 (Endgame Gateway `3U''` — Super-Polylog-Width Disjoint Balanced-Semiprime Gateway)**:
For any `K ≥ 1`, eliminates all `O((log p_n)^K)`-width cofactor windows (`including all O(1)-width windows`)
from `Gateway 3U'`, reducing `∀ᶠ n in atTop, AndricaAt n` to `q₁ ∈ [d n, polylogBalancedCutoff K n]`. -/
theorem exists_superPolylog_width_balanced_semiprime_gateway
    (K : ℕ) (hK : 1 ≤ K) (d : ℕ → ℕ)
    (hd : ∀ᶠ n in Filter.atTop, 11 ≤ d n ∧ d n ≤ polylogBalancedCutoff K n ∧
      counterexampleUpper n < (d n) ^ 3)
    (hbound : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop,
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card : ℝ) +
      (∑ q₁ ∈ (Finset.Icc (d n) (polylogBalancedCutoff K n)).filter Nat.Prime,
        (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) -
        ε * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ)) :
    ∀ᶠ n in Filter.atTop, AndricaAt n := by
  obtain ⟨ε, hε_pos, hev_bound⟩ := hbound
  obtain ⟨C, hC_pos, N₀, hcard_collar⟩ := exists_polylog_collar_semiprime_card_le K
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (nthPrime n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hp_atTop
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      N₀ ≤ n ∧
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      max 4 ((2 * C / ε + 1) ^ 2) ≤ Real.log (nthPrime n : ℝ) ∧
      (11 ≤ d n ∧ d n ≤ polylogBalancedCutoff K n ∧ counterexampleUpper n < (d n) ^ 3) ∧
      ((((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card : ℝ) +
        (∑ q₁ ∈ (Finset.Icc (d n) (polylogBalancedCutoff K n)).filter Nat.Prime,
          (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
        (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) -
          ε * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ)) :=
    (Filter.eventually_ge_atTop N₀).and
      ((hp_atTop.eventually_ge_atTop 16).and
        ((hlog_atTop.eventually_ge_atTop (max 4 ((2 * C / ε + 1) ^ 2))).and
          (hd.and hev_bound)))
  refine hev_all.mono fun n hn ↦ ?_
  rcases hn with ⟨hn_N0, hp_ge16, hlog_ge, ⟨hd11, hd_le_L, hcube⟩, hbound_n⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set L := polylogBalancedCutoff K n
  have hp16 : 16 ≤ p := by exact_mod_cast hp_ge16
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog_ge4 : 4 ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hlog_ge
  have hlog_ge_sq : (2 * C / ε + 1) ^ 2 ≤ Real.log (p : ℝ) := le_trans (le_max_right _ _) hlog_ge
  have hlogK_ge4 : 4 ≤ (Real.log (p : ℝ)) ^ K := by
    have hpow : (Real.log (p : ℝ)) ^ 1 ≤ (Real.log (p : ℝ)) ^ K :=
      pow_le_pow_right₀ (by linarith only [hlog_ge4]) hK
    rw [pow_one] at hpow
    linarith only [hlog_ge4, hpow]
  have hL_le_sqrtU : L ≤ Nat.sqrt U := by
    have hfl : (L : ℝ) ≤ (Nat.sqrt U : ℝ) / (Real.log (p : ℝ)) ^ K :=
      Nat.floor_le (by positivity)
    have h1 : (Nat.sqrt U : ℝ) / (Real.log (p : ℝ)) ^ K ≤ (Nat.sqrt U : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by linarith only [hlogK_ge4])
    exact_mod_cast le_trans hfl h1
  have hH_pos : 0 < H := by
    dsimp only [H]
    rw [andricaSpan_eq_one_add_natSqrt]
    omega
  have hL_le_div_span : L ≤ p / H := by
    refine (Nat.le_div_iff_mul_le hH_pos).mpr ?_
    have hsqrt_ge4 : 4 ≤ Real.sqrt (p : ℝ) :=
      (Real.le_sqrt (by norm_num) hp_pos.le).mpr (by exact_mod_cast hp16)
    have hH_le : (H : ℝ) ≤ (9 / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
      have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
        Nat.floor_le (by positivity)
      rw [hH_def]
      push_cast
      linarith only [hfl, hsqrt_ge4]
    have hH_le_p : (H : ℝ) ≤ (9 / 16 : ℝ) * (p : ℝ) := by
      have hmul : 4 * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
        have h1 : 4 * Real.sqrt (p : ℝ) ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge4 (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hp_pos.le] at h1
        exact h1
      linarith only [hH_le, hmul]
    have hU_le : (U : ℝ) ≤ (25 / 16 : ℝ) * (p : ℝ) := by
      have hU_eq : U = p + H := by
        dsimp only [U, p, H]
        rw [counterexampleUpper_eq]
        unfold andricaSpan
        omega
      have hU_cast : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      linarith only [hU_cast, hH_le_p]
    have hsqrtU_le : (Nat.sqrt U : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hsq : ((Nat.sqrt U : ℝ)) ^ 2 ≤ ((5 / 4 : ℝ) * Real.sqrt (p : ℝ)) ^ 2 := by
        have hnat : (Nat.sqrt U) ^ 2 ≤ U := by
          rw [sq]
          exact Nat.sqrt_le U
        have hcast : ((Nat.sqrt U : ℝ)) ^ 2 ≤ (U : ℝ) := by exact_mod_cast hnat
        rw [mul_pow, Real.sq_sqrt hp_pos.le]
        linarith only [hcast, hU_le]
      nlinarith only [hsq, Real.sqrt_nonneg (p : ℝ), (Nat.cast_nonneg (Nat.sqrt U) : (0 : ℝ) ≤ _)]
    have hL_le_div4 : (L : ℝ) ≤ (Nat.sqrt U : ℝ) / 4 := by
      have hfl : (L : ℝ) ≤ (Nat.sqrt U : ℝ) / (Real.log (p : ℝ)) ^ K :=
        Nat.floor_le (by positivity)
      have hdiv : (Nat.sqrt U : ℝ) / (Real.log (p : ℝ)) ^ K ≤ (Nat.sqrt U : ℝ) / 4 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hlogK_ge4
      exact le_trans hfl hdiv
    have hLH_le : (L : ℝ) * (H : ℝ) ≤ (p : ℝ) := by
      calc
        (L : ℝ) * (H : ℝ) ≤ ((Nat.sqrt U : ℝ) / 4) * ((9 / 4 : ℝ) * Real.sqrt (p : ℝ)) :=
          mul_le_mul hL_le_div4 hH_le (Nat.cast_nonneg H) (by positivity)
        _ ≤ (((5 / 4 : ℝ) * Real.sqrt (p : ℝ)) / 4) * ((9 / 4 : ℝ) * Real.sqrt (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith only [hsqrtU_le]
        _ = (45 / 64 : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        _ = (45 / 64 : ℝ) * (p : ℝ) := by rw [Real.mul_self_sqrt hp_pos.le]
        _ ≤ (p : ℝ) := by linarith only [hp_pos]
    exact_mod_cast hLH_le
  have herr_lt :
      C * (H : ℝ) * Real.log (Real.log (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 <
        ε * (H : ℝ) / Real.log (p : ℝ) := by
    set y : ℝ := Real.log (p : ℝ)
    have hy_pos : 0 < y := by linarith only [hlog_ge4]
    set z : ℝ := Real.sqrt y
    have hz_ge : 2 * C / ε + 1 ≤ z :=
      (Real.le_sqrt (by positivity) hy_pos.le).mpr hlog_ge_sq
    have hz_pos : 0 < z := by positivity
    have hy_eq : z ^ 2 = y := Real.sq_sqrt hy_pos.le
    have hlog_y : Real.log y = 2 * Real.log z := by
      rw [← hy_eq, Real.log_pow]
      norm_num
    have hlog_z : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
    have hlog_y_lt : Real.log y < 2 * z := by linarith only [hlog_y, hlog_z]
    have hCz : 2 * C < ε * z := by
      have h1 : 2 * C / ε < z := by linarith only [hz_ge]
      have h2 : 2 * C / ε * ε < z * ε := mul_lt_mul_of_pos_right h1 hε_pos
      have h3 : 2 * C / ε * ε = 2 * C := by field_simp [hε_pos.ne']
      linarith only [h2, h3]
    have hC_log : C * Real.log y < ε * y := by
      calc
        C * Real.log y < C * (2 * z) := mul_lt_mul_of_pos_left hlog_y_lt hC_pos
        _ = (2 * C) * z := by ring
        _ < (ε * z) * z := mul_lt_mul_of_pos_right hCz hz_pos
        _ = ε * y := by rw [← hy_eq]; ring
    have hH_pos_R : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
    have hmul : C * (H : ℝ) * Real.log y < ε * (H : ℝ) * y := by
      calc
        C * (H : ℝ) * Real.log y = (H : ℝ) * (C * Real.log y) := by ring
        _ < (H : ℝ) * (ε * y) := mul_lt_mul_of_pos_left hC_log hH_pos_R
        _ = ε * (H : ℝ) * y := by ring
    have hdiv : C * (H : ℝ) * Real.log y / y ^ 2 < ε * (H : ℝ) * y / y ^ 2 :=
      div_lt_div_of_pos_right hmul (sq_pos_of_pos hy_pos)
    have hrhs : ε * (H : ℝ) * y / y ^ 2 = ε * (H : ℝ) / y := by
      field_simp [hy_pos.ne']
    linarith only [hdiv, hrhs]
  by_contra hnot
  have hpart := card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced hnot hd11 hcube
  set P_all := (Finset.Icc (d n) (Nat.sqrt U)).filter Nat.Prime
  set P_disj := (Finset.Icc (d n) L).filter Nat.Prime
  set P_collar := (Finset.Ioc L (Nat.sqrt U)).filter Nat.Prime
  let A : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime
  have hP_split : P_all = P_disj ∪ P_collar := by
    ext q₁
    simp only [P_all, P_disj, P_collar, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Finset.mem_union]
    have hIcc : (d n ≤ q₁ ∧ q₁ ≤ Nat.sqrt U) ↔
        (d n ≤ q₁ ∧ q₁ ≤ L) ∨ (L < q₁ ∧ q₁ ≤ Nat.sqrt U) := by omega
    tauto
  have hP_disj : Disjoint P_disj P_collar := by
    rw [Finset.disjoint_left]
    intro q₁ h1 h2
    simp only [P_disj, P_collar, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hbal_split :
      (P_all.sigma A).card =
        (∑ q₁ ∈ P_disj, (A q₁).card) + (P_collar.sigma A).card := by
    rw [Finset.card_sigma, hP_split, Finset.sum_union hP_disj, Finset.card_sigma]
  have hdisj_rewrite :
      (∑ q₁ ∈ P_disj, (A q₁).card) =
        ∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card := by
    refine Finset.sum_congr rfl fun q₁ hq1 ↦ ?_
    simp only [P_disj, Finset.mem_filter, Finset.mem_Icc] at hq1
    have hq1_ge1 : 1 ≤ q₁ := by omega
    have hmax := max_pred_div_eq_div_of_le_div_span hq1_ge1 (le_trans hq1.1.2 hL_le_div_span)
    dsimp only [A]
    rw [hmax]
  have hpart_real :
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) =
        (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card : ℝ) +
          (∑ q₁ ∈ P_disj, (((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card : ℝ)) +
          ((P_collar.sigma A).card : ℝ) := by
    have hnat :
        ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card =
          ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d n)).card +
            (∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card) +
            (P_collar.sigma A).card := by
      rw [hpart, hbal_split, hdisj_rewrite, add_assoc]
    exact_mod_cast hnat
  have hcollar := hcard_collar n hn_N0
  linarith only [hpart_real, hbound_n, hcollar, herr_lt]

end Andrica
