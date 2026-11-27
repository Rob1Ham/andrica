import Andrica.BalancedSemiprimeRoughnessPartition
import Andrica.OverlappingOctave2DSelberg
import Andrica.Wheel210OctaveTaperedGateway

/-!
# Task `T137` — `O(H / log² p_n)` Overlapping-Octave Semiprime Cardinality & Disjoint-Window Balanced-Semiprime Gateway (`3U`)

Isolated Neon proof task (`Andrica/Tasks/T137_DisjointWindowBalancedSemiprimeReduction.lean`).
Read `Andrica/BalancedSemiprimeRoughnessPartition.lean` (`T132.3`: `card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced`),
`Andrica/OverlappingOctave2DSelberg.lean` (`T128.3`: `exists_overlapping_octave_semiprime_log_sum_le`),
`Andrica/AllScaleSawtoothAndDisjointCofactors.lean` (`T127.2`),
`Andrica/QuarterRoughnessTrichotomy.lean` (`T65.1`: `sqrt_succ_sq_mem_and_unique_sq`),
and `research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations** in `research/scratch/wave30_gate0_t134_t137.py`:
Combines `T132.3` + `T128.3` + `T65.1` to eliminate the overlapping top octave from `T132.3`'s exact
`Wheel-210` partition, isolating `100%` of the balanced-semiprime cardinality onto **pairwise disjoint**
cofactor windows `q₁ ≤ nthPrime n / andricaSpan n` (`where max (q₁ - 1) (p_n / q₁) = p_n / q₁` automatically!):
1. `max_pred_div_eq_div_of_le_div_span`:
   For **every** `n : ℕ` and `1 ≤ q₁ ≤ nthPrime n / andricaSpan n`,
   `max (q₁ - 1) (nthPrime n / q₁) = nthPrime n / q₁`!
2. `exists_overlapping_octave_semiprime_card_le_div_log_sq`:
   Upgrades `T128.3` from `log`-sum `O(H / log p_n)` to **cardinality `O(H / (log p_n)^2) = o(H / log p_n)`**
   across the full `max (q₁ - 1) (p_n / q₁)` overlapping band `q₁ ∈ Ioc (p_n / H) (Nat.sqrt U_n)` (including
   any `q₂ = q₁` square pair)!
3. `exists_disjoint_window_balanced_semiprime_gateway` (**Endgame Gateway `3U`**):
   If there exists `ε > 0` such that eventually for `d := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ)) + 1`,
   the unbalanced `Wheel-210` composite count `{m ∈ I_n^{210} : m.minFac < d}.card` PLUS the
   **pairwise-disjoint-window** balanced-semiprime count
   `∑ q₁ ∈ (Icc d (p_n / H)).filter Nat.Prime, ((Ioc (p_n / q₁) (U_n / q₁)).filter Nat.Prime).card`
   is strictly less than `(8 / 35 - ε) * H` (note:Wait — on a counterexample interval, `I_n^{210}.card ≥ (8 / 35) * H - 48`!!
   CHECK THE SIGN OF `I_n^{210}.card`!!
   Let's verify: in `Wheel-210`, every block of `210` consecutive integers contains **EXACTLY `φ(210) = 48`** integers coprime to `210`, so `I_n^{210}.card ≥ 48 * (H / 210) ≥ (48 / 210) * H - 48 = (8 / 35) * H - 48`!!
   And under `¬ AndricaAt n`, `I_n^{210}.card = Unbalanced + DisjointBalanced + OverlappingBalanced` (`T132.3`)!
   Since `OverlappingBalanced ≤ C * H / (log p_n)^2 = o(H)`, if `Unbalanced + DisjointBalanced ≤ (8 / 35 - ε) * H`,
   then `(8 / 35) * H - 48 ≤ I_n^{210}.card ≤ (8 / 35 - ε) * H + o(H)`, **CONTRADICTION** for all large `n`, proving `AndricaAt n`!!).

Complete Proof Guide:
1. **`max_pred_div_eq_div_of_le_div_span` (~15 lines)**:
   - Rewrite `andricaSpan n = 1 + Nat.sqrt (4 * nthPrime n)` (`andricaSpan_eq_one_add_natSqrt`).
   - Note `4 * nthPrime n < (Nat.sqrt (4 * nthPrime n) + 1) ^ 2 = (andricaSpan n) ^ 2` (`Nat.lt_succ_sqrt'`).
   - From `q₁ ≤ nthPrime n / andricaSpan n`, `q₁ * andricaSpan n ≤ nthPrime n` (`Nat.mul_le_of_le_div` or `(Nat.le_div_iff_mul_le ...).mp`).
   - Thus `4 * q₁ * andricaSpan n < andricaSpan n * andricaSpan n`, so `q₁ - 1 ≤ andricaSpan n` (`by nlinarith`), hence `(q₁ - 1) * q₁ ≤ andricaSpan n * q₁ ≤ nthPrime n`, giving `q₁ - 1 ≤ nthPrime n / q₁` (`Nat.le_div_iff_mul_le`) and `max_eq_right`!

2. **`exists_overlapping_octave_semiprime_card_le_div_log_sq` (~65 lines)**:
   - Obtain `⟨C₀, hC₀_pos, hlog_sum⟩ := exists_overlapping_octave_semiprime_log_sum_le` (`T128.3`).
   - For each `n` with `7 ≤ p := nthPrime n`:
     * For every `q₁ ∈ (Ioc (p / H) (Nat.sqrt U)).filter Nat.Prime`, compare `A(q₁) := (Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime` with `B(q₁) := (Ioc (max q₁ (p / q₁)) (U / q₁)).filter Nat.Prime`:
       Any `q₂ ∈ A(q₁) \ B(q₁)` satisfies `q₁ = q₂` (`by omega`) AND `p < q₁ * q₁ ≤ U` (`so q₁ ^ 2 ∈ counterexampleInterval n`).
       By `sqrt_succ_sq_mem_and_unique_sq` (`T65.1`, since `1 ≤ n` from `7 ≤ p`), `q₁ ^ 2 = (Nat.sqrt p + 1) ^ 2`, so `q₁ = Nat.sqrt p + 1`!
       Hence `∑ q₁ ∈ ..., (A(q₁).card : ℝ) ≤ 1 + ∑ q₁ ∈ ..., (B(q₁).card : ℝ)`!
     * For every `q₁` and `q₂ ∈ B(q₁)`, `p < q₁ * q₂`, so `Real.log (p : ℝ) ≤ Real.log ((q₁ * q₂ : ℕ) : ℝ)` (`Real.log_le_log`).
       Summing gives `Real.log p * (∑ q₁, (B(q₁).card : ℝ)) ≤ C₀ * H / Real.log p`, so `∑ q₁, (B(q₁).card : ℝ) ≤ C₀ * H / (Real.log p) ^ 2`!
     * Also bound `1 ≤ ... * H / (Real.log p) ^ 2`: wait — `1` is NOT `≤ C * H / (log p)^2`?
       CHECK THAT: `H ≥ 2 * √p`, and `(log p)^2 / √p` is bounded for ALL `p ≥ 7` (`since Real.log x ≤ 2 * x ^ (1 / 4 : ℝ)` via `Real.log_le_rpow_div (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)` gives `Real.log p ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ)`, so `(Real.log p) ^ 2 ≤ 16 * √p ≤ 8 * H`, hence **`1 ≤ 8 * (H : ℝ) / (Real.log (p : ℝ)) ^ 2`** FOR ALL `7 ≤ p` IN 6 LINES!!)!
       Take `C := C₀ + 8`!

3. **`exists_disjoint_window_balanced_semiprime_gateway` (~85 lines)**:
   - First prove the 20-line helper `eight_thirty_fifths_mul_span_sub_48_le_card_wheel210 (n : ℕ)`:
     `((8 / 35 : ℝ) * (andricaSpan n : ℝ) - 48) ≤ (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ)`!
     *Proof*: Let `k := andricaSpan n / 210` (`so 210 * k ≤ andricaSpan n < 210 * (k + 1)`).
     Partition `Finset.Ioc (nthPrime n) (nthPrime n + 210 * k) ⊆ counterexampleInterval n` (`since counterexampleUpper n = nthPrime n + andricaSpan n`!) into `k` disjoint blocks `Finset.Ioc (nthPrime n + 210 * j) (nthPrime n + 210 * (j + 1))` for `j ∈ Finset.range k` (`via Finset.biUnion` or induction on `k`!).
     Each block of `210` consecutive naturals `(a, a + 210]` has **exactly `(Nat.totient 210) = 48`** elements coprime to `210` (`biject m ∈ Ioc a (a + 210)` to `m % 210 ∈ Finset.range 210` via `m ↦ m % 210`, preserving `Nat.Coprime · 210` via `Nat.coprime_mods` / `Nat.ModEq.coprime_iff`, and `(Finset.range 210).filter (Nat.Coprime · 210) = Nat.totient 210 = 48` via `Nat.totient_eq_card_coprime` + `totient_primorial` or `decide` on `(Finset.range 210).filter (Nat.Coprime · 210)`! Note `decide` uses kernel reduction, ZERO `native_decide`!).
     So `card ≥ 48 * k ≥ 48 * (((andricaSpan n : ℝ) - 210) / 210) = (8 / 35) * H - 48`!
   - Now assume `hbound` (`for ε > 0`, eventually `Unbal + DisjBal ≤ (8 / 35 - ε) * H`).
   - Set `d(n) := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ)) + 1`.
     Eventually (`via tendsto_nthPrime_atTop` + `rpow` asymptotics):
     * `11 ≤ d(n)`, `counterexampleUpper n < d(n) ^ 3` (`since d(n) ≥ p^{7/16} / 2` and `d(n)^3 ≥ p^{21/16} / 8 > 2 p ≥ U_n`), and `d(n) ≤ nthPrime n / andricaSpan n` (`since d(n) ≈ p^{7/16} ≪ √p / 2 ≈ p / H`).
     * `C * H / (Real.log p)^2 + 48 < (ε / 2) * H`.
   - Suppose `¬ AndricaAt n` for such large `n`.
     Apply `card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced` (`T132.3`).
     Split `Finset.Icc d (Nat.sqrt U)` at `p / H` into `Finset.Icc d (p / H)` and `Finset.Ioc (p / H) (Nat.sqrt U)`!
     On `q₁ ∈ Finset.Icc d (p / H)`, Step 1 rewrites `max (q₁ - 1) (p / q₁) = p / q₁`!
     On `q₁ ∈ Finset.Ioc (p / H) (Nat.sqrt U)`, Step 2 bounds the `.card` by `C * H / (Real.log p)^2`!
     Combining with `(8 / 35) * H - 48 ≤ I_n^{210}.card` gives `(8 / 35) * H - 48 ≤ (8 / 35 - ε) * H + C * H / (Real.log p)^2`, contradiction (`by linarith`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T137.1 (Automatic Quotient Dominance Below `⌊p_n / H⌋`)**:
For every `n : ℕ` and `1 ≤ q₁ ≤ nthPrime n / andricaSpan n`, `max (q₁ - 1) (nthPrime n / q₁) = nthPrime n / q₁`. -/
theorem max_pred_div_eq_div_of_le_div_span {n q₁ : ℕ}
    (hq1 : 1 ≤ q₁) (hle : q₁ ≤ nthPrime n / andricaSpan n) :
    max (q₁ - 1) (nthPrime n / q₁) = nthPrime n / q₁ := by
  have hH_eq : andricaSpan n = 1 + Nat.sqrt (4 * nthPrime n) :=
    andricaSpan_eq_one_add_natSqrt n
  have hH_pos : 0 < andricaSpan n := by
    rw [hH_eq]
    omega
  have h4p_lt : 4 * nthPrime n < (andricaSpan n) ^ 2 := by
    rw [hH_eq, add_comm]
    exact Nat.lt_succ_sqrt' (4 * nthPrime n)
  have hmul : q₁ * andricaSpan n ≤ nthPrime n :=
    (Nat.le_div_iff_mul_le hH_pos).mp hle
  have h4q_lt : 4 * q₁ * andricaSpan n < andricaSpan n * andricaSpan n := by
    calc
      4 * q₁ * andricaSpan n = 4 * (q₁ * andricaSpan n) := by ring
      _ ≤ 4 * nthPrime n := Nat.mul_le_mul_left 4 hmul
      _ < (andricaSpan n) ^ 2 := h4p_lt
      _ = andricaSpan n * andricaSpan n := by ring
  have h4q : 4 * q₁ < andricaSpan n := by nlinarith
  have hq_le_H : q₁ - 1 ≤ andricaSpan n := by omega
  have hpred_mul : (q₁ - 1) * q₁ ≤ nthPrime n := by
    calc
      (q₁ - 1) * q₁ ≤ andricaSpan n * q₁ := Nat.mul_le_mul_right q₁ hq_le_H
      _ = q₁ * andricaSpan n := by ring
      _ ≤ nthPrime n := hmul
  exact max_eq_right ((Nat.le_div_iff_mul_le hq1).mpr hpred_mul)

/-- **T137.2 (`O(H / log² p_n)` Semiprime Cardinality Across the Overlapping Top Octave)**:
Unconditionally bounds the number of balanced semiprimes `(q₁, q₂)` with `p_n / H < q₁ ≤ ⌊√U_n⌋`
by `C * H / (log p_n)^2 = o(H / log p_n)`. -/
theorem exists_overlapping_octave_semiprime_card_le_div_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      ((((Finset.Ioc (nthPrime n / andricaSpan n) (Nat.sqrt (counterexampleUpper n))).filter
          Nat.Prime).sigma
        (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (nthPrime n / q₁))
          (counterexampleUpper n / q₁)).filter Nat.Prime)).card : ℝ) ≤
        C * (andricaSpan n : ℝ) / (Real.log (nthPrime n : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hlog_sum⟩ := exists_overlapping_octave_semiprime_log_sum_le
  refine ⟨C₀ + 8, by linarith, fun n hp7 ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set P₁ := (Finset.Ioc (p / H) (Nat.sqrt U)).filter Nat.Prime
  let A : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime
  let B : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (max q₁ (p / q₁)) (U / q₁)).filter Nat.Prime
  have hcard_sigma :
      (P₁.sigma A).card = ∑ q₁ ∈ P₁, (A q₁).card := Finset.card_sigma P₁ A
  have hA_le_B :
      ∀ q₁ ∈ P₁, (A q₁).card ≤ (B q₁).card + (if q₁ = Nat.sqrt p + 1 then 1 else 0) := by
    intro q₁ hq1
    have hq1_mem := hq1
    simp only [P₁, Finset.mem_filter, Finset.mem_Ioc] at hq1_mem
    have hq1P : q₁.Prime := hq1_mem.2
    have hsub_if :
        ∀ q₂ ∈ A q₁, q₂ ∈ B q₁ ∨ q₂ = q₁ := by
      intro q₂ hq2
      simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hq2
      rcases hq2 with ⟨⟨hq2_gt, hq2_le⟩, hq2P⟩
      by_cases hq2_gt_q1 : q₁ < q₂
      · left
        simp only [B, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨max_lt_iff.mpr ⟨hq2_gt_q1, lt_of_le_of_lt (le_max_right _ _) hq2_gt⟩, hq2_le⟩,
          hq2P⟩
      · right
        have hq2_gt_pred : q₁ - 1 < q₂ := lt_of_le_of_lt (le_max_left _ _) hq2_gt
        omega
    by_cases hsq_eq : q₁ = Nat.sqrt p + 1
    · rw [show (if q₁ = Nat.sqrt p + 1 then 1 else 0) = 1 from by simp [hsq_eq]]
      have hsub : A q₁ ⊆ insert q₁ (B q₁) := by
        intro q₂ hq2
        rcases hsub_if q₂ hq2 with hmem | rfl
        · exact Finset.mem_insert_of_mem hmem
        · exact Finset.mem_insert_self _ _
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    · rw [show (if q₁ = Nat.sqrt p + 1 then 1 else 0) = 0 from by simp [hsq_eq]]
      have hsub : A q₁ ⊆ B q₁ := by
        intro q₂ hq2
        rcases hsub_if q₂ hq2 with hmem | rfl
        · exact hmem
        · exfalso
          simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hq2
          have hp_lt_q2 : p < q₂ * q₂ :=
            (Nat.div_lt_iff_lt_mul hq1P.pos).mp (lt_of_le_of_lt (le_max_right _ _) hq2.1.1)
          have hq2_le_U : q₂ * q₂ ≤ U :=
            (Nat.le_div_iff_mul_le hq1P.pos).mp hq2.1.2
          have hmemI : q₂ ^ 2 ∈ counterexampleInterval n := by
            rw [counterexampleInterval, Finset.mem_Ioc]
            exact ⟨by nlinarith, by nlinarith⟩
          have hsq : IsSquare (q₂ ^ 2) := (isSquare_iff_exists_sq _).mpr ⟨q₂, rfl⟩
          have heq_sq : q₂ ^ 2 = (Nat.sqrt p + 1) ^ 2 :=
            (sqrt_succ_sq_mem_and_unique_sq n).2 (q₂ ^ 2) hmemI hsq
          have heq : q₂ = Nat.sqrt p + 1 := by nlinarith
          exact hsq_eq heq
      simpa using Finset.card_le_card hsub
  have hsum_A_le :
      ((P₁.sigma A).card : ℝ) ≤ (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) + 1 := by
    have hnat : (P₁.sigma A).card ≤ (∑ q₁ ∈ P₁, (B q₁).card) + 1 := by
      calc
        (P₁.sigma A).card = ∑ q₁ ∈ P₁, (A q₁).card := hcard_sigma
        _ ≤ ∑ q₁ ∈ P₁, ((B q₁).card + (if q₁ = Nat.sqrt p + 1 then 1 else 0)) :=
          Finset.sum_le_sum hA_le_B
        _ = (∑ q₁ ∈ P₁, (B q₁).card) +
              ∑ q₁ ∈ P₁, (if q₁ = Nat.sqrt p + 1 then 1 else 0) := Finset.sum_add_distrib
        _ ≤ (∑ q₁ ∈ P₁, (B q₁).card) + 1 := by
          refine Nat.add_le_add_left ?_ _
          rw [Finset.sum_ite_eq' P₁ (Nat.sqrt p + 1) (fun _ ↦ 1)]
          split_ifs <;> omega
    exact_mod_cast hnat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hsum_B_mul_log :
      (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * Real.log (p : ℝ) ≤
        ∑ q₁ ∈ P₁, ∑ q₂ ∈ B q₁, Real.log ((q₁ * q₂ : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q₁ hq1 ↦ ?_
    have hq1_mem := hq1
    simp only [P₁, Finset.mem_filter] at hq1_mem
    have hq1P : q₁.Prime := hq1_mem.2
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q₂ hq2 ↦ ?_
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hq2
    have hp_lt_mul : p < q₁ * q₂ := by
      have h := (Nat.div_lt_iff_lt_mul hq1P.pos).mp (lt_of_le_of_lt (le_max_right _ _) hq2.1.1)
      rwa [mul_comm] at h
    refine Real.log_le_log hp_pos ?_
    exact_mod_cast hp_lt_mul.le
  have hsum_B_le :
      (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) ≤ C₀ * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
    have hle_div :
        (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * Real.log (p : ℝ) ≤
          C₀ * (H : ℝ) / Real.log (p : ℝ) :=
      le_trans hsum_B_mul_log (hlog_sum n hp7)
    rw [le_div_iff₀ (sq_pos_of_pos hlogp_pos)]
    have hmul := (le_div_iff₀ hlogp_pos).mp hle_div
    linarith [show (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * (Real.log (p : ℝ)) ^ 2 =
        (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) * Real.log (p : ℝ) * Real.log (p : ℝ) by ring]
  have hlogp_sq_le : (Real.log (p : ℝ)) ^ 2 ≤ 8 * (H : ℝ) := by
    set q4 := Real.sqrt (Real.sqrt (p : ℝ))
    have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
    have hq4_pow4 : q4 ^ 4 = (p : ℝ) := by
      calc
        q4 ^ 4 = (q4 ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (p : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (p : ℝ) := Real.sq_sqrt hp_pos.le
    have hlogp_eq : Real.log (p : ℝ) = 4 * Real.log q4 := by
      rw [← hq4_pow4, Real.log_pow]
      norm_num
    have hlogq4_le : Real.log q4 ≤ q4 := by
      linarith [Real.log_le_sub_one_of_pos hq4_pos]
    have hlogp_le : Real.log (p : ℝ) ≤ 4 * q4 := by linarith
    have hsq_le : (Real.log (p : ℝ)) ^ 2 ≤ 16 * Real.sqrt (p : ℝ) := by
      calc
        (Real.log (p : ℝ)) ^ 2 ≤ (4 * q4) ^ 2 := by
          nlinarith [hlogp_pos.le]
        _ = 16 * q4 ^ 2 := by ring
        _ = 16 * Real.sqrt (p : ℝ) := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hH_gt : 2 * Real.sqrt (p : ℝ) < (H : ℝ) := by
      have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
      rw [hH_def]
      push_cast
      linarith [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))]
    linarith
  have hone_le : (1 : ℝ) ≤ 8 * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogp_pos)]
    linarith
  calc
    ((P₁.sigma A).card : ℝ) ≤ (∑ q₁ ∈ P₁, ((B q₁).card : ℝ)) + 1 := hsum_A_le
    _ ≤ C₀ * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 + 8 * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 :=
      add_le_add hsum_B_le hone_le
    _ = (C₀ + 8) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by ring

private lemma card_range_210_coprime_t137 :
    ((Finset.range 210).filter (fun r ↦ Nat.Coprime r 210)).card = 48 := by
  decide

private lemma eight_thirty_fifths_mul_span_sub_48_le_card_wheel210 (n : ℕ) :
    (8 / 35 : ℝ) * (andricaSpan n : ℝ) - 48 ≤
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) := by
  set p := nthPrime n
  set H := andricaSpan n
  set k := H / 210
  let R := (Finset.range 210).filter (fun r ↦ Nat.Coprime r 210)
  let T := Finset.range k ×ˢ R
  let S := (counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)
  let f : ℕ × ℕ → ℕ :=
    fun jr ↦ (p + 210 * jr.1 + 1) + (210 + jr.2 - (p + 210 * jr.1 + 1) % 210) % 210
  have hf_mod : ∀ jr : ℕ × ℕ, jr.2 < 210 → f jr % 210 = jr.2 := by
    intro ⟨j, r⟩ hr
    dsimp only [f]
    set a := p + 210 * j + 1
    have ha_mod : a % 210 < 210 := Nat.mod_lt a (by norm_num)
    have hsum : a % 210 + (210 + r - a % 210) = 210 + r := by omega
    have hmod_a :
        (a + (210 + r - a % 210) % 210) % 210 =
          (a % 210 + (210 + r - a % 210) % 210 % 210) % 210 := Nat.add_mod _ _ _
    have hmod_b :
        (a % 210 + (210 + r - a % 210)) % 210 =
          (a % 210 + (210 + r - a % 210) % 210) % 210 := by
      rw [Nat.add_mod, Nat.mod_mod]
    rw [hmod_a, Nat.mod_mod, ← hmod_b, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have hmaps : Set.MapsTo f T S := by
    intro ⟨j, r⟩ hjr
    simp only [T, R, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hjr
    rcases hjr with ⟨hj, hr_lt, hrcop⟩
    have hf_lt_rem : (210 + r - (p + 210 * j + 1) % 210) % 210 < 210 := Nat.mod_lt _ (by norm_num)
    have hf_gt_p : p < f (j, r) := by
      dsimp only [f]
      omega
    have hf_le_U : f (j, r) ≤ counterexampleUpper n := by
      have hU_eq : counterexampleUpper n = p + H := by
        dsimp only [H]
        rw [counterexampleUpper_eq]
        unfold andricaSpan
        omega
      have hjk : 210 * (j + 1) ≤ H := by
        have hk : 210 * k ≤ H := Nat.mul_div_le H 210
        omega
      dsimp only [f]
      omega
    have hmemI : f (j, r) ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      exact ⟨hf_gt_p, hf_le_U⟩
    have hcop : Nat.Coprime (f (j, r)) 210 := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hf_mod (j, r) hr_lt]
      exact hrcop
    simp only [S, Finset.mem_coe, Finset.mem_filter]
    exact ⟨hmemI, hcop⟩
  have hinj : Set.InjOn f T := by
    intro ⟨j₁, r₁⟩ h1 ⟨j₂, r₂⟩ h2 hfeq
    simp only [T, R, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at h1 h2
    have hr1 : r₁ < 210 := h1.2.1
    have hr2 : r₂ < 210 := h2.2.1
    have hr_eq : r₁ = r₂ := by
      have hmod1 := hf_mod (j₁, r₁) hr1
      have hmod2 := hf_mod (j₂, r₂) hr2
      rw [hfeq] at hmod1
      omega
    have hrem1 : (210 + r₁ - (p + 210 * j₁ + 1) % 210) % 210 < 210 := Nat.mod_lt _ (by norm_num)
    have hrem2 : (210 + r₂ - (p + 210 * j₂ + 1) % 210) % 210 < 210 := Nat.mod_lt _ (by norm_num)
    dsimp only [f] at hfeq
    have hj_eq : j₁ = j₂ := by omega
    exact Prod.ext hj_eq hr_eq
  have hcard_nat : 48 * k ≤ S.card := by
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    have hT : T.card = 48 * k := by
      simp only [T, R, Finset.card_product, Finset.card_range, card_range_210_coprime_t137, mul_comm]
    omega
  have hH_lt : H < 210 * (k + 1) := Nat.lt_mul_div_succ H (by norm_num)
  have hk_real : (H : ℝ) - 210 ≤ 210 * (k : ℝ) := by
    have hR : (H : ℝ) < 210 * ((k : ℝ) + 1) := by exact_mod_cast hH_lt
    linarith
  have hcard_real : (48 : ℝ) * (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_nat
  linarith

/-- **T137.3 (Endgame Gateway `3U` — Disjoint-Window Unbalanced + Balanced Semiprime Gateway)**:
Reduces `∀ᶠ n in atTop, AndricaAt n` (`100%` GRH-free) to bounding unbalanced `Wheel-210` composites
below `d = p_n / ⌊p_n^{9/16}⌋₊ + 1` plus **only** the pairwise-disjoint-window balanced semiprimes
`q₁ ∈ [d, p_n / H]` strictly below `(8 / 35) * H`. -/
theorem exists_disjoint_window_balanced_semiprime_gateway
    (hbound : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      let d := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ)) + 1
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d)).card : ℝ) +
        (∑ q₁ ∈ (Finset.Icc d (nthPrime n / andricaSpan n)).filter Nat.Prime,
          (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
        (8 / 35 - ε) * (andricaSpan n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, AndricaAt n := by
  obtain ⟨ε, hε_pos, hev_bound⟩ := hbound
  obtain ⟨C, hC_pos, hcard_overlap⟩ := exists_overlapping_octave_semiprime_card_le_div_log_sq
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_9_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (9 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 16)).comp hp_atTop
  have hp_7_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (7 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp hp_atTop
  have hp_5_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (5 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 16)).comp hp_atTop
  have hp_1_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hp_atTop
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (nthPrime n : ℝ))
      Filter.atTop Filter.atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_atTop
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (nthPrime n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hp_atTop
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop,
      ((7 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (2 : ℝ) ≤ (nthPrime n : ℝ) ^ (9 / 16 : ℝ) ∧
      (11 : ℝ) ≤ (nthPrime n : ℝ) ^ (7 / 16 : ℝ) ∧
      (4 : ℝ) ≤ (nthPrime n : ℝ) ^ (5 / 16 : ℝ) ∧
      (9 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 / 16 : ℝ)) ∧
      (96 / ε ≤ Real.sqrt (nthPrime n : ℝ) ∧
      Real.sqrt (2 * C / ε) + 1 ≤ Real.log (nthPrime n : ℝ) ∧
      (let d := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ)) + 1
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d)).card : ℝ) +
        (∑ q₁ ∈ (Finset.Icc d (nthPrime n / andricaSpan n)).filter Nat.Prime,
          (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
        (8 / 35 - ε) * (andricaSpan n : ℝ))) :=
    ((hp_atTop.eventually_ge_atTop 7).and
      ((hp_9_16_atTop.eventually_ge_atTop 2).and
        ((hp_7_16_atTop.eventually_ge_atTop 11).and
          ((hp_5_16_atTop.eventually_ge_atTop 4).and
            (hp_1_16_atTop.eventually_ge_atTop 9))))).and
      ((hsqrt_atTop.eventually_ge_atTop (96 / ε)).and
        ((hlog_atTop.eventually_ge_atTop (Real.sqrt (2 * C / ε) + 1)).and hev_bound))
  refine hev_all.mono fun n hn ↦ ?_
  rcases hn with ⟨⟨hp_ge7, hp_9_16, hp_7_16, hp_5_16, hp_1_16⟩,
    ⟨hsqrt_eps, hlog_eps, hbound_n⟩⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K := Nat.floor ((p : ℝ) ^ (9 / 16 : ℝ))
  set d := p / K + 1
  have hp7 : 7 ≤ p := by exact_mod_cast hp_ge7
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hK_le : (K : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK_gt : (p : ℝ) ^ (9 / 16 : ℝ) - 1 < (K : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((p : ℝ) ^ (9 / 16 : ℝ))]
  have hK_ge1 : 1 ≤ K := (Nat.one_le_floor_iff _).mpr (by linarith only [hp_9_16])
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hp_lt_Kd : p < K * d := Nat.lt_mul_div_succ p hK_ge1
  have hp_lt_Kd_R : (p : ℝ) < (K : ℝ) * (d : ℝ) := by exact_mod_cast hp_lt_Kd
  have hp_split_9_7 : (p : ℝ) = (p : ℝ) ^ (9 / 16 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) := by
    rw [← Real.rpow_add hp_pos]
    norm_num
  have hd_gt_7_16 : (p : ℝ) ^ (7 / 16 : ℝ) < (d : ℝ) := by
    have h9_pos : (0 : ℝ) < (p : ℝ) ^ (9 / 16 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hmul : (p : ℝ) ^ (9 / 16 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) <
        (p : ℝ) ^ (9 / 16 : ℝ) * (d : ℝ) := by
      have h1 : (K : ℝ) * (d : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg d)
      linarith only [hp_split_9_7, hp_lt_Kd_R, h1]
    exact lt_of_mul_lt_mul_left hmul h9_pos.le
  have hd11 : 11 ≤ d := by
    have hd_gt11 : (11 : ℝ) < (d : ℝ) := by linarith only [hp_7_16, hd_gt_7_16]
    exact_mod_cast hd_gt11.le
  have hU_le_4p : (U : ℝ) ≤ 4 * (p : ℝ) := by
    have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨hp_pos.le, ?_⟩
      nlinarith only [hp_ge7]
    rw [hU_eq]
    push_cast
    linarith only [hp_ge7, hfl, hsqrt_le_p]
  have hd3_gt_U : U < d ^ 3 := by
    have hp_21_16_eq : ((p : ℝ) ^ (7 / 16 : ℝ)) ^ 3 = (p : ℝ) ^ (5 / 16 : ℝ) * (p : ℝ) := by
      calc
        ((p : ℝ) ^ (7 / 16 : ℝ)) ^ 3 = (p : ℝ) ^ ((7 / 16 : ℝ) * (3 : ℕ)) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (7 / 16 : ℝ)) 3, ← Real.rpow_mul hp_pos.le]
        _ = (p : ℝ) ^ (5 / 16 : ℝ) * (p : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          congr 1
          norm_num
        _ = (p : ℝ) ^ (5 / 16 : ℝ) * (p : ℝ) := by rw [Real.rpow_one]
    have h4p_lt_d3 : (U : ℝ) < (d : ℝ) ^ 3 := by
      have h1 : 4 * (p : ℝ) ≤ (p : ℝ) ^ (5 / 16 : ℝ) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hp_5_16 hp_pos.le
      have h2 : ((p : ℝ) ^ (7 / 16 : ℝ)) ^ 3 < (d : ℝ) ^ 3 := by
        have hnn : 0 ≤ (p : ℝ) ^ (7 / 16 : ℝ) := Real.rpow_nonneg hp_pos.le _
        exact pow_lt_pow_left₀ hd_gt_7_16 hnn (by norm_num)
      linarith only [hU_le_4p, h1, hp_21_16_eq, h2]
    exact_mod_cast h4p_lt_d3
  have hd_le_div_span : d ≤ p / H := by
    have hH_pos : 0 < H := by
      dsimp only [H]
      rw [andricaSpan_eq_one_add_natSqrt]
      omega
    refine (Nat.le_div_iff_mul_le hH_pos).mpr ?_
    have hK_half : (1 / 2 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ) ≤ (K : ℝ) := by
      linarith only [hp_9_16, hK_gt]
    have hdiv_le : ((p / K : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 16 : ℝ) := by
      have hnat_mul : (p / K) * K ≤ p := Nat.div_mul_le_self p K
      have hR_mul : ((p / K : ℕ) : ℝ) * (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat_mul
      have h1 : ((p / K : ℕ) : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ)) ≤
          (p : ℝ) ^ (9 / 16 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) := by
        have h2 : ((p / K : ℕ) : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ)) ≤
            ((p / K : ℕ) : ℝ) * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hK_half (Nat.cast_nonneg _)
        linarith only [h2, hR_mul, hp_split_9_7]
      have h9_pos : (0 : ℝ) < (p : ℝ) ^ (9 / 16 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      nlinarith only [h1, h9_pos]
    have hH_le : (H : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
      have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
        Nat.floor_le (by positivity)
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hp_pos.le]
        linarith only [hp_ge7]
      rw [hH_def]
      push_cast
      rw [Real.sqrt_eq_rpow] at hfl hsqrt_ge1 ⊢
      linarith only [hfl, hsqrt_ge1]
    have hd_le_3 : (d : ℝ) ≤ 3 * (p : ℝ) ^ (7 / 16 : ℝ) := by
      have hd_cast : (d : ℝ) = ((p / K : ℕ) : ℝ) + 1 := by
        dsimp only [d]
        push_cast
        rfl
      linarith only [hd_cast, hdiv_le, hp_7_16]
    have hprod_le : (d : ℝ) * (H : ℝ) ≤ (p : ℝ) := by
      calc
        (d : ℝ) * (H : ℝ) ≤ (3 * (p : ℝ) ^ (7 / 16 : ℝ)) * (3 * (p : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hd_le_3 hH_le (Nat.cast_nonneg H) (by positivity)
        _ = 9 * ((p : ℝ) ^ (7 / 16 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = 9 * (p : ℝ) ^ (15 / 16 : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          congr 2
          norm_num
        _ ≤ (p : ℝ) ^ (1 / 16 : ℝ) * (p : ℝ) ^ (15 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hp_1_16 (Real.rpow_nonneg hp_pos.le _)
        _ = (p : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          norm_num
    exact_mod_cast hprod_le
  have hp_div_H_le_sqrt_U : p / H ≤ Nat.sqrt U := by
    refine Nat.le_sqrt'.mpr ?_
    have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
    have h4p_lt_H2 : 4 * p < H ^ 2 := by
      rw [hH_eq, add_comm]
      exact Nat.lt_succ_sqrt' (4 * p)
    have hp_le_U : p ≤ U := by
      dsimp only [U, p]
      rw [counterexampleUpper_eq]
      omega
    by_cases hq0 : p / H = 0
    · simp [hq0]
    · have hq_pos : 0 < p / H := Nat.pos_of_ne_zero hq0
      have hmul : (p / H) * H ≤ p := Nat.div_mul_le_self p H
      have hsq_mul : (p / H) ^ 2 * H ^ 2 ≤ p ^ 2 := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hmul 2
      have h4p_pos : 0 < 4 * p := by omega
      have hlt : (p / H) ^ 2 * (4 * p) < p ^ 2 := by
        have h1 : (p / H) ^ 2 * (4 * p) < (p / H) ^ 2 * H ^ 2 :=
          Nat.mul_lt_mul_of_pos_left h4p_lt_H2 (sq_pos_of_pos hq_pos)
        omega
      have hle_p : (p / H) ^ 2 ≤ p := by nlinarith
      omega
  have herr_lt : C * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 + 48 < ε * (H : ℝ) := by
    have hH_gt : 2 * Real.sqrt (p : ℝ) < (H : ℝ) := by
      have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
      rw [hH_def]
      push_cast
      linarith [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))]
    have h48_lt : (48 : ℝ) < (ε / 2) * (H : ℝ) := by
      have h1 : (48 : ℝ) ≤ (ε / 2) * (2 * Real.sqrt (p : ℝ)) := by
        have h2 : 96 / ε * ε ≤ Real.sqrt (p : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hsqrt_eps hε_pos.le
        have h3 : 96 / ε * ε = 96 := by field_simp [hε_pos.ne']
        linarith
      have h2 : (ε / 2) * (2 * Real.sqrt (p : ℝ)) < (ε / 2) * (H : ℝ) :=
        mul_lt_mul_of_pos_left hH_gt (by positivity)
      linarith
    have hlog_pos : 0 < Real.log (p : ℝ) := by
      have h1 : 0 ≤ Real.sqrt (2 * C / ε) := Real.sqrt_nonneg _
      linarith
    have hlog_sq_ge : 2 * C / ε ≤ (Real.log (p : ℝ)) ^ 2 := by
      have h1 : Real.sqrt (2 * C / ε) ≤ Real.log (p : ℝ) := by linarith
      have h2 : (Real.sqrt (2 * C / ε)) ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * C / ε)]
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hC_le : C * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 ≤ (ε / 2) * (H : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
      have h1 : (2 * C / ε) * ε ≤ (Real.log (p : ℝ)) ^ 2 * ε :=
        mul_le_mul_of_nonneg_right hlog_sq_ge hε_pos.le
      have h2 : 2 * C / ε * ε = 2 * C := by field_simp [hε_pos.ne']
      have h3 : C ≤ (ε / 2) * (Real.log (p : ℝ)) ^ 2 := by linarith
      exact calc
        C * (H : ℝ) ≤ ((ε / 2) * (Real.log (p : ℝ)) ^ 2) * (H : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg H)
        _ = (ε / 2) * (H : ℝ) * (Real.log (p : ℝ)) ^ 2 := by ring
    linarith
  by_contra hnot
  have hpart := card_wheel210_counterexampleInterval_eq_unbalanced_add_balanced hnot hd11 hd3_gt_U
  set P_all := (Finset.Icc d (Nat.sqrt U)).filter Nat.Prime
  set P_disj := (Finset.Icc d (p / H)).filter Nat.Prime
  set P_over := (Finset.Ioc (p / H) (Nat.sqrt U)).filter Nat.Prime
  let A : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime
  have hP_split : P_all = P_disj ∪ P_over := by
    ext q₁
    simp only [P_all, P_disj, P_over, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Finset.mem_union]
    have hIcc : (d ≤ q₁ ∧ q₁ ≤ Nat.sqrt U) ↔
        (d ≤ q₁ ∧ q₁ ≤ p / H) ∨ (p / H < q₁ ∧ q₁ ≤ Nat.sqrt U) := by omega
    tauto
  have hP_disj : Disjoint P_disj P_over := by
    rw [Finset.disjoint_left]
    intro q₁ h1 h2
    simp only [P_disj, P_over, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hbal_split :
      (P_all.sigma A).card =
        (∑ q₁ ∈ P_disj, (A q₁).card) + (P_over.sigma A).card := by
    rw [Finset.card_sigma, hP_split, Finset.sum_union hP_disj, Finset.card_sigma]
  have hdisj_rewrite :
      (∑ q₁ ∈ P_disj, (A q₁).card) =
        ∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card := by
    refine Finset.sum_congr rfl fun q₁ hq1 ↦ ?_
    simp only [P_disj, Finset.mem_filter, Finset.mem_Icc] at hq1
    have hq1_ge1 : 1 ≤ q₁ := by omega
    have hmax := max_pred_div_eq_div_of_le_div_span hq1_ge1 hq1.1.2
    dsimp only [A]
    rw [hmax]
  have hpart_real :
      (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card : ℝ) =
        (((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d)).card : ℝ) +
          (∑ q₁ ∈ P_disj, (((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card : ℝ)) +
          ((P_over.sigma A).card : ℝ) := by
    have hnat :
        ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210)).card =
          ((counterexampleInterval n).filter (fun m ↦ Nat.Coprime m 210 ∧ m.minFac < d)).card +
            (∑ q₁ ∈ P_disj, ((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card) +
            (P_over.sigma A).card := by
      rw [hpart, hbal_split, hdisj_rewrite, add_assoc]
    exact_mod_cast hnat
  have hlow := eight_thirty_fifths_mul_span_sub_48_le_card_wheel210 n
  have hover := hcard_overlap n hp7
  linarith only [hpart_real, hlow, hover, hbound_n, herr_lt]

end Andrica
