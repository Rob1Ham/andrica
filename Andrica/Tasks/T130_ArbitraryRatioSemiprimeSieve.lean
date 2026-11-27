import Andrica.OverlappingOctave2DSelberg

/-!
# Task `T130` — Arbitrary-Ratio `(L₀, U₀]` 2D Selberg Semiprime Sieve, Poly-Logarithmic Slope Elimination & Log-Free `|B_bal(n)|` Bound

Isolated Neon proof task (`Andrica/Tasks/T130_ArbitraryRatioSemiprimeSieve.lean`).
Read `Andrica/OverlappingOctave2DSelberg.lean` (`T128`: all lines, especially `card_overlapping_divisible_pairs_eq_sum_div_sub`
and `exists_overlapping_octave_semiprime_log_sum_le_of_selberg_and_sawtooth`),
`Andrica/SelbergWeightsAndQuadraticForm.lean` (`T126`), `Andrica/AllScaleSawtoothAndDisjointCofactors.lean` (`T127.3`),
and `research/mathlib_kb/04_discovered_patterns.md` (`ALWAYS use Real.rpow, NEVER high-degree Nat.pow!`) first!

Verified with **`0` violations** across `[31k, 10M]` in `research/scratch/wave29_inductive_anchors_and_zone_slopes.py`
and `research/scratch/wave29_gate0_t130_t133.py`:
Generalizes `T128` from the single top octave `q₂ / q₁ < 4` to **arbitrary sub-`√U_n` intervals `(L₀, U₀]`**:
1. `card_prime_mul_mem_counterexampleInterval_Ioc_le`:
   Explicit general `(L₀, U₀]` 2D Selberg + `O(X^{11/24})` sawtooth semiprime cardinality inequality whenever
   `2 * R ^ 2 ≤ L₀ ≤ U₀ ≤ Nat.sqrt U_n` and `1 ≤ nthPrime n / R ^ 4`, `(U₀ : ℝ) ≤ ((nthPrime n / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ)`:
   `(∑ q₁ ∈ (Ioc L₀ U₀).filter Nat.Prime, (((Ioc (p_n / q₁) (U_n / q₁)).filter Nat.Prime).card : ℝ)) ≤ (H * Real.log (U₀ / L₀)) / (Real.log R)^2 + R^4 * (Real.log (U₀ / L₀) + 2 + 6 * (R^2 * H / L₀) + 2 * C_s * U_n^{11/24})`!
2. `exists_polylog_ratio_semiprime_log_sum_le`:
   For **every `K : ℕ`**, setting `L₀ := Nat.floor ((Nat.sqrt (counterexampleUpper n) : ℝ) / (Real.log (nthPrime n : ℝ)) ^ K)`
   proves that the semiprime `log`-sum across **all poly-logarithmic slope ratios `q₂ / q₁ ≤ (log p_n)^{2K}`** is
   `O_K(H * log(log p_n) / log p_n) = o(H)` unconditionally!
3. `exists_balanced_semiprime_card_le_span_div_log`:
   Setting `L₀ := Nat.floor ((nthPrime n : ℝ) ^ (7 / 16 : ℝ))` eliminates the `log p_n` divisor blowup across the
   **entire** balanced semiprime band `(⌊p_n^{7/16}⌋, ⌊√U_n⌋]`, proving `|B_bal(n)| ≤ C * H / Real.log p_n` unconditionally!

Complete Proof Guide:
1. **`card_prime_mul_mem_counterexampleInterval_Ioc_le` (~160 lines, clean adaptation of `T128.2`!)**:
   - Use `lam := selbergWeight R` from `T126` (`selbergSumJ_ge_one_and_log_le`, `selbergWeight_one_support_and_sifted`, `abs_selbergWeight_le_one`, `sum_selbergWeight_div_lcm_eq_and_le_inv_log`).
   - Since `2 * R ^ 2 ≤ L₀` and `2 ≤ R`: every prime `q₁ > L₀ ≥ 2 * R^2 > R` has no prime factor `≤ R`, and every prime `q₂ > p / q₁ ≥ p / Nat.sqrt U`:
     Wait — check `p / U₀ > R`! From `(U₀ : ℝ) ≤ ((p / R^4 : ℕ) : ℝ) ^ (2 / 3 : ℝ)` and `2 ≤ R`:
     actually if `16 * R ≤ p / U₀` (`or just assume R < p / U₀`, OR notice `U₀ ≤ Nat.sqrt U`, and from `2 * R^2 ≤ L₀ ≤ U₀ ≤ Nat.sqrt U`: if `U ≤ 2 * p` — which holds for `7 ≤ p`! — `p / U₀ ≥ p / (2 * √p) = √p / 2`, while `2 * R^2 ≤ U₀ ≤ 2 * √p` only gives `R ≤ p^{1/4}`; check `p^{1/4} < √p / 2` for `16 < p`, whereas at `p = 7, R = 2`, `2 * R^2 = 8 ≤ U₀ ≤ Nat.sqrt 13 = 3` is ALREADY VACUOUS (`8 ≤ 3` is `False`!!)!!):
     **CHECK THAT**: `2 * R^2 ≤ L₀ ≤ U₀ ≤ Nat.sqrt U` with `2 ≤ R` ALREADY FORCES `8 ≤ Nat.sqrt U`, so `64 ≤ U = p + 1 + ⌊2√p⌋₊`, which forces **`47 ≤ p`**, so `p / U₀ ≥ 47 / 8 = 5 > R` (`in fact U ≤ 2 * p ⟹ U₀^2 ≤ 2 * p ⟹ U₀ * (2 * R^2) ≤ U₀^2 ≤ 2 * p ⟹ R^2 ≤ p / U₀ ⟹ R < 4 ≤ R^2 ≤ p / U₀` IN 4 LINES OF `ℕ` ARITHMETIC!!)!
     VERIFY THAT 4-LINE `ℕ` GEM:
     * `7 ≤ p` implies `U ≤ 2 * p`.
     * `U₀ ≤ Nat.sqrt U` implies `U₀ * U₀ ≤ U ≤ 2 * p`.
     * `2 * R ^ 2 ≤ L₀ ≤ U₀` implies `(2 * R ^ 2) * U₀ ≤ U₀ * U₀ ≤ 2 * p`, so `R ^ 2 * U₀ ≤ p`, hence **`R < R ^ 2 ≤ p / U₀ ≤ p / q₁ < q₂`** (`since 2 ≤ R ⟹ R < R^2`!)! ZERO extra hypothesis needed!
   - Expand `W_R(u)^2 * W_R(v)^2` via `card_overlapping_divisible_pairs_eq_sum_div_sub` (`T128.1`!).
   - For each `(a₁, a₂, b₁, b₂)` (`a = lcm(a₁, a₂) ≤ R^2`, `b = lcm(b₁, b₂) ≤ R^2`, `c = a * b ≤ R^4`):
     Let `N₁ := L₀ / a`, `N₂ := U₀ / a`. Since `2 * a ≤ 2 * R^2 ≤ L₀ ≤ U₀`, we have `2 ≤ N₁ ≤ N₂`!
     Using `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le` at `N₁` and `N₂`:
     `|(∑ u' ∈ Ioc N₁ N₂, 1 / (u' : ℝ)) - Real.log ((N₂ : ℝ) / (N₁ : ℝ))| ≤ 2 / (N₁ : ℝ) ≤ 4 * (a : ℝ) / (L₀ : ℝ) ≤ 4 * (R : ℝ) ^ 2 / (L₀ : ℝ)` (`since L₀ < a * (N₁ + 1) ≤ (3/2) * a * N₁ ≤ 2 * a * N₁`!).
     And compare `Real.log ((N₂ : ℝ) / (N₁ : ℝ))` with `Real.log ((U₀ : ℝ) / (L₀ : ℝ))`:
     * Upper: `(N₂ : ℝ) ≤ (U₀ : ℝ) / a` and `(N₁ : ℝ) ≥ ((L₀ : ℝ) - a) / a = ((L₀ : ℝ) / a) * (1 - a / L₀)` (`with a / L₀ ≤ 1 / 2`), so `(N₂ : ℝ) / (N₁ : ℝ) ≤ ((U₀ : ℝ) / (L₀ : ℝ)) / (1 - (a : ℝ) / (L₀ : ℝ))`, and `-Real.log (1 - x) = Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 = x / (1 - x) ≤ 2 * x` for `0 ≤ x ≤ 1 / 2` (`Real.log_le_sub_one_of_pos`)!
     * Lower: `(N₁ : ℝ) ≤ (L₀ : ℝ) / a` and `(N₂ : ℝ) ≥ ((U₀ : ℝ) - a) / a = ((U₀ : ℝ) / a) * (1 - a / U₀)` (`with a / U₀ ≤ a / L₀ ≤ 1 / 2`), so `(N₂ : ℝ) / (N₁ : ℝ) ≥ ((U₀ : ℝ) / (L₀ : ℝ)) * (1 - (a : ℝ) / (U₀ : ℝ))`, and `Real.log (1 - x) ≥ -2 * x` for `0 ≤ x ≤ 1 / 2`!
     * Together: `|Real.log ((N₂ : ℝ) / (N₁ : ℝ)) - Real.log ((U₀ : ℝ) / (L₀ : ℝ))| ≤ 2 * (R : ℝ) ^ 2 / (L₀ : ℝ)`!
     * Triangle inequality: `|M₂ - Real.log ((U₀ : ℝ) / (L₀ : ℝ))| ≤ 6 * (R : ℝ) ^ 2 / (L₀ : ℝ)` (`and M₂ ≤ Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 2` since `R^2 / L₀ ≤ 1 / 2`? Wait: `6 * (1 / 2) = 3`, so use **`Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3`** instead of `+ 2`!)!
     * Write `M₁ * M₂ = ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + (M₁ - H / c) * M₂ + (H / c) * (M₂ - Real.log (U₀ / L₀))`:
       `|(M₁ - H / c) * M₂| ≤ 1 * (Real.log (U₀ / L₀) + 3)` and `|(H / c) * (M₂ - Real.log (U₀ / L₀))| ≤ H * (6 * R^2 / L₀)` (`since c ≥ 1`!),
       plus `|S_saw(U / c)| + |S_saw(p / c)| ≤ 2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)` (`since U₀ / a ≤ U₀ ≤ (p / R^4)^{2/3} ≤ (p / c)^{2/3} ≤ (U / c)^{2/3}` and `1 ≤ p / R^4 ≤ p / c ≤ U / c`!)!

2. **`exists_polylog_ratio_semiprime_log_sum_le` (~65 lines)**:
   - Apply Step 1 + `exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths` (`T127.3`) at `R := Nat.floor ((p : ℝ) ^ (1 / 120 : ℝ))`:
     eventually `2 ≤ R`, `2 * R^2 ≤ L₀ = ⌊U₀ / (log p)^K⌋`, `U₀ ≤ (p / R^4)^{2/3}`, `Real.log (U₀ / L₀) ≤ (K + 1) * Real.log (Real.log p)`, `Real.log R ≥ (1 / 240) * Real.log p`, `R^6 * H / L₀ ≪ p^{1/20} * (log p)^K = o(H / log^2 p)`, `R^4 * U^{11/24} ≪ p^{59/120} = o(H / log^2 p)`, and multiply by `Real.log (q₁ * q₂) ≤ 2 * Real.log p`!

3. **`exists_balanced_semiprime_card_le_span_div_log` (~55 lines)**:
   - Apply Step 1 + `T127.3` at `R := Nat.floor ((p : ℝ) ^ (1 / 120 : ℝ))` and `L₀ := Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))`:
     eventually `Real.log (U₀ / L₀) ≤ Real.log p` (`so H * Real.log (U₀ / L₀) / (Real.log R)^2 ≤ 57600 * H / Real.log p`!), and all error terms are `O(p^{59/120}) = o(H / Real.log p)`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma nat_div_cast_eq_sub_fract (X d : ℕ) :
    ((X / d : ℕ) : ℝ) = (X : ℝ) / (d : ℝ) - Int.fract ((X : ℝ) / (d : ℝ)) := by
  rw [← Nat.floor_div_eq_div (K := ℝ) X d]
  have hnonneg : (0 : ℝ) ≤ (X : ℝ) / (d : ℝ) := by positivity
  rw [natCast_floor_eq_intCast_floor hnonneg, ← Int.self_sub_fract]

private lemma selberg_sq_eq_sum_lcm {lam : ℕ → ℕ → ℝ} {R m : ℕ} (hm : 1 ≤ m)
    (hlam_zero : ∀ d : ℕ, R < d → lam R d = 0) :
    (∑ d ∈ m.divisors, lam R d) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 R, ∑ d₂ ∈ Finset.Icc 1 R,
        if Nat.lcm d₁ d₂ ∣ m then lam R d₁ * lam R d₂ else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hsum_eq :
      ∑ d ∈ m.divisors, lam R d = ∑ d ∈ (Finset.Icc 1 R).filter (· ∣ m), lam R d := by
    rw [← Finset.sum_filter_add_sum_filter_not m.divisors (· ≤ R)]
    have hzero : ∑ d ∈ m.divisors.filter (fun d ↦ ¬ d ≤ R), lam R d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      exact hlam_zero d (by omega)
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdR⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hm
      exact ⟨⟨hd1, hdR⟩, hdvd⟩
    · rintro ⟨⟨_, hdR⟩, hdvd⟩
      exact ⟨⟨hdvd, hm0⟩, hdR⟩
  rw [hsum_eq, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  by_cases h1 : d₁ ∣ m
  · simp only [h1, ↓reduceIte, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    by_cases h2 : d₂ ∣ m <;> simp [Nat.lcm_dvd_iff, h1, h2]
  · simp only [h1, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
    simp [Nat.lcm_dvd_iff, h1]

private lemma sum_selberg_2d_expand {lam : ℕ → ℕ → ℝ} {R p U L₀ U₀ : ℕ}
    (hpU : p ≤ U) (hlam_zero : ∀ d : ℕ, R < d → lam R d = 0) :
    ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u),
        (∑ d ∈ u.divisors, lam R d) ^ 2 * (∑ d ∈ v.divisors, lam R d) ^ 2 =
      ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
          lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂ *
            (∑ u' ∈ Finset.Ioc (L₀ / Nat.lcm a₁ a₂) (U₀ / Nat.lcm a₁ a₂),
              (((U / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' -
                (p / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' : ℕ) : ℝ)) := by
  have h1 :
      ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u),
          (∑ d ∈ u.divisors, lam R d) ^ 2 * (∑ d ∈ v.divisors, lam R d) ^ 2 =
        ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u),
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            if Nat.lcm a₁ a₂ ∣ u then lam R a₁ * lam R a₂ else 0) *
          (∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
            if Nat.lcm b₁ b₂ ∣ v then lam R b₁ * lam R b₂ else 0) := by
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hu1 : 1 ≤ u := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hu).1)
    have hv1 : 1 ≤ v := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hv).1)
    rw [selberg_sq_eq_sum_lcm hu1 hlam_zero, selberg_sq_eq_sum_lcm hv1 hlam_zero]
  rw [h1]
  have h2 :
      ∀ u ∈ Finset.Ioc L₀ U₀,
        (∑ v ∈ Finset.Ioc (p / u) (U / u),
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            if Nat.lcm a₁ a₂ ∣ u then lam R a₁ * lam R a₂ else 0) *
          (∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
            if Nat.lcm b₁ b₂ ∣ v then lam R b₁ * lam R b₂ else 0)) =
        ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
            (if Nat.lcm a₁ a₂ ∣ u then lam R a₁ * lam R a₂ else 0) *
              ∑ v ∈ Finset.Ioc (p / u) (U / u),
                (if Nat.lcm b₁ b₂ ∣ v then lam R b₁ * lam R b₂ else 0) := by
    intro u _
    rw [← Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
  have ha₁_pos : 0 < a₁ := (Finset.mem_Icc.mp ha₁).1
  have ha₂_pos : 0 < a₂ := (Finset.mem_Icc.mp ha₂).1
  have hb₁_pos : 0 < b₁ := (Finset.mem_Icc.mp hb₁).1
  have hb₂_pos : 0 < b₂ := (Finset.mem_Icc.mp hb₂).1
  have ha_ge1 : 1 ≤ Nat.lcm a₁ a₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha₁_pos.ne' ha₂_pos.ne')
  have hb_ge1 : 1 ≤ Nat.lcm b₁ b₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hb₁_pos.ne' hb₂_pos.ne')
  set a := Nat.lcm a₁ a₂
  set b := Nat.lcm b₁ b₂
  have hid := card_overlapping_divisible_pairs_eq_sum_div_sub (L₀ := L₀) (U₀ := U₀)
    hpU ha_ge1 hb_ge1
  have hsum1 :
      (∑ u ∈ Finset.Ioc L₀ U₀,
        (if a ∣ u then lam R a₁ * lam R a₂ else 0) *
          ∑ v ∈ Finset.Ioc (p / u) (U / u), (if b ∣ v then lam R b₁ * lam R b₂ else 0)) =
      lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂ *
        ∑ u ∈ (Finset.Ioc L₀ U₀).filter (fun u ↦ a ∣ u),
          ∑ _v ∈ (Finset.Ioc (p / u) (U / u)).filter (fun v ↦ b ∣ v), (1 : ℝ) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hinner :
        ∀ u ∈ (Finset.Ioc L₀ U₀).filter (fun u ↦ a ∣ u),
          (lam R a₁ * lam R a₂) *
            ∑ v ∈ Finset.Ioc (p / u) (U / u), (if b ∣ v then lam R b₁ * lam R b₂ else 0) =
          (lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂) *
            ∑ _v ∈ (Finset.Ioc (p / u) (U / u)).filter (fun v ↦ b ∣ v), (1 : ℝ) := by
      intro u _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum1]
  congr 1
  have hcard_eq :
      (∑ u ∈ (Finset.Ioc L₀ U₀).filter (fun u ↦ a ∣ u),
        ∑ _v ∈ (Finset.Ioc (p / u) (U / u)).filter (fun v ↦ b ∣ v), (1 : ℝ)) =
      (((((Finset.Ioc L₀ U₀).filter (fun u ↦ a ∣ u)).sigma
        (fun u ↦ (Finset.Ioc (p / u) (U / u)).filter (fun v ↦ b ∣ v))).card : ℕ) : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [hcard_eq, hid, Nat.cast_sum]

private lemma abs_sum_inv_Ioc_sub_log_le_t130 {L₀ U₀ a : ℕ}
    (ha : 1 ≤ a) (haL : 2 * a ≤ L₀) (hLU : L₀ ≤ U₀) :
    |(∑ u' ∈ Finset.Ioc (L₀ / a) (U₀ / a), (1 : ℝ) / (u' : ℝ)) -
        Real.log ((U₀ : ℝ) / (L₀ : ℝ))| ≤
      6 * (a : ℝ) / (L₀ : ℝ) := by
  set N₁ := L₀ / a
  set N₂ := U₀ / a
  have ha_pos : 0 < a := by omega
  have hL₀_pos : 0 < L₀ := by omega
  have hU₀_pos : 0 < U₀ := by omega
  have hN₁_ge2 : 2 ≤ N₁ := (Nat.le_div_iff_mul_le ha_pos).mpr haL
  have hN₁_ge1 : 1 ≤ N₁ := by omega
  have hN₁₂ : N₁ ≤ N₂ := Nat.div_le_div_right hLU
  have hN₂_ge1 : 1 ≤ N₂ := le_trans hN₁_ge1 hN₁₂
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hL₀R_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
  have hU₀R_pos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast hU₀_pos
  have hN₁R_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_ge1
  have hN₂R_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂_ge1
  have hsum_split :
      (∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) =
        (∑ d ∈ Finset.Icc 1 N₂, (1 : ℝ) / (d : ℝ)) -
          (∑ d ∈ Finset.Icc 1 N₁, (1 : ℝ) / (d : ℝ)) := by
    have hdisj : Disjoint (Finset.Icc 1 N₁) (Finset.Ioc N₁ N₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1
      rw [Finset.mem_Ioc] at hx2
      omega
    have hunion : Finset.Icc 1 N₂ = Finset.Icc 1 N₁ ∪ Finset.Ioc N₁ N₂ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  have hEM₁ := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hN₁_ge1
  have hEM₂ := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hN₂_ge1
  have hharm_log :
      |(∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) -
          (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ))| ≤
        4 * (a : ℝ) / (L₀ : ℝ) := by
    rw [hsum_split]
    have htri :
        |((∑ d ∈ Finset.Icc 1 N₂, (1 : ℝ) / (d : ℝ)) -
            (∑ d ∈ Finset.Icc 1 N₁, (1 : ℝ) / (d : ℝ))) -
            (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ))| ≤
          |(∑ d ∈ Finset.Icc 1 N₂, (1 : ℝ) / (d : ℝ)) - Real.log (N₂ : ℝ) -
              Real.eulerMascheroniConstant| +
            |(∑ d ∈ Finset.Icc 1 N₁, (1 : ℝ) / (d : ℝ)) - Real.log (N₁ : ℝ) -
              Real.eulerMascheroniConstant| := by
      have hid :
          ((∑ d ∈ Finset.Icc 1 N₂, (1 : ℝ) / (d : ℝ)) -
              (∑ d ∈ Finset.Icc 1 N₁, (1 : ℝ) / (d : ℝ))) -
              (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ)) =
            ((∑ d ∈ Finset.Icc 1 N₂, (1 : ℝ) / (d : ℝ)) - Real.log (N₂ : ℝ) -
                Real.eulerMascheroniConstant) -
              ((∑ d ∈ Finset.Icc 1 N₁, (1 : ℝ) / (d : ℝ)) - Real.log (N₁ : ℝ) -
                Real.eulerMascheroniConstant) := by ring
      rw [hid]
      exact abs_sub _ _
    have hN₂_inv : 1 / (N₂ : ℝ) ≤ 1 / (N₁ : ℝ) :=
      one_div_le_one_div_of_le hN₁R_pos (by exact_mod_cast hN₁₂)
    have hL₀_le_2N₁a : (L₀ : ℝ) ≤ 2 * (N₁ : ℝ) * (a : ℝ) := by
      have hlt : L₀ < (N₁ + 1) * a := (Nat.div_lt_iff_lt_mul ha_pos).mp (Nat.lt_succ_self N₁)
      have hle : L₀ ≤ 2 * N₁ * a := by nlinarith only [hlt, hN₁_ge1]
      exact_mod_cast hle
    have h2N₁_le : 2 / (N₁ : ℝ) ≤ 4 * (a : ℝ) / (L₀ : ℝ) := by
      rw [div_le_div_iff₀ hN₁R_pos hL₀R_pos]
      linarith only [hL₀_le_2N₁a]
    have hsum_inv : 1 / (N₂ : ℝ) + 1 / (N₁ : ℝ) ≤ 2 / (N₁ : ℝ) := by
      have : 2 / (N₁ : ℝ) = 1 / (N₁ : ℝ) + 1 / (N₁ : ℝ) := by ring
      linarith only [hN₂_inv, this]
    linarith only [htri, hEM₁, hEM₂, hsum_inv, h2N₁_le]
  set x : ℝ := (a : ℝ) / (L₀ : ℝ)
  set y : ℝ := (a : ℝ) / (U₀ : ℝ)
  have hx_pos : 0 < x := div_pos haR_pos hL₀R_pos
  have hx_le : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_iff₀ hL₀R_pos]
    have h : 2 * (a : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast haL
    linarith only [h]
  have hy_pos : 0 < y := div_pos haR_pos hU₀R_pos
  have hy_le_x : y ≤ x := div_le_div_of_nonneg_left haR_pos.le hL₀R_pos (by exact_mod_cast hLU)
  have h1x_ge : 1 / 2 ≤ 1 - x := by linarith only [hx_le]
  have h1y_ge : 1 / 2 ≤ 1 - y := by linarith only [hy_le_x, h1x_ge]
  have h1x_pos : 0 < 1 - x := by linarith only [h1x_ge]
  have h1y_pos : 0 < 1 - y := by linarith only [h1y_ge]
  have hN₂_le : (N₂ : ℝ) ≤ (U₀ : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ haR_pos]
    exact_mod_cast Nat.div_mul_le_self U₀ a
  have hN₁_le : (N₁ : ℝ) ≤ (L₀ : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ haR_pos]
    exact_mod_cast Nat.div_mul_le_self L₀ a
  have hN₁_gt : ((L₀ : ℝ) / (a : ℝ)) * (1 - x) < (N₁ : ℝ) := by
    have hlt : L₀ < (N₁ + 1) * a := (Nat.div_lt_iff_lt_mul ha_pos).mp (Nat.lt_succ_self N₁)
    have hltR : (L₀ : ℝ) < ((N₁ : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hlt
    have hid : ((L₀ : ℝ) / (a : ℝ)) * (1 - x) = (L₀ : ℝ) / (a : ℝ) - 1 := by
      dsimp [x]
      field_simp [haR_pos.ne', hL₀R_pos.ne']
    rw [hid, sub_lt_iff_lt_add, div_lt_iff₀ haR_pos]
    linarith only [hltR]
  have hN₂_gt : ((U₀ : ℝ) / (a : ℝ)) * (1 - y) < (N₂ : ℝ) := by
    have hlt : U₀ < (N₂ + 1) * a := (Nat.div_lt_iff_lt_mul ha_pos).mp (Nat.lt_succ_self N₂)
    have hltR : (U₀ : ℝ) < ((N₂ : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hlt
    have hid : ((U₀ : ℝ) / (a : ℝ)) * (1 - y) = (U₀ : ℝ) / (a : ℝ) - 1 := by
      dsimp [y]
      field_simp [haR_pos.ne', hU₀R_pos.ne']
    rw [hid, sub_lt_iff_lt_add, div_lt_iff₀ haR_pos]
    linarith only [hltR]
  have hratio_upp : (N₂ : ℝ) / (N₁ : ℝ) ≤ ((U₀ : ℝ) / (L₀ : ℝ)) / (1 - x) := by
    have h1 : (N₂ : ℝ) / (N₁ : ℝ) ≤ ((U₀ : ℝ) / (a : ℝ)) / (((L₀ : ℝ) / (a : ℝ)) * (1 - x)) :=
      div_le_div₀ (by positivity) hN₂_le (by positivity) hN₁_gt.le
    have h2 : ((U₀ : ℝ) / (a : ℝ)) / (((L₀ : ℝ) / (a : ℝ)) * (1 - x)) =
        ((U₀ : ℝ) / (L₀ : ℝ)) / (1 - x) := by
      field_simp [haR_pos.ne', hL₀R_pos.ne', h1x_pos.ne']
    linarith only [h1, h2]
  have hratio_low : ((U₀ : ℝ) / (L₀ : ℝ)) * (1 - y) ≤ (N₂ : ℝ) / (N₁ : ℝ) := by
    have h1 : (((U₀ : ℝ) / (a : ℝ)) * (1 - y)) / ((L₀ : ℝ) / (a : ℝ)) ≤ (N₂ : ℝ) / (N₁ : ℝ) :=
      div_le_div₀ (by positivity) hN₂_gt.le hN₁R_pos hN₁_le
    have h2 : (((U₀ : ℝ) / (a : ℝ)) * (1 - y)) / ((L₀ : ℝ) / (a : ℝ)) =
        ((U₀ : ℝ) / (L₀ : ℝ)) * (1 - y) := by
      field_simp [haR_pos.ne', hL₀R_pos.ne']
    linarith only [h1, h2]
  have hlog_inv_1x : Real.log ((1 - x)⁻¹) ≤ 2 * x := by
    have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [h1x_pos.ne']
      ring
    have h3 : x / (1 - x) ≤ x / (1 / 2) :=
      div_le_div_of_nonneg_left hx_pos.le (by norm_num) h1x_ge
    have h4 : x / (1 / 2) = 2 * x := by ring
    linarith only [h1, h2, h3, h4]
  have hlog_inv_1y : Real.log ((1 - y)⁻¹) ≤ 2 * x := by
    have h1 : Real.log ((1 - y)⁻¹) ≤ (1 - y)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1y_pos)
    have h2 : (1 - y)⁻¹ - 1 = y / (1 - y) := by
      field_simp [h1y_pos.ne']
      ring
    have h3 : y / (1 - y) ≤ y / (1 / 2) :=
      div_le_div_of_nonneg_left hy_pos.le (by norm_num) h1y_ge
    have h4 : y / (1 / 2) = 2 * y := by ring
    linarith only [h1, h2, h3, h4, hy_le_x]
  have hlog_diff_abs :
      |Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) - Real.log ((U₀ : ℝ) / (L₀ : ℝ))| ≤
        2 * (a : ℝ) / (L₀ : ℝ) := by
    rw [← Real.log_div hN₂R_pos.ne' hN₁R_pos.ne']
    have hupp : Real.log ((N₂ : ℝ) / (N₁ : ℝ)) - Real.log ((U₀ : ℝ) / (L₀ : ℝ)) ≤ 2 * x := by
      have h1 : Real.log ((N₂ : ℝ) / (N₁ : ℝ)) ≤ Real.log (((U₀ : ℝ) / (L₀ : ℝ)) / (1 - x)) :=
        Real.log_le_log (by positivity) hratio_upp
      rw [Real.log_div (by positivity) h1x_pos.ne'] at h1
      have h2 : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := (Real.log_inv (1 - x)).symm
      linarith only [h1, h2, hlog_inv_1x]
    have hlow : -(2 * x) ≤ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) - Real.log ((U₀ : ℝ) / (L₀ : ℝ)) := by
      have h1 : Real.log (((U₀ : ℝ) / (L₀ : ℝ)) * (1 - y)) ≤ Real.log ((N₂ : ℝ) / (N₁ : ℝ)) :=
        Real.log_le_log (by positivity) hratio_low
      rw [Real.log_mul (by positivity) h1y_pos.ne'] at h1
      have h2 : Real.log (1 - y) = -Real.log ((1 - y)⁻¹) := by rw [Real.log_inv]; ring
      linarith only [h1, h2, hlog_inv_1y]
    have h2x : 2 * x = 2 * (a : ℝ) / (L₀ : ℝ) := by dsimp [x]; ring
    rw [← h2x]
    exact abs_le.mpr ⟨hlow, hupp⟩
  have htri :
      |(∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) - Real.log ((U₀ : ℝ) / (L₀ : ℝ))| ≤
        |(∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) -
            (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ))| +
          |Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) - Real.log ((U₀ : ℝ) / (L₀ : ℝ))| := by
    have hid :
        (∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) - Real.log ((U₀ : ℝ) / (L₀ : ℝ)) =
          ((∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) -
              (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ))) +
            (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) - Real.log ((U₀ : ℝ) / (L₀ : ℝ))) := by ring
    rw [hid]
    exact abs_add_le _ _
  have h42 : 4 * (a : ℝ) / (L₀ : ℝ) + 2 * (a : ℝ) / (L₀ : ℝ) = 6 * (a : ℝ) / (L₀ : ℝ) := by ring
  linarith only [htri, hharm_log, hlog_diff_abs, h42]

private lemma pair_err_bound_t130 {p U H R L₀ U₀ a b : ℕ} {C_s : ℝ}
    (hCs_pos : 0 < C_s)
    (hsaw : ∀ X A B : ℕ, 1 ≤ X → (B : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) →
      |∑ d ∈ Finset.Ioc A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        C_s * (X : ℝ) ^ (11 / 24 : ℝ))
    (hp_le_U : p ≤ U) (hU_eq : U = p + H) (hLU : L₀ ≤ U₀)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha_le : a ≤ R ^ 2) (hc_le : a * b ≤ R ^ 4)
    (hRL : 2 * R ^ 2 ≤ L₀) (hpR4 : 1 ≤ p / R ^ 4)
    (hscale : (U₀ : ℝ) ≤ ((p / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) :
    |(∑ u' ∈ Finset.Ioc (L₀ / a) (U₀ / a),
        (((U / (a * b)) / u' - (p / (a * b)) / u' : ℕ) : ℝ)) -
      ((H : ℝ) / ((a * b : ℕ) : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ))| ≤
      Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 +
        6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) +
        2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ) := by
  set c := a * b
  set N₁ := L₀ / a
  set N₂ := U₀ / a
  have hc1 : 1 ≤ c := Nat.mul_pos ha1 hb1
  have haL : 2 * a ≤ L₀ := le_trans (Nat.mul_le_mul_left 2 ha_le) hRL
  have hL₀_pos : 0 < L₀ := by omega
  have hL₀R_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
  have hcR_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hM₂_bd := abs_sum_inv_Ioc_sub_log_le_t130 ha1 haL hLU
  set M₂ := ∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)
  have hlog_nonneg : 0 ≤ Real.log ((U₀ : ℝ) / (L₀ : ℝ)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hL₀R_pos]
    exact_mod_cast hLU
  have h6a_le_6R2 : 6 * (a : ℝ) / (L₀ : ℝ) ≤ 6 * (R : ℝ) ^ 2 / (L₀ : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hL₀R_pos.le
    have haR2 : (a : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast ha_le
    linarith only [haR2]
  have h6R2_le_3 : 6 * (R : ℝ) ^ 2 / (L₀ : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hL₀R_pos]
    have hRLR : 2 * (R : ℝ) ^ 2 ≤ (L₀ : ℝ) := by exact_mod_cast hRL
    linarith only [hRLR]
  have hM₂_abs : |M₂| ≤ Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 := by
    have htri : |M₂| ≤ |M₂ - Real.log ((U₀ : ℝ) / (L₀ : ℝ))| + |Real.log ((U₀ : ℝ) / (L₀ : ℝ))| := by
      calc
        |M₂| = |(M₂ - Real.log ((U₀ : ℝ) / (L₀ : ℝ))) + Real.log ((U₀ : ℝ) / (L₀ : ℝ))| := by
          ring_nf
        _ ≤ |M₂ - Real.log ((U₀ : ℝ) / (L₀ : ℝ))| + |Real.log ((U₀ : ℝ) / (L₀ : ℝ))| := abs_add_le _ _
    rw [abs_of_nonneg hlog_nonneg] at htri
    linarith only [htri, hM₂_bd, h6a_le_6R2, h6R2_le_3]
  have hsum_id :
      (∑ u' ∈ Finset.Ioc N₁ N₂, (((U / c) / u' - (p / c) / u' : ℕ) : ℝ)) =
        (((U / c : ℕ) : ℝ) - ((p / c : ℕ) : ℝ)) * M₂ -
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) +
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) := by
    have hterm :
        ∀ u' ∈ Finset.Ioc N₁ N₂,
          (((U / c) / u' - (p / c) / u' : ℕ) : ℝ) =
            (((U / c : ℕ) : ℝ) - ((p / c : ℕ) : ℝ)) * ((1 : ℝ) / (u' : ℝ)) -
              (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2) +
              (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2) := by
      intro u' _
      rw [Nat.cast_sub (Nat.div_le_div_right (Nat.div_le_div_right hp_le_U))]
      rw [nat_div_cast_eq_sub_fract (U / c) u', nat_div_cast_eq_sub_fract (p / c) u']
      ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [M₂]
  set M₁ := ((U / c : ℕ) : ℝ) - ((p / c : ℕ) : ℝ)
  have hM₁_bd : |M₁ - (H : ℝ) / (c : ℝ)| ≤ 1 := by
    dsimp [M₁]
    rw [nat_div_cast_eq_sub_fract U c, nat_div_cast_eq_sub_fract p c]
    have hid :
        ((U : ℝ) / (c : ℝ) - Int.fract ((U : ℝ) / (c : ℝ))) -
            ((p : ℝ) / (c : ℝ) - Int.fract ((p : ℝ) / (c : ℝ))) - (H : ℝ) / (c : ℝ) =
          Int.fract ((p : ℝ) / (c : ℝ)) - Int.fract ((U : ℝ) / (c : ℝ)) := by
      have hUp : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      rw [hUp]
      ring
    rw [hid]
    have hfp0 : 0 ≤ Int.fract ((p : ℝ) / (c : ℝ)) := Int.fract_nonneg _
    have hfp1 : Int.fract ((p : ℝ) / (c : ℝ)) < 1 := Int.fract_lt_one _
    have hfU0 : 0 ≤ Int.fract ((U : ℝ) / (c : ℝ)) := Int.fract_nonneg _
    have hfU1 : Int.fract ((U : ℝ) / (c : ℝ)) < 1 := Int.fract_lt_one _
    exact abs_le.mpr ⟨by linarith only [hfp0, hfU1], by linarith only [hfp1, hfU0]⟩
  have hmain_err :
      |M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ))| ≤
        Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 + 6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) := by
    have hid :
        M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) =
          (M₁ - (H : ℝ) / (c : ℝ)) * M₂ +
            ((H : ℝ) / (c : ℝ)) * (M₂ - Real.log ((U₀ : ℝ) / (L₀ : ℝ))) := by ring
    rw [hid]
    have h1 : |(M₁ - (H : ℝ) / (c : ℝ)) * M₂| ≤ Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 := by
      rw [abs_mul]
      have hm := mul_le_mul hM₁_bd hM₂_abs (abs_nonneg _) zero_le_one
      linarith only [hm]
    have h2 : |((H : ℝ) / (c : ℝ)) * (M₂ - Real.log ((U₀ : ℝ) / (L₀ : ℝ)))| ≤
        6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hHc : (H : ℝ) / (c : ℝ) ≤ (H : ℝ) := div_le_self (by positivity) (by exact_mod_cast hc1)
      have hm := mul_le_mul hHc (le_trans hM₂_bd h6a_le_6R2) (abs_nonneg _) (by positivity)
      have hrew : (H : ℝ) * (6 * (R : ℝ) ^ 2 / (L₀ : ℝ)) =
          6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) := by ring
      linarith only [hm, hrew]
    exact le_trans (abs_add_le _ _) (by linarith only [h1, h2])
  have hpR4_le_pc : p / R ^ 4 ≤ p / c := Nat.div_le_div_left hc_le hc1
  have hpc_ge1 : 1 ≤ p / c := le_trans hpR4 hpR4_le_pc
  have hUc_ge1 : 1 ≤ U / c := le_trans hpc_ge1 (Nat.div_le_div_right hp_le_U)
  have hN₂_le_U₀ : (N₂ : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast Nat.div_le_self U₀ a
  have hN₂_rpow_p : (N₂ : ℝ) ≤ ((p / c : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    refine le_trans hN₂_le_U₀ (le_trans hscale (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)))
    exact_mod_cast hpR4_le_pc
  have hN₂_rpow_U : (N₂ : ℝ) ≤ ((U / c : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    refine le_trans hN₂_rpow_p (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    exact_mod_cast Nat.div_le_div_right hp_le_U
  have hsaw_U := hsaw (U / c) N₁ N₂ hUc_ge1 hN₂_rpow_U
  have hsaw_p := hsaw (p / c) N₁ N₂ hpc_ge1 hN₂_rpow_p
  have hUc_le_U : ((U / c : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.div_le_self U c
  have hpc_le_U : ((p / c : ℕ) : ℝ) ≤ (U : ℝ) := by
    exact_mod_cast le_trans (Nat.div_le_self p c) hp_le_U
  have hsaw_U_le :
      |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| ≤
        C_s * (U : ℝ) ^ (11 / 24 : ℝ) :=
    le_trans hsaw_U (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hUc_le_U (by norm_num)) hCs_pos.le)
  have hsaw_p_le :
      |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| ≤
        C_s * (U : ℝ) ^ (11 / 24 : ℝ) :=
    le_trans hsaw_p (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hpc_le_U (by norm_num)) hCs_pos.le)
  rw [hsum_id]
  have hid :
      (M₁ * M₂ -
          ∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2) +
          ∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) -
          ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) =
        (M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ))) -
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) +
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) := by ring
  rw [hid]
  have htri1 :
      |(M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ))) -
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) +
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2))| ≤
        |(M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ))) -
            (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2))| +
          |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| :=
    abs_add_le _ _
  have htri2 :
      |(M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ))) -
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2))| ≤
        |M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ))| +
          |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| :=
    abs_sub _ _
  linarith only [htri1, htri2, hmain_err, hsaw_U_le, hsaw_p_le]

/-- **T130.1 (General `(L₀, U₀]` 2D Selberg + `O(X^{11/24})` Sawtooth Semiprime Sieve)**:
Bounds the prime-pair count across any sub-`√U_n` band `(L₀, U₀]` with `2 * R^2 ≤ L₀` and `U₀ ≤ (p_n / R^4)^{2/3}`. -/
theorem card_prime_mul_mem_counterexampleInterval_Ioc_le
    {C_s : ℝ} (hCs_pos : 0 < C_s)
    (hsaw : ∀ X A B : ℕ, 1 ≤ X → (B : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) →
      |∑ d ∈ Finset.Ioc A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        C_s * (X : ℝ) ^ (11 / 24 : ℝ))
    {n R L₀ U₀ : ℕ} (hp7 : 7 ≤ nthPrime n) (hR : 2 ≤ R)
    (hRL : 2 * R ^ 2 ≤ L₀) (hLU : L₀ ≤ U₀) (hU₀ : U₀ ≤ Nat.sqrt (counterexampleUpper n))
    (hpR4 : 1 ≤ nthPrime n / R ^ 4)
    (hscale : (U₀ : ℝ) ≤ ((nthPrime n / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) :
    (∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
      (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
      (andricaSpan n : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 +
        (R : ℝ) ^ 4 *
          (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 +
            6 * (R : ℝ) ^ 2 * (andricaSpan n : ℝ) / (L₀ : ℝ) +
            2 * C_s * (counterexampleUpper n : ℝ) ^ (11 / 24 : ℝ)) := by
  set p := nthPrime n
  set H := andricaSpan n
  set U := counterexampleUpper n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hH_le_1_add : (H : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    change ((1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ)
    push_cast
    linarith only [hfl]
  have hH_le_p : H ≤ p := by
    have hp7R : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    have hsq_lt : (2 * Real.sqrt (p : ℝ)) ^ 2 < ((p : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_pos.le]
      nlinarith only [hp7R]
    have h2s_lt : 2 * Real.sqrt (p : ℝ) < (p : ℝ) - 1 := by
      nlinarith only [hsq_lt, hp7R, Real.sqrt_nonneg (p : ℝ)]
    have hH_lt : (H : ℝ) < (p : ℝ) := by linarith only [hH_le_1_add, h2s_lt]
    exact (Nat.cast_lt.mp hH_lt).le
  have hU_le_2p : U ≤ 2 * p := by omega
  have hR1 : 1 ≤ R := by omega
  have hL₀_ge8 : 8 ≤ L₀ := by
    have hR2 : 4 ≤ R ^ 2 := by nlinarith only [hR]
    omega
  have hU₀_ge1 : 1 ≤ U₀ := by omega
  have hR2_le_div : R ^ 2 ≤ p / U₀ := by
    have hU₀_sq : U₀ * U₀ ≤ U := by
      have h1 : U₀ ^ 2 ≤ (Nat.sqrt U) ^ 2 := Nat.pow_le_pow_left hU₀ 2
      have h2 : (Nat.sqrt U) ^ 2 ≤ U := Nat.sqrt_le' U
      nlinarith only [h1, h2]
    have hprod : 2 * (R ^ 2 * U₀) ≤ 2 * p := by
      have h1 : 2 * R ^ 2 * U₀ ≤ U₀ * U₀ := Nat.mul_le_mul_right U₀ (le_trans hRL hLU)
      linarith only [h1, hU₀_sq, hU_le_2p]
    exact (Nat.le_div_iff_mul_le hU₀_ge1).mpr (by omega)
  have hR_lt_R2 : R < R ^ 2 := by nlinarith only [hR]
  have hR_lt_2R2 : R < 2 * R ^ 2 := by omega
  obtain ⟨_, hlam_zero, hlam_sifted⟩ := selbergWeight_one_support_and_sifted hR1
  have hlam_abs := abs_selbergWeight_le_one hR1
  obtain ⟨hq_eq, hq_le⟩ := sum_selbergWeight_div_lcm_eq_and_le_inv_log hR
  have hsel_nonneg : 0 ≤ ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
      selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) := by
    rw [hq_eq]
    have := (selbergSumJ_ge_one_and_log_le hR1).1
    positivity
  have hsel_le : ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
      selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) ≤ 1 / Real.log (R : ℝ) := by
    linarith only [hq_eq, hq_le]
  set S₁ := (Finset.Ioc L₀ U₀).filter Nat.Prime
  set S₂ : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime
  have hcard_le_selberg :
      (∑ q₁ ∈ S₁, ((S₂ q₁).card : ℝ)) ≤
        ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u),
          (∑ d ∈ u.divisors, selbergWeight R d) ^ 2 * (∑ d ∈ v.divisors, selbergWeight R d) ^ 2 := by
    have hcard_eq :
        (∑ q₁ ∈ S₁, ((S₂ q₁).card : ℝ)) =
          ∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂ q₁,
            (∑ d ∈ q₁.divisors, selbergWeight R d) ^ 2 *
              (∑ d ∈ q₂.divisors, selbergWeight R d) ^ 2 := by
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      have hq₁_f := Finset.mem_filter.mp hq₁
      have hq₁_p : q₁.Prime := hq₁_f.2
      have hq₁_ioc := Finset.mem_Ioc.mp hq₁_f.1
      have hR_lt_q₁ : R < q₁ := lt_trans (lt_of_lt_of_le hR_lt_2R2 hRL) hq₁_ioc.1
      have hq₁_sq : (∑ d ∈ q₁.divisors, selbergWeight R d) ^ 2 = 1 := by
        refine hlam_sifted q₁ hq₁_p.pos fun r hr _ hdvd ↦ ?_
        rcases (Nat.dvd_prime hq₁_p).mp hdvd with rfl | rfl
        · exact hr.ne_one rfl
        · omega
      have hinner :
          ∑ q₂ ∈ S₂ q₁,
            (∑ d ∈ q₁.divisors, selbergWeight R d) ^ 2 *
              (∑ d ∈ q₂.divisors, selbergWeight R d) ^ 2 =
            ∑ _q₂ ∈ S₂ q₁, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
        have hq₂_f := Finset.mem_filter.mp hq₂
        have hq₂_p : q₂.Prime := hq₂_f.2
        have hq₂_ioc := Finset.mem_Ioc.mp hq₂_f.1
        have hR2_le_pq₁ : R ^ 2 ≤ p / q₁ := le_trans hR2_le_div (Nat.div_le_div_left hq₁_ioc.2 hq₁_p.pos)
        have hR_lt_q₂ : R < q₂ := lt_trans (lt_of_lt_of_le hR_lt_R2 hR2_le_pq₁) hq₂_ioc.1
        have hq₂_sq : (∑ d ∈ q₂.divisors, selbergWeight R d) ^ 2 = 1 := by
          refine hlam_sifted q₂ hq₂_p.pos fun r hr _ hdvd ↦ ?_
          rcases (Nat.dvd_prime hq₂_p).mp hdvd with rfl | rfl
          · exact hr.ne_one rfl
          · omega
        rw [hq₁_sq, hq₂_sq, mul_one]
      rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    calc
      ∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂ q₁,
          (∑ d ∈ q₁.divisors, selbergWeight R d) ^ 2 *
            (∑ d ∈ q₂.divisors, selbergWeight R d) ^ 2
          ≤ ∑ q₁ ∈ S₁, ∑ v ∈ Finset.Ioc (p / q₁) (U / q₁),
              (∑ d ∈ q₁.divisors, selbergWeight R d) ^ 2 *
                (∑ d ∈ v.divisors, selbergWeight R d) ^ 2 := by
            refine Finset.sum_le_sum fun q₁ _ ↦ ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u),
            (∑ d ∈ u.divisors, selbergWeight R d) ^ 2 *
              (∑ d ∈ v.divisors, selbergWeight R d) ^ 2 := by
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [sum_selberg_2d_expand hp_le_U hlam_zero] at hcard_le_selberg
  set S_main : ℝ :=
    ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
      ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
        selbergWeight R a₁ * selbergWeight R a₂ * selbergWeight R b₁ * selbergWeight R b₂ *
          (((H : ℝ) / ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)))
  set S_err : ℝ :=
    ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
      ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
        selbergWeight R a₁ * selbergWeight R a₂ * selbergWeight R b₁ * selbergWeight R b₂ *
          ((∑ u' ∈ Finset.Ioc (L₀ / Nat.lcm a₁ a₂) (U₀ / Nat.lcm a₁ a₂),
            (((U / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' -
              (p / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' : ℕ) : ℝ)) -
            ((H : ℝ) / ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ)) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)))
  have hsplit_sum :
      (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
          selbergWeight R a₁ * selbergWeight R a₂ * selbergWeight R b₁ * selbergWeight R b₂ *
            (∑ u' ∈ Finset.Ioc (L₀ / Nat.lcm a₁ a₂) (U₀ / Nat.lcm a₁ a₂),
              (((U / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' -
                (p / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' : ℕ) : ℝ))) =
        S_main + S_err := by
    dsimp [S_main, S_err]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
      Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    ring
  have hmain_bound :
      S_main ≤ (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 := by
    set selSum : ℝ :=
      ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)
    have hS_main_eq : S_main = (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) * (selSum * selSum) := by
      dsimp [S_main, selSum]
      have hinner :
          ∀ a₁ a₂ : ℕ,
            (∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
              selbergWeight R a₁ * selbergWeight R a₂ * selbergWeight R b₁ * selbergWeight R b₂ *
                (((H : ℝ) / ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ)) *
                  Real.log ((U₀ : ℝ) / (L₀ : ℝ)))) =
            ((H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) *
                (selbergWeight R a₁ * selbergWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ))) *
              (∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
                selbergWeight R b₁ * selbergWeight R b₂ / (Nat.lcm b₁ b₂ : ℝ)) := by
        intro a₁ a₂
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        push_cast
        ring
      simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hS_main_eq]
    have hsel_sq : selSum * selSum ≤ (1 / Real.log (R : ℝ)) ^ 2 := by
      have h1 : selSum * selSum ≤ (1 / Real.log (R : ℝ)) * (1 / Real.log (R : ℝ)) :=
        mul_le_mul hsel_le hsel_le hsel_nonneg (by positivity)
      have h2 : (1 / Real.log (R : ℝ)) * (1 / Real.log (R : ℝ)) = (1 / Real.log (R : ℝ)) ^ 2 := by ring
      linarith only [h1, h2]
    have hlog_nonneg : 0 ≤ Real.log ((U₀ : ℝ) / (L₀ : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by exact_mod_cast (by omega : 0 < L₀))]
      exact_mod_cast hLU
    have hHlog_nonneg : 0 ≤ (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) := by positivity
    calc
      (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) * (selSum * selSum)
          ≤ (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) * (1 / Real.log (R : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsel_sq hHlog_nonneg
      _ = (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 := by ring
  set ErrBd : ℝ :=
    Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 +
      6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) +
      2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)
  have hS_err_le : S_err ≤ (R : ℝ) ^ 4 * ErrBd := by
    have habs :
        |S_err| ≤
          ∑ _a₁ ∈ Finset.Icc 1 R, ∑ _a₂ ∈ Finset.Icc 1 R,
            ∑ _b₁ ∈ Finset.Icc 1 R, ∑ _b₂ ∈ Finset.Icc 1 R, ErrBd := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₁ ha₁ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₂ ha₂ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b₁ hb₁ ↦ ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b₂ hb₂ ↦ ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have hlam_prod :
          |selbergWeight R a₁| * |selbergWeight R a₂| * |selbergWeight R b₁| *
            |selbergWeight R b₂| ≤ 1 := by
        have ha1 := hlam_abs a₁
        have ha2 := hlam_abs a₂
        have hb1 := hlam_abs b₁
        have hb2 := hlam_abs b₂
        have h12 : |selbergWeight R a₁| * |selbergWeight R a₂| ≤ 1 := by
          have h := mul_le_mul ha1 ha2 (abs_nonneg _) zero_le_one
          linarith only [h]
        have h123 : |selbergWeight R a₁| * |selbergWeight R a₂| * |selbergWeight R b₁| ≤ 1 := by
          have h := mul_le_mul h12 hb1 (abs_nonneg _) zero_le_one
          linarith only [h]
        have h := mul_le_mul h123 hb2 (abs_nonneg _) zero_le_one
        linarith only [h]
      have ha₁_mem := Finset.mem_Icc.mp ha₁
      have ha₂_mem := Finset.mem_Icc.mp ha₂
      have hb₁_mem := Finset.mem_Icc.mp hb₁
      have hb₂_mem := Finset.mem_Icc.mp hb₂
      have ha1 : 1 ≤ Nat.lcm a₁ a₂ :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hb1 : 1 ≤ Nat.lcm b₁ b₂ :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have ha_le_R2 : Nat.lcm a₁ a₂ ≤ R ^ 2 := by
        have hdvd : Nat.lcm a₁ a₂ ∣ a₁ * a₂ := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
        have hle : Nat.lcm a₁ a₂ ≤ a₁ * a₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
        have hmul : a₁ * a₂ ≤ R * R := Nat.mul_le_mul ha₁_mem.2 ha₂_mem.2
        nlinarith only [hle, hmul]
      have hb_le_R2 : Nat.lcm b₁ b₂ ≤ R ^ 2 := by
        have hdvd : Nat.lcm b₁ b₂ ∣ b₁ * b₂ := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
        have hle : Nat.lcm b₁ b₂ ≤ b₁ * b₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
        have hmul : b₁ * b₂ ≤ R * R := Nat.mul_le_mul hb₁_mem.2 hb₂_mem.2
        nlinarith only [hle, hmul]
      have hc_le_R4 : Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ ≤ R ^ 4 := by
        have h1 : Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ ≤ R ^ 2 * R ^ 2 :=
          Nat.mul_le_mul ha_le_R2 hb_le_R2
        have h2 : R ^ 2 * R ^ 2 = R ^ 4 := by ring
        omega
      have hper := pair_err_bound_t130 hCs_pos hsaw hp_le_U hU_eq hLU ha1 hb1
        ha_le_R2 hc_le_R4 hRL hpR4 hscale
      have hmul := mul_le_mul hlam_prod hper (abs_nonneg _) zero_le_one
      linarith only [hmul]
    have hconst :
        (∑ _a₁ ∈ Finset.Icc 1 R, ∑ _a₂ ∈ Finset.Icc 1 R,
          ∑ _b₁ ∈ Finset.Icc 1 R, ∑ _b₂ ∈ Finset.Icc 1 R, ErrBd) = (R : ℝ) ^ 4 * ErrBd := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    exact le_trans (le_abs_self S_err) (habs.trans_eq hconst)
  linarith only [hcard_le_selberg, hsplit_sum, hmain_bound, hS_err_le]

private lemma large_p_selberg_setup {n : ℕ}
    (hp_large : (2 : ℝ) ^ (480 : ℝ) ≤ (nthPrime n : ℝ)) :
    let p := nthPrime n
    let H := andricaSpan n
    let U := counterexampleUpper n
    let U₀ := Nat.sqrt U
    let R := Nat.floor ((p : ℝ) ^ (1 / 120 : ℝ))
    7 ≤ p ∧ U = p + H ∧ p ≤ U ∧ U ≤ 2 * p ∧
      2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ∧ (H : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 2 : ℝ) ∧
      2 ≤ R ∧ (R : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) ∧
      (1 / 240 : ℝ) * Real.log (p : ℝ) ≤ Real.log (R : ℝ) ∧
      (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (U₀ : ℝ) ∧ (U₀ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) ∧
      1 ≤ p / R ^ 4 ∧ (U₀ : ℝ) ≤ ((p / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ∧
      Real.log (U : ℝ) ≤ 2 * Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ 240 * (p : ℝ) ^ (1 / 240 : ℝ) ∧
      (Real.log (p : ℝ)) ^ 2 ≤ 57600 * (p : ℝ) ^ (1 / 120 : ℝ) ∧
      1 ≤ Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
  intro p H U U₀ R
  change (2 : ℝ) ^ (480 : ℝ) ≤ (p : ℝ) at hp_large
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_large
  have h2_7 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hp_ge_128 : (128 : ℝ) ≤ (p : ℝ) := by
    have h1 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact le_trans (le_trans h2_7.symm.le h1) hp_large
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := le_trans (by norm_num) hp_ge_128
  have hp7 : 7 ≤ p := (Nat.cast_le (α := ℝ)).mp (le_trans (by norm_num) hp_ge_128)
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hsqrt_p_eq : Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (p : ℝ)
  have h2sqrt_lt_H : 2 * Real.sqrt (p : ℝ) < (H : ℝ) := by
    have hfl : 2 * Real.sqrt (p : ℝ) < (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    change 2 * Real.sqrt (p : ℝ) < ((1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ)
    push_cast
    linarith only [hfl]
  have h2rpow_le_H : 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    rw [← hsqrt_p_eq]
    exact h2sqrt_lt_H.le
  have hH_le_1_add : (H : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    change ((1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ)
    push_cast
    linarith only [hfl]
  have hsqrt_ge_2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast (by omega : 4 ≤ p)
  have hH_le_3rpow : (H : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← hsqrt_p_eq]
    linarith only [hH_le_1_add, hsqrt_ge_2]
  have hH_le_p : H ≤ p := by
    have hp7R : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    have hsq_lt : (2 * Real.sqrt (p : ℝ)) ^ 2 < ((p : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_pos.le]
      nlinarith only [hp7R]
    have h2s_lt : 2 * Real.sqrt (p : ℝ) < (p : ℝ) - 1 := by
      nlinarith only [hsq_lt, hp7R, Real.sqrt_nonneg (p : ℝ)]
    have hH_lt : (H : ℝ) < (p : ℝ) := by linarith only [hH_le_1_add, h2s_lt]
    exact (Nat.cast_lt.mp hH_lt).le
  have hU_le_2p : U ≤ 2 * p := by omega
  have hp120_ge16 : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (1 / 120 : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (480 * (1 / 120) : ℝ) = 16 := by
      rw [show (480 * (1 / 120) : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith only [h1, h2]
  have hR16 : 16 ≤ R := Nat.le_floor hp120_ge16
  have hR2 : 2 ≤ R := by omega
  have hR_le : (R : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) := Nat.floor_le (by positivity)
  have hp240_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ (1 / 240 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (1 / 240 : ℝ) ≤ (p : ℝ) ^ (1 / 240 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (480 * (1 / 240) : ℝ) = 4 := by
      rw [show (480 * (1 / 240) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith only [h1, h2]
  have hp240_sq : ((p : ℝ) ^ (1 / 240 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 120 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hp240_le_R : (p : ℝ) ^ (1 / 240 : ℝ) ≤ (R : ℝ) := by
    have hfl : (p : ℝ) ^ (1 / 120 : ℝ) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith only [hp240_ge4, hp240_sq, hfl]
  have hlogR_ge : (1 / 240 : ℝ) * Real.log (p : ℝ) ≤ Real.log (R : ℝ) := by
    have h1 : Real.log ((p : ℝ) ^ (1 / 240 : ℝ)) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by positivity) hp240_le_R
    rwa [Real.log_rpow hp_pos] at h1
  have hp_ge_16 : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith only [h1, h2, h2_7]
  have hp29_60_ge : (100 : ℝ) ≤ (p : ℝ) ^ (29 / 60 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (29 / 60 : ℝ) ≤ (p : ℝ) ^ (29 / 60 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (29 / 60) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith only [h1, h2, h2_7]
  have hp13_90_ge : (4 : ℝ) ≤ (p : ℝ) ^ (13 / 90 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (13 / 90 : ℝ) ≤ (p : ℝ) ^ (13 / 90 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (13 / 90) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith only [h1, h2, h2_7]
  have hU₀_low : (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (U₀ : ℝ) := by
    have hsqrtp_le_U : Real.sqrt (p : ℝ) ≤ Real.sqrt (U : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hp_le_U)
    have hlt : (U : ℝ) < ((U₀ : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' U
    have hsqrt_lt : Real.sqrt (U : ℝ) < (U₀ : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).mpr hlt
    linarith only [hsqrtp_le_U, hsqrt_lt, hsqrt_p_eq, hp_ge_16]
  have hU₀_upp : (U₀ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    have hU₀_le : (U₀ : ℝ) ≤ Real.sqrt (U : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' U)
    have hsqrtU_le : Real.sqrt (U : ℝ) ≤ Real.sqrt (2 * (p : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hU_le_2p)
    have hsqrt2p_le : Real.sqrt (2 * (p : ℝ)) ≤ 2 * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith only [h2_le, Real.sqrt_nonneg (p : ℝ)]
    linarith only [hU₀_le, hsqrtU_le, hsqrt2p_le, hsqrt_p_eq]
  have hR4_le : ((R ^ 4 : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / 30 : ℝ) := by
    have h1 : ((R ^ 4 : ℕ) : ℝ) = (R : ℝ) ^ (4 : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast (R : ℝ) 4]
      norm_num
    rw [h1]
    calc
      (R : ℝ) ^ (4 : ℝ) ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hR_le (by norm_num)
      _ = (p : ℝ) ^ (1 / 30 : ℝ) := by
        rw [← Real.rpow_mul hp_pos.le]
        norm_num
  have hR4_pos : 0 < R ^ 4 := pow_pos (by omega : 0 < R) 4
  have hpR4_low : (1 / 2 : ℝ) * (p : ℝ) ^ (29 / 30 : ℝ) ≤ ((p / R ^ 4 : ℕ) : ℝ) := by
    have h1 : (p : ℝ) / ((R ^ 4 : ℕ) : ℝ) - 1 < ((p / R ^ 4 : ℕ) : ℝ) := by
      have hlt : p < (p / R ^ 4 + 1) * R ^ 4 :=
        (Nat.div_lt_iff_lt_mul hR4_pos).mp (Nat.lt_succ_self _)
      have hltR : (p : ℝ) < (((p / R ^ 4 : ℕ) : ℝ) + 1) * ((R ^ 4 : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      linarith only [hltR]
    have h2 : (p : ℝ) ^ (29 / 30 : ℝ) ≤ (p : ℝ) / ((R ^ 4 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        (p : ℝ) ^ (29 / 30 : ℝ) * ((R ^ 4 : ℕ) : ℝ)
            ≤ (p : ℝ) ^ (29 / 30 : ℝ) * (p : ℝ) ^ (1 / 30 : ℝ) :=
              mul_le_mul_of_nonneg_left hR4_le (by positivity)
        _ = (p : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          have : (29 / 30 + 1 / 30 : ℝ) = 1 := by norm_num
          rw [this, Real.rpow_one]
    have h29_ge100 : (100 : ℝ) ≤ (p : ℝ) ^ (29 / 30 : ℝ) :=
      le_trans hp29_60_ge (Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num))
    linarith only [h1, h2, h29_ge100]
  have hpR4 : 1 ≤ p / R ^ 4 := by
    have h29_ge100 : (100 : ℝ) ≤ (p : ℝ) ^ (29 / 30 : ℝ) :=
      le_trans hp29_60_ge (Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num))
    have h1 : (1 : ℝ) < ((p / R ^ 4 : ℕ) : ℝ) := by linarith only [hpR4_low, h29_ge100]
    exact (Nat.cast_lt.mp h1).le
  have hscale : (U₀ : ℝ) ≤ ((p / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    have hrhs : 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) * (p : ℝ) ^ (29 / 30 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp_pos.le]
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (2 / 3 : ℝ) ≤ 1)
        simpa using h
      have hexp : (29 / 30 : ℝ) * (2 / 3 : ℝ) = 29 / 45 := by norm_num
      rw [hexp]
      have hpow : 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (29 / 45 : ℝ) := by
        have h1 : 4 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (13 / 90 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hp13_90_ge (by positivity)
        have h2 : (p : ℝ) ^ (13 / 90 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (29 / 45 : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          norm_num
        linarith only [h1, h2]
      have h3 : (1 / 2 : ℝ) * (p : ℝ) ^ (29 / 45 : ℝ) ≤
          (1 / 2 : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (29 / 45 : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf (by positivity)
      linarith only [hpow, h3]
    have hrhs2 : ((1 / 2 : ℝ) * (p : ℝ) ^ (29 / 30 : ℝ)) ^ (2 / 3 : ℝ) ≤
        ((p / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpR4_low (by norm_num)
    linarith only [hU₀_upp, hrhs, hrhs2]
  have hlogU_le : Real.log (U : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (p : ℝ)) :=
      Real.log_le_log hU_pos (by exact_mod_cast hU_le_2p)
    have h2 : Real.log (2 * (p : ℝ)) = Real.log 2 + Real.log (p : ℝ) :=
      Real.log_mul (by norm_num) hp_pos.ne'
    have hlog2_le_p : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ p))
    linarith only [h1, h2, hlog2_le_p]
  have hlogp_le : Real.log (p : ℝ) ≤ 240 * (p : ℝ) ^ (1 / 240 : ℝ) := by
    have h1 : Real.log ((p : ℝ) ^ (1 / 240 : ℝ)) ≤ (p : ℝ) ^ (1 / 240 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow hp_pos] at h1
    linarith only [h1]
  have hlogp_sq_le : (Real.log (p : ℝ)) ^ 2 ≤ 57600 * (p : ℝ) ^ (1 / 120 : ℝ) := by
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp1_le, hp_ge_128])
    have hsq : (Real.log (p : ℝ)) ^ 2 ≤ (240 * (p : ℝ) ^ (1 / 240 : ℝ)) ^ 2 := by
      nlinarith only [hlogp_le, hlogp_pos]
    have hpow : (240 * (p : ℝ) ^ (1 / 240 : ℝ)) ^ 2 = 57600 * (p : ℝ) ^ (1 / 120 : ℝ) := by
      rw [mul_pow, ← Real.rpow_two ((p : ℝ) ^ (1 / 240 : ℝ)), ← Real.rpow_mul hp_pos.le]
      norm_num
    linarith only [hsq, hpow]
  have hlogp_ge3 : 3 ≤ Real.log (p : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (480 : ℝ)) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hp_large
    rw [Real.log_rpow (by norm_num)] at h1
    have hlog2 : (0.6 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [h1, hlog2]
  have hloglog_ge1 : 1 ≤ Real.log (Real.log (p : ℝ)) := by
    have hexp : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have h1 : Real.log (Real.exp 1) ≤ Real.log (Real.log (p : ℝ)) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans hexp hlogp_ge3)
    rwa [Real.log_exp] at h1
  have hloglog_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
    have h1 : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hlogp_ge3])
    linarith only [h1]
  exact ⟨hp7, hU_eq, hp_le_U, hU_le_2p, h2rpow_le_H, hH_le_3rpow, hR2, hR_le, hlogR_ge,
    hU₀_low, hU₀_upp, hpR4, hscale, hlogU_le, hlogp_le, hlogp_sq_le, hloglog_ge1, hloglog_le⟩

/-- **T130.2 (Poly-Logarithmic Slope Elimination `q₂ / q₁ ≤ (log p_n)^{2K}` → `o(H)`)**:
For every `K : ℕ`, the semiprime `log`-sum across `(⌊√U_n / (log p_n)^K⌋, ⌊√U_n⌋]` is
`O_K(H * log(log p_n) / log p_n) = o(H)`. -/
theorem exists_polylog_ratio_semiprime_log_sum_le (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let U₀ := Nat.sqrt (counterexampleUpper n)
      let L₀ := Nat.floor ((U₀ : ℝ) / (Real.log (nthPrime n : ℝ)) ^ K)
      (∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
        ∑ q₂ ∈ (Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime,
          Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤
        C_K * (andricaSpan n : ℝ) * Real.log (Real.log (nthPrime n : ℝ)) /
          Real.log (nthPrime n : ℝ) := by
  obtain ⟨C_s, hCs_pos, hsaw⟩ := exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths
  refine ⟨115200 * ((K : ℝ) + 1) + 13824000 * ((K : ℝ) + 4) + 2764800 + 230400 * C_s,
    by positivity, ?_⟩
  refine ⟨max (Nat.ceil ((2 : ℝ) ^ (480 : ℝ)))
      (Nat.ceil (((80 * ((K : ℝ) + 1)) ^ (K : ℝ)) ^ (80 : ℝ))), fun n hn ↦ ?_⟩
  intro U₀ L₀
  set p := nthPrime n
  set H := andricaSpan n
  set U := counterexampleUpper n
  set R := Nat.floor ((p : ℝ) ^ (1 / 120 : ℝ))
  have hn_le_p : n ≤ p := by
    have h := Nat.add_two_le_nth_prime n
    dsimp [p, nthPrime]
    omega
  have hn_le_pR : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hn_le_p
  have hp_large : (2 : ℝ) ^ (480 : ℝ) ≤ (p : ℝ) := by
    have h1 : Nat.ceil ((2 : ℝ) ^ (480 : ℝ)) ≤ n := le_trans (le_max_left _ _) hn
    have h2 : (2 : ℝ) ^ (480 : ℝ) ≤ (n : ℝ) := (Nat.ceil_le).mp h1
    linarith only [h2, hn_le_pR]
  have hp_K : ((80 * ((K : ℝ) + 1)) ^ (K : ℝ)) ^ (80 : ℝ) ≤ (p : ℝ) := by
    have h1 : Nat.ceil (((80 * ((K : ℝ) + 1)) ^ (K : ℝ)) ^ (80 : ℝ)) ≤ n :=
      le_trans (le_max_right _ _) hn
    have h2 : ((80 * ((K : ℝ) + 1)) ^ (K : ℝ)) ^ (80 : ℝ) ≤ (n : ℝ) := (Nat.ceil_le).mp h1
    linarith only [h2, hn_le_pR]
  obtain ⟨hp7, hU_eq, hp_le_U, hU_le_2p, h2rpow_le_H, _, hR2, hR_le, hlogR_ge,
    hU₀_low, hU₀_upp, hpR4, hscale, hlogU_le, hlogp_le, hlogp_sq_le, hloglog_ge1, hloglog_le⟩ :=
    large_p_selberg_setup hp_large
  change 7 ≤ p at hp7
  change U = p + H at hU_eq
  change p ≤ U at hp_le_U
  change U ≤ 2 * p at hU_le_2p
  change 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) at h2rpow_le_H
  change 2 ≤ R at hR2
  change (R : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) at hR_le
  change (1 / 240 : ℝ) * Real.log (p : ℝ) ≤ Real.log (R : ℝ) at hlogR_ge
  change (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (U₀ : ℝ) at hU₀_low
  change (U₀ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) at hU₀_upp
  change 1 ≤ p / R ^ 4 at hpR4
  change (U₀ : ℝ) ≤ ((p / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ) at hscale
  change Real.log (U : ℝ) ≤ 2 * Real.log (p : ℝ) at hlogU_le
  change Real.log (p : ℝ) ≤ 240 * (p : ℝ) ^ (1 / 240 : ℝ) at hlogp_le
  change (Real.log (p : ℝ)) ^ 2 ≤ 57600 * (p : ℝ) ^ (1 / 120 : ℝ) at hlogp_sq_le
  change 1 ≤ Real.log (Real.log (p : ℝ)) at hloglog_ge1
  change Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) at hloglog_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (480 : ℝ)) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hp_large
    rw [Real.log_rpow (by norm_num)] at h1
    have hlog2 : (0.6 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [h1, hlog2]
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith only [hlogp_ge1]
  have hlogK_ge1 : 1 ≤ (Real.log (p : ℝ)) ^ K := one_le_pow₀ hlogp_ge1
  have hlogK_le : (Real.log (p : ℝ)) ^ K ≤ (p : ℝ) ^ (1 / 40 : ℝ) := by
    set eps : ℝ := 1 / (80 * ((K : ℝ) + 1))
    have heps_pos : 0 < eps := by positivity
    have hlog_eps : Real.log (p : ℝ) ≤ (80 * ((K : ℝ) + 1)) * (p : ℝ) ^ eps := by
      have h1 : Real.log ((p : ℝ) ^ eps) ≤ (p : ℝ) ^ eps - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hp_pos] at h1
      have h2 : eps * Real.log (p : ℝ) ≤ (p : ℝ) ^ eps := by linarith only [h1]
      have h3 : Real.log (p : ℝ) ≤ (p : ℝ) ^ eps / eps := (le_div_iff₀' heps_pos).mpr h2
      have h4 : (p : ℝ) ^ eps / eps = (80 * ((K : ℝ) + 1)) * (p : ℝ) ^ eps := by
        dsimp [eps]
        field_simp
      linarith only [h3, h4]
    have hpow_K : (Real.log (p : ℝ)) ^ K ≤ ((80 * ((K : ℝ) + 1)) * (p : ℝ) ^ eps) ^ K :=
      pow_le_pow_left₀ hlogp_pos.le hlog_eps K
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ eps) K, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast (80 * ((K : ℝ) + 1)) K] at hpow_K
    have hKeps_le : eps * (K : ℝ) ≤ 1 / 80 := by
      dsimp [eps]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only
    have hp_Keps : (p : ℝ) ^ (eps * (K : ℝ)) ≤ (p : ℝ) ^ (1 / 80 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1_le hKeps_le
    have h80_le : (80 * ((K : ℝ) + 1)) ^ (K : ℝ) ≤ (p : ℝ) ^ (1 / 80 : ℝ) := by
      have h1 : (((80 * ((K : ℝ) + 1)) ^ (K : ℝ)) ^ (80 : ℝ)) ^ (1 / 80 : ℝ) ≤
          (p : ℝ) ^ (1 / 80 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_K (by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      have h2 : (80 * (1 / 80 : ℝ)) = 1 := by norm_num
      rwa [h2, Real.rpow_one] at h1
    have hmul : (80 * ((K : ℝ) + 1)) ^ (K : ℝ) * (p : ℝ) ^ (eps * (K : ℝ)) ≤
        (p : ℝ) ^ (1 / 80 : ℝ) * (p : ℝ) ^ (1 / 80 : ℝ) :=
      mul_le_mul h80_le hp_Keps (by positivity) (by positivity)
    have hadd : (p : ℝ) ^ (1 / 80 : ℝ) * (p : ℝ) ^ (1 / 80 : ℝ) = (p : ℝ) ^ (1 / 40 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    linarith only [hpow_K, hmul, hadd]
  have hp19_40_ge16 : (16 : ℝ) ≤ (p : ℝ) ^ (19 / 40 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (19 / 40 : ℝ) ≤ (p : ℝ) ^ (19 / 40 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (19 / 40) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
      rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith only [h1, h2, h3]
  have hratio_ge : (1 / 2 : ℝ) * (p : ℝ) ^ (19 / 40 : ℝ) ≤ (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K := by
    have h1 : ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) / (p : ℝ) ^ (1 / 40 : ℝ) ≤
        (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K :=
      div_le_div₀ (by positivity) hU₀_low (by positivity) hlogK_le
    have h2 : ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) / (p : ℝ) ^ (1 / 40 : ℝ) =
        (1 / 2 : ℝ) * (p : ℝ) ^ (19 / 40 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub hp_pos]
      norm_num
    linarith only [h1, h2]
  have hL₀_low : (1 / 4 : ℝ) * (p : ℝ) ^ (19 / 40 : ℝ) ≤ (L₀ : ℝ) := by
    have hfl : (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K - 1 < (L₀ : ℝ) := by
      have h := Nat.lt_floor_add_one ((U₀ : ℝ) / (Real.log (p : ℝ)) ^ K)
      change (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K < (L₀ : ℝ) + 1 at h
      linarith only [h]
    linarith only [hfl, hratio_ge, hp19_40_ge16]
  have hL₀_ge_half : (1 / 2 : ℝ) * ((U₀ : ℝ) / (Real.log (p : ℝ)) ^ K) ≤ (L₀ : ℝ) := by
    have hfl : (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K - 1 < (L₀ : ℝ) := by
      have h := Nat.lt_floor_add_one ((U₀ : ℝ) / (Real.log (p : ℝ)) ^ K)
      change (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K < (L₀ : ℝ) + 1 at h
      linarith only [h]
    linarith only [hfl, hratio_ge, hp19_40_ge16]
  have hL₀_le_U₀ : L₀ ≤ U₀ := by
    have h1 : (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K ≤ (U₀ : ℝ) :=
      div_le_self (by positivity) hlogK_ge1
    have h2 : (L₀ : ℝ) ≤ (U₀ : ℝ) := by
      have hfl : (L₀ : ℝ) ≤ (U₀ : ℝ) / (Real.log (p : ℝ)) ^ K :=
        Nat.floor_le (by positivity)
      linarith only [hfl, h1]
    exact Nat.cast_le.mp h2
  have hRL : 2 * R ^ 2 ≤ L₀ := by
    have h2R2_le : ((2 * R ^ 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 60 : ℝ) := by
      push_cast
      have hsq : (R : ℝ) ^ 2 ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ 2 := by
        have h := mul_le_mul hR_le hR_le (by positivity) (by positivity)
        nlinarith only [h]
      have hpow : ((p : ℝ) ^ (1 / 120 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 60 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hp_pos.le]
        norm_num
      linarith only [hsq, hpow]
    have hp11_24_ge8 : (8 : ℝ) ≤ (p : ℝ) ^ (11 / 24 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (11 / 24 : ℝ) ≤ (p : ℝ) ^ (11 / 24 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (11 / 24) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      exact le_trans (by norm_num) (le_trans (h3 ▸ h2) h1)
    have hcomp : 2 * (p : ℝ) ^ (1 / 60 : ℝ) ≤ (1 / 4 : ℝ) * (p : ℝ) ^ (19 / 40 : ℝ) := by
      have h1 : 8 * (p : ℝ) ^ (1 / 60 : ℝ) ≤ (p : ℝ) ^ (11 / 24 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) :=
        mul_le_mul_of_nonneg_right hp11_24_ge8 (by positivity)
      have h2 : (p : ℝ) ^ (11 / 24 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) = (p : ℝ) ^ (19 / 40 : ℝ) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      linarith only [h1, h2]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [h2R2_le, hcomp, hL₀_low])
  have hsum_log_le :
      (∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
        ∑ q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime,
          Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤
      (2 * Real.log (p : ℝ)) *
        ∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
          (((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₁ hq₁ ↦ ?_
    have hq₁_p : q₁.Prime := (Finset.mem_filter.mp hq₁).2
    have hinner :
        ∑ q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime, Real.log ((q₁ * q₂ : ℕ) : ℝ) ≤
          ∑ _q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime, 2 * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
      have hq₂_f := Finset.mem_filter.mp hq₂
      have hq₂_p : q₂.Prime := hq₂_f.2
      have hq₂_le : q₂ ≤ U / q₁ := (Finset.mem_Ioc.mp hq₂_f.1).2
      have hprod_le : q₁ * q₂ ≤ U := by
        have h := (Nat.le_div_iff_mul_le hq₁_p.pos).mp hq₂_le
        rwa [mul_comm] at h
      have hprod_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_p.pos hq₂_p.pos
      exact le_trans (Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le))
        hlogU_le
    refine le_trans hinner ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsieve := card_prime_mul_mem_counterexampleInterval_Ioc_le hCs_pos hsaw hp7 hR2
    hRL hL₀_le_U₀ (le_refl U₀) hpR4 hscale
  have hL₀_posR : (0 : ℝ) < (L₀ : ℝ) := by linarith only [hL₀_low, hp19_40_ge16]
  have hlog_ratio_le :
      Real.log ((U₀ : ℝ) / (L₀ : ℝ)) ≤ ((K : ℝ) + 1) * Real.log (Real.log (p : ℝ)) := by
    have hdiv_le : (U₀ : ℝ) / (L₀ : ℝ) ≤ 2 * (Real.log (p : ℝ)) ^ K := by
      rw [div_le_iff₀ hL₀_posR]
      calc
        (U₀ : ℝ) = ((U₀ : ℝ) / (Real.log (p : ℝ)) ^ K) * (Real.log (p : ℝ)) ^ K := by
          field_simp [hlogp_pos.ne']
        _ ≤ (2 * (L₀ : ℝ)) * (Real.log (p : ℝ)) ^ K :=
          mul_le_mul_of_nonneg_right (by linarith only [hL₀_ge_half]) (by positivity)
        _ = 2 * (Real.log (p : ℝ)) ^ K * (L₀ : ℝ) := by ring
    have hU₀_posR : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le (by positivity) hU₀_low
    have hlog_le : Real.log ((U₀ : ℝ) / (L₀ : ℝ)) ≤ Real.log (2 * (Real.log (p : ℝ)) ^ K) :=
      Real.log_le_log (div_pos hU₀_posR hL₀_posR) hdiv_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
    have hlog2_le : Real.log 2 ≤ Real.log (Real.log (p : ℝ)) :=
      le_trans (by linarith only [Real.log_two_lt_d9]) hloglog_ge1
    linarith only [hlog_le, hlog2_le]
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith only [hlogp_pos, hlogR_ge]
  have hlogR_sq_le : ((1 / 240 : ℝ) * Real.log (p : ℝ)) ^ 2 ≤ (Real.log (R : ℝ)) ^ 2 := by
    nlinarith only [hlogR_ge, hlogp_pos]
  have hmain_term :
      (2 * Real.log (p : ℝ)) *
          ((H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2) ≤
        115200 * ((K : ℝ) + 1) * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) := by
    have h1 : (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 ≤
        (H : ℝ) * (((K : ℝ) + 1) * Real.log (Real.log (p : ℝ))) /
          ((1 / 240 : ℝ) * Real.log (p : ℝ)) ^ 2 :=
      div_le_div₀ (mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith only [hloglog_ge1])))
        (mul_le_mul_of_nonneg_left hlog_ratio_le (by positivity))
        (by positivity) hlogR_sq_le
    have h1m := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.log (p : ℝ))
    have h2 : (2 * Real.log (p : ℝ)) *
          ((H : ℝ) * (((K : ℝ) + 1) * Real.log (Real.log (p : ℝ))) /
            ((1 / 240 : ℝ) * Real.log (p : ℝ)) ^ 2) =
        115200 * ((K : ℝ) + 1) * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) := by
      field_simp [hlogp_pos.ne']
      ring
    linarith only [h1m, h2]
  have hR4_le : (R : ℝ) ^ 4 ≤ (p : ℝ) ^ (1 / 30 : ℝ) := by
    have h1 : (R : ℝ) ^ 4 = (R : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    rw [h1]
    calc
      (R : ℝ) ^ (4 : ℝ) ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hR_le (by norm_num)
      _ = (p : ℝ) ^ (1 / 30 : ℝ) := by
        rw [← Real.rpow_mul hp_pos.le]
        norm_num
  have herr1 :
      (2 * Real.log (p : ℝ)) * ((R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3)) ≤
        13824000 * ((K : ℝ) + 4) * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) := by
    have hlog_3 : Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 ≤ ((K : ℝ) + 4) * Real.log (p : ℝ) := by
      have h3 : (3 : ℝ) ≤ 3 * Real.log (Real.log (p : ℝ)) := by linarith only [hloglog_ge1]
      have h4 : Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 ≤ ((K : ℝ) + 4) * Real.log (Real.log (p : ℝ)) := by
        linarith only [hlog_ratio_le, h3]
      have h5 : ((K : ℝ) + 4) * Real.log (Real.log (p : ℝ)) ≤ ((K : ℝ) + 4) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_left hloglog_le (by positivity)
      linarith only [h4, h5]
    have hprod :
        (2 * Real.log (p : ℝ)) * ((R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3)) ≤
          2 * ((K : ℝ) + 4) * (p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
      have h1 : (R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3) ≤
          (p : ℝ) ^ (1 / 30 : ℝ) * (((K : ℝ) + 4) * Real.log (p : ℝ)) :=
        mul_le_mul hR4_le hlog_3 (by
          have : 0 ≤ Real.log ((U₀ : ℝ) / (L₀ : ℝ)) := Real.log_nonneg ((one_le_div hL₀_posR).mpr (by exact_mod_cast hL₀_le_U₀))
          linarith only [this]) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.log (p : ℝ))
      linarith only [h2]
    have hp30_log3 :
        (p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 3 ≤ 13824000 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (Real.log (p : ℝ)) ^ 3 ≤ (240 * (p : ℝ) ^ (1 / 240 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlogp_pos.le hlogp_le 3
      have h2 : (240 * (p : ℝ) ^ (1 / 240 : ℝ)) ^ 3 = 13824000 * (p : ℝ) ^ (1 / 80 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 240 : ℝ)) 3, ← Real.rpow_mul hp_pos.le]
        norm_num
      have h3 : (p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 3 ≤
          (p : ℝ) ^ (1 / 30 : ℝ) * (13824000 * (p : ℝ) ^ (1 / 80 : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2.le) (by positivity)
      have h4 : (p : ℝ) ^ (1 / 30 : ℝ) * (13824000 * (p : ℝ) ^ (1 / 80 : ℝ)) =
          13824000 * (p : ℝ) ^ (11 / 240 : ℝ) := by
        have hexp : (p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (1 / 80 : ℝ) = (p : ℝ) ^ (11 / 240 : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          norm_num
        linarith only [hexp]
      have h5 : (p : ℝ) ^ (11 / 240 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
      linarith only [h3, h4, h5]
    rw [le_div_iff₀ hlogp_pos]
    calc
      (2 * Real.log (p : ℝ)) * ((R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3)) *
          Real.log (p : ℝ)
          ≤ 2 * ((K : ℝ) + 4) * (p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 2 *
              Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hprod hlogp_pos.le
      _ = 2 * ((K : ℝ) + 4) * ((p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 3) := by ring
      _ ≤ 2 * ((K : ℝ) + 4) * (13824000 * (p : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hp30_log3 (by positivity)
      _ = 13824000 * ((K : ℝ) + 4) * (2 * (p : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 13824000 * ((K : ℝ) + 4) * (H : ℝ) :=
            mul_le_mul_of_nonneg_left h2rpow_le_H (by positivity)
      _ ≤ 13824000 * ((K : ℝ) + 4) * (H : ℝ) * Real.log (Real.log (p : ℝ)) := by
            nlinarith only [hloglog_ge1, show (0 : ℝ) ≤ 13824000 * ((K : ℝ) + 4) * (H : ℝ) by positivity]
  have herr2 :
      (2 * Real.log (p : ℝ)) *
          ((R : ℝ) ^ 4 * (6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ))) ≤
        2764800 * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) := by
    have hR6_le : (R : ℝ) ^ 6 ≤ (p : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : (R : ℝ) ^ 6 = (R : ℝ) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      rw [h1]
      calc
        (R : ℝ) ^ (6 : ℝ) ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ (6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hR_le (by norm_num)
        _ = (p : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_mul hp_pos.le]
          norm_num
    have hfrac : (R : ℝ) ^ 6 / (L₀ : ℝ) ≤ 4 * (p : ℝ) ^ (-(17 / 40 : ℝ)) := by
      have h1 : (R : ℝ) ^ 6 / (L₀ : ℝ) ≤ (p : ℝ) ^ (1 / 20 : ℝ) / ((1 / 4 : ℝ) * (p : ℝ) ^ (19 / 40 : ℝ)) :=
        div_le_div₀ (by positivity) hR6_le (by positivity) hL₀_low
      have h2 : (p : ℝ) ^ (1 / 20 : ℝ) / ((1 / 4 : ℝ) * (p : ℝ) ^ (19 / 40 : ℝ)) =
          4 * (p : ℝ) ^ (-(17 / 40 : ℝ)) := by
        have hdiv : (p : ℝ) ^ (1 / 20 : ℝ) / ((1 / 4 : ℝ) * (p : ℝ) ^ (19 / 40 : ℝ)) =
            4 * ((p : ℝ) ^ (1 / 20 : ℝ) / (p : ℝ) ^ (19 / 40 : ℝ)) := by ring
        rw [hdiv, ← Real.rpow_sub hp_pos]
        norm_num
      linarith only [h1, h2]
    have hp_neg_log : (p : ℝ) ^ (-(17 / 40 : ℝ)) * (Real.log (p : ℝ)) ^ 2 ≤ 57600 := by
      have h1 : (p : ℝ) ^ (-(17 / 40 : ℝ)) * (Real.log (p : ℝ)) ^ 2 ≤
          (p : ℝ) ^ (-(17 / 40 : ℝ)) * (57600 * (p : ℝ) ^ (1 / 120 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogp_sq_le (by positivity)
      have h2 : (p : ℝ) ^ (-(17 / 40 : ℝ)) * (p : ℝ) ^ (1 / 120 : ℝ) = (p : ℝ) ^ (-(50 / 120 : ℝ)) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      have h3 : (p : ℝ) ^ (-(50 / 120 : ℝ)) ≤ (p : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
      rw [Real.rpow_zero] at h3
      linarith only [h1, h2, h3]
    rw [le_div_iff₀ hlogp_pos]
    calc
      (2 * Real.log (p : ℝ)) * ((R : ℝ) ^ 4 * (6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ))) *
          Real.log (p : ℝ)
          = 12 * (H : ℝ) * ((R : ℝ) ^ 6 / (L₀ : ℝ)) * (Real.log (p : ℝ)) ^ 2 := by ring
      _ ≤ 12 * (H : ℝ) * (4 * (p : ℝ) ^ (-(17 / 40 : ℝ))) * (Real.log (p : ℝ)) ^ 2 := by
            gcongr
      _ = 48 * (H : ℝ) * ((p : ℝ) ^ (-(17 / 40 : ℝ)) * (Real.log (p : ℝ)) ^ 2) := by ring
      _ ≤ 48 * (H : ℝ) * 57600 := by gcongr
      _ = 2764800 * (H : ℝ) := by ring
      _ ≤ 2764800 * (H : ℝ) * Real.log (Real.log (p : ℝ)) := by
            nlinarith only [hloglog_ge1, show (0 : ℝ) ≤ (H : ℝ) by positivity]
  have herr3 :
      (2 * Real.log (p : ℝ)) *
          ((R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ))) ≤
        230400 * C_s * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) := by
    have h2_11_24 : (2 : ℝ) ^ (11 / 24 : ℝ) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (11 / 24 : ℝ) ≤ 1)
      simpa using h
    have hU11_24 : (U : ℝ) ^ (11 / 24 : ℝ) ≤ 2 * (p : ℝ) ^ (11 / 24 : ℝ) := by
      calc
        (U : ℝ) ^ (11 / 24 : ℝ) ≤ (2 * (p : ℝ)) ^ (11 / 24 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_2p) (by norm_num)
        _ = (2 : ℝ) ^ (11 / 24 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ) :=
          Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (11 / 24 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_11_24 (by positivity)
    have hp59_sq :
        (p : ℝ) ^ (59 / 120 : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤ 28800 * (H : ℝ) := by
      have h1 : (p : ℝ) ^ (59 / 120 : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤
          (p : ℝ) ^ (59 / 120 : ℝ) * (57600 * (p : ℝ) ^ (1 / 120 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogp_sq_le (by positivity)
      have h2 : (p : ℝ) ^ (59 / 120 : ℝ) * (57600 * (p : ℝ) ^ (1 / 120 : ℝ)) =
          57600 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        have hexp : (p : ℝ) ^ (59 / 120 : ℝ) * (p : ℝ) ^ (1 / 120 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          norm_num
        linarith only [hexp]
      linarith only [h1, h2, h2rpow_le_H]
    rw [le_div_iff₀ hlogp_pos]
    calc
      (2 * Real.log (p : ℝ)) * ((R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ))) *
          Real.log (p : ℝ)
          ≤ (2 * Real.log (p : ℝ)) *
              ((p : ℝ) ^ (1 / 30 : ℝ) * (2 * C_s * (2 * (p : ℝ) ^ (11 / 24 : ℝ)))) *
              Real.log (p : ℝ) := by
            have h1 : (R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)) ≤
                (p : ℝ) ^ (1 / 30 : ℝ) * (2 * C_s * (2 * (p : ℝ) ^ (11 / 24 : ℝ))) :=
              mul_le_mul hR4_le (mul_le_mul_of_nonneg_left hU11_24 (by positivity))
                (by positivity) (by positivity)
            gcongr
      _ = 8 * C_s * ((p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ)) * (Real.log (p : ℝ)) ^ 2 := by
            ring
      _ = 8 * C_s * ((p : ℝ) ^ (59 / 120 : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
            have hexp : (p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ) = (p : ℝ) ^ (59 / 120 : ℝ) := by
              rw [← Real.rpow_add hp_pos]
              norm_num
            rw [hexp]
            ring
      _ ≤ 8 * C_s * (28800 * (H : ℝ)) := mul_le_mul_of_nonneg_left hp59_sq (by positivity)
      _ = 230400 * C_s * (H : ℝ) := by ring
      _ ≤ 230400 * C_s * (H : ℝ) * Real.log (Real.log (p : ℝ)) := by
            have hnonneg : 0 ≤ 230400 * C_s * (H : ℝ) := by positivity
            nlinarith only [hloglog_ge1, hnonneg]
  have hsieve_mul :
      (2 * Real.log (p : ℝ)) *
          ∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
            (((Finset.Ioc (p / q₁) (U / q₁)).filter Nat.Prime).card : ℝ) ≤
        (2 * Real.log (p : ℝ)) *
          ((H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 +
            (R : ℝ) ^ 4 *
              (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 +
                6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) +
                2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ))) :=
    mul_le_mul_of_nonneg_left hsieve (by positivity)
  have hexpand :
      (2 * Real.log (p : ℝ)) *
          ((H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 +
            (R : ℝ) ^ 4 *
              (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 +
                6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) +
                2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ))) =
        (2 * Real.log (p : ℝ)) *
            ((H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2) +
          (2 * Real.log (p : ℝ)) * ((R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3)) +
          (2 * Real.log (p : ℝ)) *
            ((R : ℝ) ^ 4 * (6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ))) +
          (2 * Real.log (p : ℝ)) *
            ((R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ))) := by ring
  have hcombine :
      115200 * ((K : ℝ) + 1) * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) +
        13824000 * ((K : ℝ) + 4) * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) +
        2764800 * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) +
        230400 * C_s * (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) =
      (115200 * ((K : ℝ) + 1) + 13824000 * ((K : ℝ) + 4) + 2764800 + 230400 * C_s) *
        (H : ℝ) * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) := by ring
  linarith only [hsum_log_le, hsieve_mul, hexpand, hmain_term, herr1, herr2, herr3, hcombine]

/-- **T130.3 (Unconditional Log-Free `O(H / log p_n)` Cardinality Bound on Full `B_bal(n)`)**:
Bounds the total balanced semiprime count across `(⌊p_n^{7/16}⌋, ⌊√U_n⌋]` by `C * H / log p_n`. -/
theorem exists_balanced_semiprime_card_le_span_div_log :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let L₀ := Nat.floor ((nthPrime n : ℝ) ^ (7 / 16 : ℝ))
      let U₀ := Nat.sqrt (counterexampleUpper n)
      (∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
        (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ)) ≤
        C * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) := by
  obtain ⟨C_s, hCs_pos, hsaw⟩ := exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths
  refine ⟨57600 + 115200 + 2880 + 480 * C_s, by positivity,
    Nat.ceil ((2 : ℝ) ^ (480 : ℝ)), fun n hn ↦ ?_⟩
  intro L₀ U₀
  set p := nthPrime n
  set H := andricaSpan n
  set U := counterexampleUpper n
  set R := Nat.floor ((p : ℝ) ^ (1 / 120 : ℝ))
  have hn_le_p : n ≤ p := by
    have h := Nat.add_two_le_nth_prime n
    dsimp [p, nthPrime]
    omega
  have hp_large : (2 : ℝ) ^ (480 : ℝ) ≤ (p : ℝ) := by
    have h2 : (2 : ℝ) ^ (480 : ℝ) ≤ (n : ℝ) := (Nat.ceil_le).mp hn
    have h3 : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hn_le_p
    linarith only [h2, h3]
  obtain ⟨hp7, hU_eq, hp_le_U, hU_le_2p, h2rpow_le_H, _, hR2, hR_le, hlogR_ge,
    hU₀_low, hU₀_upp, hpR4, hscale, _, hlogp_le, hlogp_sq_le, hloglog_ge1, _⟩ :=
    large_p_selberg_setup hp_large
  change 7 ≤ p at hp7
  change U = p + H at hU_eq
  change p ≤ U at hp_le_U
  change U ≤ 2 * p at hU_le_2p
  change 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) at h2rpow_le_H
  change 2 ≤ R at hR2
  change (R : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) at hR_le
  change (1 / 240 : ℝ) * Real.log (p : ℝ) ≤ Real.log (R : ℝ) at hlogR_ge
  change (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (U₀ : ℝ) at hU₀_low
  change (U₀ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) at hU₀_upp
  change 1 ≤ p / R ^ 4 at hpR4
  change (U₀ : ℝ) ≤ ((p / R ^ 4 : ℕ) : ℝ) ^ (2 / 3 : ℝ) at hscale
  change Real.log (p : ℝ) ≤ 240 * (p : ℝ) ^ (1 / 240 : ℝ) at hlogp_le
  change (Real.log (p : ℝ)) ^ 2 ≤ 57600 * (p : ℝ) ^ (1 / 120 : ℝ) at hlogp_sq_le
  change 1 ≤ Real.log (Real.log (p : ℝ)) at hloglog_ge1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (480 : ℝ)) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hp_large
    rw [Real.log_rpow (by norm_num)] at h1
    have hlog2 : (0.6 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [h1, hlog2]
  have hp7_16_ge : (4 : ℝ) ≤ (p : ℝ) ^ (7 / 16 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (7 / 16 : ℝ) ≤ (p : ℝ) ^ (7 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (7 / 16) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
      rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith only [h1, h2, h3]
  have hL₀_low : (1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) ≤ (L₀ : ℝ) := by
    have hfl : (p : ℝ) ^ (7 / 16 : ℝ) - 1 < (L₀ : ℝ) := by
      have h := Nat.lt_floor_add_one ((p : ℝ) ^ (7 / 16 : ℝ))
      change (p : ℝ) ^ (7 / 16 : ℝ) < (L₀ : ℝ) + 1 at h
      linarith only [h]
    linarith only [hfl, hp7_16_ge]
  have hL₀_upp : (L₀ : ℝ) ≤ (p : ℝ) ^ (7 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hL₀_le_U₀ : L₀ ≤ U₀ := by
    have hp1_16_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (1 / 16 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (1 / 16) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      exact le_trans (by norm_num) (le_trans (h3 ▸ h2) h1)
    have hcomp : (p : ℝ) ^ (7 / 16 : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : 2 * (p : ℝ) ^ (7 / 16 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_right hp1_16_ge2 (by positivity)
      have h2 : (p : ℝ) ^ (1 / 16 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      linarith only [h1, h2]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hL₀_upp, hcomp, hU₀_low])
  have hRL : 2 * R ^ 2 ≤ L₀ := by
    have h2R2_le : ((2 * R ^ 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 60 : ℝ) := by
      push_cast
      have hsq : (R : ℝ) ^ 2 ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ 2 := by
        have h := mul_le_mul hR_le hR_le (by positivity) (by positivity)
        nlinarith only [h]
      have hpow : ((p : ℝ) ^ (1 / 120 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 60 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hp_pos.le]
        norm_num
      linarith only [hsq, hpow]
    have hp101_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ (101 / 240 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (101 / 240 : ℝ) ≤ (p : ℝ) ^ (101 / 240 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (101 / 240) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      exact le_trans (by norm_num) (le_trans (h3 ▸ h2) h1)
    have hcomp : 2 * (p : ℝ) ^ (1 / 60 : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) := by
      have h1 : 4 * (p : ℝ) ^ (1 / 60 : ℝ) ≤ (p : ℝ) ^ (101 / 240 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) :=
        mul_le_mul_of_nonneg_right hp101_ge4 (by positivity)
      have h2 : (p : ℝ) ^ (101 / 240 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) = (p : ℝ) ^ (7 / 16 : ℝ) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      linarith only [h1, h2]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith only [h2R2_le, hcomp, hL₀_low])
  have hsieve := card_prime_mul_mem_counterexampleInterval_Ioc_le hCs_pos hsaw hp7 hR2
    hRL hL₀_le_U₀ (le_refl U₀) hpR4 hscale
  have hL₀_posR : (0 : ℝ) < (L₀ : ℝ) := by linarith only [hL₀_low, hp7_16_ge]
  have hU₀_posR : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le (by positivity) hU₀_low
  have hlog_ratio_le : Real.log ((U₀ : ℝ) / (L₀ : ℝ)) ≤ Real.log (p : ℝ) := by
    refine Real.log_le_log (div_pos hU₀_posR hL₀_posR) ?_
    rw [div_le_iff₀ hL₀_posR]
    have hp15_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ (15 / 16 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (15 / 16 : ℝ) ≤ (p : ℝ) ^ (15 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_large (by norm_num)
      rw [← Real.rpow_mul (by norm_num), show (480 * (15 / 16) : ℝ) = 450 by norm_num] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (450 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      exact le_trans (by norm_num) (le_trans (h3 ▸ h2) h1)
    have h1 : 4 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (15 / 16 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hp15_ge4 (by positivity)
    have h2 : (p : ℝ) ^ (15 / 16 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) =
        (p : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      have hp1 : (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one (p : ℝ)).symm
      conv_rhs => lhs; rw [hp1]
      rw [← Real.rpow_add hp_pos]
      congr 1
      norm_num
    have h3 : 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ)) := by
      linarith only [h1, h2]
    have h4 : (p : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ)) ≤ (p : ℝ) * (L₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hL₀_low hp_pos.le
    linarith only [hU₀_upp, h3, h4]
  have hlogR_sq_le : ((1 / 240 : ℝ) * Real.log (p : ℝ)) ^ 2 ≤ (Real.log (R : ℝ)) ^ 2 := by
    nlinarith only [hlogR_ge, hlogp_pos]
  have hmain_term :
      (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 ≤
        57600 * (H : ℝ) / Real.log (p : ℝ) := by
    have h1 : (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 ≤
        (H : ℝ) * Real.log (p : ℝ) / ((1 / 240 : ℝ) * Real.log (p : ℝ)) ^ 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_ratio_le (by positivity))
        (by positivity) hlogR_sq_le
    have h2 : (H : ℝ) * Real.log (p : ℝ) / ((1 / 240 : ℝ) * Real.log (p : ℝ)) ^ 2 =
        57600 * (H : ℝ) / Real.log (p : ℝ) := by
      field_simp [hlogp_pos.ne']
      ring
    linarith only [h1, h2]
  have hR4_le : (R : ℝ) ^ 4 ≤ (p : ℝ) ^ (1 / 30 : ℝ) := by
    have h1 : (R : ℝ) ^ 4 = (R : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    rw [h1]
    calc
      (R : ℝ) ^ (4 : ℝ) ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hR_le (by norm_num)
      _ = (p : ℝ) ^ (1 / 30 : ℝ) := by
        rw [← Real.rpow_mul hp_pos.le]
        norm_num
  have herr1 :
      (R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3) ≤
        115200 * (H : ℝ) / Real.log (p : ℝ) := by
    have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ (480 : ℝ)) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hp_large
      rw [Real.log_rpow (by norm_num)] at h1
      have hlog2 : (0.6 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      linarith only [h1, hlog2]
    have hlog_3 : Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 ≤ 4 * Real.log (p : ℝ) := by
      linarith only [hlog_ratio_le, hlogp_ge1]
    have hp30_log2 : (p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤ 57600 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤
          (p : ℝ) ^ (1 / 30 : ℝ) * (57600 * (p : ℝ) ^ (1 / 120 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogp_sq_le (by positivity)
      have h2 : (p : ℝ) ^ (1 / 30 : ℝ) * (57600 * (p : ℝ) ^ (1 / 120 : ℝ)) =
          57600 * (p : ℝ) ^ (1 / 24 : ℝ) := by
        have hexp : (p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (1 / 120 : ℝ) = (p : ℝ) ^ (1 / 24 : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          norm_num
        linarith only [hexp]
      have h3 : (p : ℝ) ^ (1 / 24 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
      linarith only [h1, h2, h3]
    rw [le_div_iff₀ hlogp_pos]
    calc
      (R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3) * Real.log (p : ℝ)
          ≤ (p : ℝ) ^ (1 / 30 : ℝ) * (4 * Real.log (p : ℝ)) * Real.log (p : ℝ) := by
            have h1 : (R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3) ≤
                (p : ℝ) ^ (1 / 30 : ℝ) * (4 * Real.log (p : ℝ)) :=
              mul_le_mul hR4_le hlog_3 (by
                have : 0 ≤ Real.log ((U₀ : ℝ) / (L₀ : ℝ)) :=
                  Real.log_nonneg ((one_le_div hL₀_posR).mpr (by exact_mod_cast hL₀_le_U₀))
                linarith only [this]) (by positivity)
            gcongr
      _ = 4 * ((p : ℝ) ^ (1 / 30 : ℝ) * (Real.log (p : ℝ)) ^ 2) := by ring
      _ ≤ 4 * (57600 * (p : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hp30_log2 (by positivity)
      _ = 115200 * (2 * (p : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 115200 * (H : ℝ) := mul_le_mul_of_nonneg_left h2rpow_le_H (by positivity)
  have herr2 :
      (R : ℝ) ^ 4 * (6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ)) ≤
        2880 * (H : ℝ) / Real.log (p : ℝ) := by
    have hR6_le : (R : ℝ) ^ 6 ≤ (p : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : (R : ℝ) ^ 6 = (R : ℝ) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      rw [h1]
      calc
        (R : ℝ) ^ (6 : ℝ) ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ (6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hR_le (by norm_num)
        _ = (p : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_mul hp_pos.le]
          norm_num
    have hfrac : (R : ℝ) ^ 6 / (L₀ : ℝ) ≤ 2 * (p : ℝ) ^ (-(31 / 80 : ℝ)) := by
      have h1 : (R : ℝ) ^ 6 / (L₀ : ℝ) ≤ (p : ℝ) ^ (1 / 20 : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ)) :=
        div_le_div₀ (by positivity) hR6_le (by positivity) hL₀_low
      have h2 : (p : ℝ) ^ (1 / 20 : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ)) =
          2 * (p : ℝ) ^ (-(31 / 80 : ℝ)) := by
        have hdiv : (p : ℝ) ^ (1 / 20 : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ)) =
            2 * ((p : ℝ) ^ (1 / 20 : ℝ) / (p : ℝ) ^ (7 / 16 : ℝ)) := by ring
        rw [hdiv, ← Real.rpow_sub hp_pos]
        norm_num
      linarith only [h1, h2]
    have hp_neg_log : (p : ℝ) ^ (-(31 / 80 : ℝ)) * Real.log (p : ℝ) ≤ 240 := by
      have h1 : (p : ℝ) ^ (-(31 / 80 : ℝ)) * Real.log (p : ℝ) ≤
          (p : ℝ) ^ (-(31 / 80 : ℝ)) * (240 * (p : ℝ) ^ (1 / 240 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogp_le (by positivity)
      have h2 : (p : ℝ) ^ (-(31 / 80 : ℝ)) * (p : ℝ) ^ (1 / 240 : ℝ) = (p : ℝ) ^ (-(92 / 240 : ℝ)) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      have h3 : (p : ℝ) ^ (-(92 / 240 : ℝ)) ≤ (p : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
      rw [Real.rpow_zero] at h3
      linarith only [h1, h2, h3]
    rw [le_div_iff₀ hlogp_pos]
    calc
      (R : ℝ) ^ 4 * (6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ)) * Real.log (p : ℝ)
          = 6 * (H : ℝ) * ((R : ℝ) ^ 6 / (L₀ : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ 6 * (H : ℝ) * (2 * (p : ℝ) ^ (-(31 / 80 : ℝ))) * Real.log (p : ℝ) := by gcongr
      _ = 12 * (H : ℝ) * ((p : ℝ) ^ (-(31 / 80 : ℝ)) * Real.log (p : ℝ)) := by ring
      _ ≤ 12 * (H : ℝ) * 240 := by gcongr
      _ = 2880 * (H : ℝ) := by ring
  have herr3 :
      (R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)) ≤
        480 * C_s * (H : ℝ) / Real.log (p : ℝ) := by
    have h2_11_24 : (2 : ℝ) ^ (11 / 24 : ℝ) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (11 / 24 : ℝ) ≤ 1)
      simpa using h
    have hU11_24 : (U : ℝ) ^ (11 / 24 : ℝ) ≤ 2 * (p : ℝ) ^ (11 / 24 : ℝ) := by
      calc
        (U : ℝ) ^ (11 / 24 : ℝ) ≤ (2 * (p : ℝ)) ^ (11 / 24 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_2p) (by norm_num)
        _ = (2 : ℝ) ^ (11 / 24 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ) :=
          Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (11 / 24 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_11_24 (by positivity)
    have hp59_log : (p : ℝ) ^ (59 / 120 : ℝ) * Real.log (p : ℝ) ≤ 120 * (H : ℝ) := by
      have h1 : (p : ℝ) ^ (59 / 120 : ℝ) * Real.log (p : ℝ) ≤
          (p : ℝ) ^ (59 / 120 : ℝ) * (240 * (p : ℝ) ^ (1 / 240 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogp_le (by positivity)
      have h2 : (p : ℝ) ^ (59 / 120 : ℝ) * (240 * (p : ℝ) ^ (1 / 240 : ℝ)) =
          240 * (p : ℝ) ^ (119 / 240 : ℝ) := by
        have hexp : (p : ℝ) ^ (59 / 120 : ℝ) * (p : ℝ) ^ (1 / 240 : ℝ) = (p : ℝ) ^ (119 / 240 : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          norm_num
        linarith only [hexp]
      have h3 : (p : ℝ) ^ (119 / 240 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
      linarith only [h1, h2, h3, h2rpow_le_H]
    rw [le_div_iff₀ hlogp_pos]
    calc
      (R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)) * Real.log (p : ℝ)
          ≤ (p : ℝ) ^ (1 / 30 : ℝ) * (2 * C_s * (2 * (p : ℝ) ^ (11 / 24 : ℝ))) * Real.log (p : ℝ) := by
            have h1 : (R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)) ≤
                (p : ℝ) ^ (1 / 30 : ℝ) * (2 * C_s * (2 * (p : ℝ) ^ (11 / 24 : ℝ))) :=
              mul_le_mul hR4_le (mul_le_mul_of_nonneg_left hU11_24 (by positivity))
                (by positivity) (by positivity)
            gcongr
      _ = 4 * C_s * ((p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ)) * Real.log (p : ℝ) := by ring
      _ = 4 * C_s * ((p : ℝ) ^ (59 / 120 : ℝ) * Real.log (p : ℝ)) := by
            have hexp : (p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ) = (p : ℝ) ^ (59 / 120 : ℝ) := by
              rw [← Real.rpow_add hp_pos]
              norm_num
            rw [hexp]
            ring
      _ ≤ 4 * C_s * (120 * (H : ℝ)) := mul_le_mul_of_nonneg_left hp59_log (by positivity)
      _ = 480 * C_s * (H : ℝ) := by ring
  have hexpand :
      (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 +
          (R : ℝ) ^ 4 *
            (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3 +
              6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ) +
              2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)) =
        (H : ℝ) * Real.log ((U₀ : ℝ) / (L₀ : ℝ)) / (Real.log (R : ℝ)) ^ 2 +
          (R : ℝ) ^ 4 * (Real.log ((U₀ : ℝ) / (L₀ : ℝ)) + 3) +
          (R : ℝ) ^ 4 * (6 * (R : ℝ) ^ 2 * (H : ℝ) / (L₀ : ℝ)) +
          (R : ℝ) ^ 4 * (2 * C_s * (U : ℝ) ^ (11 / 24 : ℝ)) := by ring
  have hcombine :
      57600 * (H : ℝ) / Real.log (p : ℝ) + 115200 * (H : ℝ) / Real.log (p : ℝ) +
        2880 * (H : ℝ) / Real.log (p : ℝ) + 480 * C_s * (H : ℝ) / Real.log (p : ℝ) =
      (57600 + 115200 + 2880 + 480 * C_s) * (H : ℝ) / Real.log (p : ℝ) := by ring
  linarith only [hsieve, hexpand, hmain_term, herr1, herr2, herr3, hcombine]

end Andrica
