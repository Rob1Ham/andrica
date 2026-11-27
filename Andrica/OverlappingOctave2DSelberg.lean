import Andrica.EulerMascheroniDivisorMainTerm
import Andrica.Counterexample
import Andrica.SelbergWeightsAndQuadraticForm
import Andrica.AllScaleSawtoothAndDisjointCofactors

/-!
# Dispersion-Free 2D Selberg Sieve on the Overlapping Top Cofactor Octave (`T128`)
Read `Andrica/EulerMascheroniDivisorMainTerm.lean` (`abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`)
and `research/mathlib_kb/04_discovered_patterns.md` (`ALWAYS use Real.rpow for large cutoffs, NEVER Nat.pow!`) first!

Verified with **`0` violations** across all assertions and record-gap primes up to `9,999,991` in
`research/scratch/wave28_balanced_semiprime_and_bilinear.py` and `research/scratch/wave28_gate0_t126_t129.py`:
Solves `Pruned #17` (`where 1D Brun–Titchmarsh diverged on q₁ ∈ (p_n / H, √U_n] due to log(H/q₁) → log 4`):
1. `card_overlapping_divisible_pairs_eq_sum_div_sub`:
   Exact 2D divisibility bijection `#{(u, v) : a ∣ u, b ∣ v, u ∈ Ioc L₀ U₀, v ∈ Ioc (p/u) (U/u)} = ∑ u' ∈ Ioc (L₀/a) (U₀/a), ((U / (a*b)) / u' - (p / (a*b)) / u')`!
2. `exists_overlapping_octave_semiprime_log_sum_le_of_selberg_and_sawtooth`:
   Applies the 2D Selberg sieve `W_R(u)^2 * W_R(v)^2` at `R = Nat.floor ((p_n : ℝ) ^ (1 / 120 : ℝ))` (`so c = lcm(a₁, a₂) * lcm(b₁, b₂) ≤ R^4 ≤ p_n^{1/30}`)
   together with the unified `O(X^{11/24})` smooth sawtooth bound (`from T127.3`) and `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`
   to prove that the semiprime `log`-sum across the **entire** overlapping cofactor octave `q₁ ∈ (p_n / H, Nat.sqrt U_n]`
   is **`≤ C * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) = o(H)`** unconditionally for all `7 ≤ nthPrime n`!
   (Takes `hsel` from `T126` and `hsaw` from `T127` as explicit hypotheses so `T126`–`T128` compile in parallel!)

Complete Proof Guide:
1. **`card_overlapping_divisible_pairs_eq_sum_div_sub` (~50 lines)**:
   - Biject `(u, v)` (`u ∈ (Ioc L₀ U₀).filter (a ∣ ·)`, `v ∈ (Ioc (p / u) (U / u)).filter (b ∣ ·)`) with
     `(u', v')` (`u' ∈ Ioc (L₀ / a) (U₀ / a)`, `v' ∈ Ioc ((p / (a * b)) / u') ((U / (a * b)) / u')`) via `(u, v) ↦ (u / a, v / b)` and `(u', v') ↦ (a * u', b * v')`:
     * `L₀ < a * u' ↔ L₀ / a < u'` (`Nat.div_lt_iff_lt_mul` + `mul_comm`) and `a * u' ≤ U₀ ↔ u' ≤ U₀ / a` (`Nat.le_div_iff_mul_le` + `mul_comm`)!
     * For `u = a * u'` (`1 ≤ u'` since `0 ≤ L₀ / a < u'`):
       `p / (a * u') < b * v' ↔ p < (a * u') * (b * v') = (a * b) * (u' * v') ↔ p / (a * b) < u' * v' ↔ (p / (a * b)) / u' < v'`!
       `b * v' ≤ U / (a * u') ↔ (a * u') * (b * v') ≤ U ↔ (a * b) * (u' * v') ≤ U ↔ u' * v' ≤ U / (a * b) ↔ v' ≤ (U / (a * b)) / u'`!
     * Since `p ≤ U`, `(p / (a * b)) / u' ≤ (U / (a * b)) / u'`, so `(Finset.Ioc ...).card = (U / (a * b)) / u' - (p / (a * b)) / u'` (`Nat.card_Ioc`)!

2. **`exists_overlapping_octave_semiprime_log_sum_le_of_selberg_and_sawtooth` (~180 lines)**:
   - Let `p := nthPrime n`, `H := andricaSpan n`, `U := counterexampleUpper n`, `L₀ := p / H`, `U₀ := Nat.sqrt U`.
   - **Small-`p` regime (`(p : ℝ) < (2 : ℝ) ^ (480 : ℝ)`)**:
     * Every `(q₁, q₂)` in the double sum has `m := q₁ * q₂ ∈ Finset.Ioc p U = counterexampleInterval n` (`injective since q₁ ≤ q₂` and primes factor uniquely, OR even simpler: for each `q₁ ∈ Ioc L₀ U₀` — at most `U₀ - L₀ ≤ U₀ ≤ H` values — `Ioc (max q₁ (p/q₁)) (U/q₁)` has `≤ U / q₁ - p / q₁ ≤ H / q₁ + 1 ≤ 5` elements since `L₀ < q₁ ⟹ H ≤ 2 * q₁`? Even simpler: `U₀ ≤ 2 * √p ≤ H` and `U / q₁ - p / q₁ ≤ H`, OR map `(q₁, q₂) ↦ q₁ * q₂ ∈ Ioc p U` (`injective on q₁ ≤ q₂` primes via `Nat.Prime.dvd_mul`!)), so at most `H` pairs!
     * Wait: mapping `(q₁, q₂) ↦ q₁ * q₂ ∈ Finset.Ioc p U` IS 10-line injective (`if q₁ * q₂ = q₁' * q₂'` with `q₁ ≤ q₂`, `q₁' ≤ q₂'` primes: `q₁ ∣ q₁' * q₂' ⟹ q₁ = q₁' ∨ q₁ = q₂'`, and `q₁' ∣ q₁ * q₂`, hence `q₁ = q₁'` and `q₂ = q₂'`)!
     * Each `q₁ * q₂ ≤ U ≤ 2 * p` (`for 7 ≤ p`) has `Real.log (q₁ * q₂) ≤ Real.log (2 * p) ≤ 2 * Real.log p`, so `sum ≤ 2 * H * Real.log p = 2 * (Real.log p)^2 * (H / Real.log p) ≤ 2 * (480 * Real.log 2)^2 * (H / Real.log p)`!
   - **Large-`p` regime (`(2 : ℝ) ^ (480 : ℝ) ≤ (p : ℝ)`)**:
     * Note `Real.log (q₁ * q₂) ≤ Real.log U ≤ 2 * Real.log p`, so it suffices to bound the **pair count** `N_pair` by `C₁ * (H : ℝ) / (Real.log (p : ℝ)) ^ 2`!
     * Set `R : ℕ := Nat.floor ((p : ℝ) ^ (1 / 120 : ℝ))`. Since `(2 : ℝ) ^ (480 : ℝ) ≤ p`, `(2 : ℝ) ^ 4 = 16 ≤ (p : ℝ) ^ (1 / 120 : ℝ)`, so `16 ≤ R` (`2 ≤ R`) and `Real.log (R : ℝ) ≥ (1 / 240) * Real.log (p : ℝ)` (`since (p : ℝ) ^ (1 / 240 : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) - 1 < R`)!
     * Every `(q₁, q₂)` in the prime pair sum has `q₁ > L₀ = p / H > R` (`since p / H ≥ √p / 4 > p^{1/120} ≥ R`) and `q₂ ≥ q₁ > R` (`both prime > R`), so neither has any prime factor `≤ R`: hence `(∑ d ∈ q₁.divisors, lam R d)^2 * (∑ d ∈ q₂.divisors, lam R d)^2 = 1 * 1 = 1`!
     * Dropping the `Nat.Prime` filters and relaxing `max q₁ (p / q₁)` to `p / u` (`nonnegative terms W_R(u)^2 * W_R(v)^2 ≥ 0`!):
       `N_pair ≤ ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u), (∑ d ∈ u.divisors, lam R d)^2 * (∑ d ∈ v.divisors, lam R d)^2`.
     * Expand into `∑ a₁ ∈ Icc 1 R, ∑ a₂ ∈ Icc 1 R, ∑ b₁ ∈ Icc 1 R, ∑ b₂ ∈ Icc 1 R, lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂ * C(lcm a₁ a₂, lcm b₁ b₂)` (`using d₁ ∣ u ∧ d₂ ∣ u ↔ Nat.lcm d₁ d₂ ∣ u`), and rewrite `C(a, b)` via Step 1 (`card_overlapping_divisible_pairs_eq_sum_div_sub`)!
     * For each `a₁, a₂, b₁, b₂ ∈ Icc 1 R` (`set a := Nat.lcm a₁ a₂ ≤ R^2`, `b := Nat.lcm b₁ b₂ ≤ R^2`, `c := a * b ≤ R^4 ≤ p^{1/30}`):
       Write `((X_c : ℕ) / u' : ℝ) = (X_c : ℝ) / (u' : ℝ) - (Int.fract ((X_c : ℝ) / (u' : ℝ)) - 1 / 2) - 1 / 2` (`at X_c = U / c` and `X_c = p / c`, so `-1/2 - (-1/2) = 0`!):
       `(C(a, b) : ℝ) = ((U / c : ℕ) - (p / c : ℕ) : ℝ) * (∑ u' ∈ Ioc (L₀ / a) (U₀ / a), 1 / (u' : ℝ)) - S_saw(U / c) + S_saw(p / c)`!
       **CRITICAL DECOMPOSITION OF THE MAIN TERM (`because lam can be negative!`)**:
       Write `((U / c : ℕ) - (p / c : ℕ) : ℝ) * (∑ u' ∈ Ioc (L₀ / a) (U₀ / a), 1 / (u' : ℝ)) = ((H : ℝ) / ((a : ℝ) * (b : ℝ))) * Real.log 2 + Err(a, b)` where:
       - `|((U / c : ℕ) - (p / c : ℕ) : ℝ) - (H : ℝ) / (c : ℝ)| ≤ 1` (`since X / c = (X : ℝ)/c - fract`, difference of two `fract`s has `|·| ≤ 1`!),
       - `|(∑ u' ∈ Ioc (L₀ / a) (U₀ / a), 1 / (u' : ℝ)) - Real.log 2| ≤ 32 * (a : ℝ) / Real.sqrt (p : ℝ)`:
         Prove this cleanly in 35 lines using `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le` (`at N₁ := L₀ / a ≥ 1` and `N₂ := U₀ / a ≥ N₁`):
         `|(∑_{Ioc N₁ N₂} 1/u') - Real.log ((N₂ : ℝ) / (N₁ : ℝ))| ≤ 2 / (N₁ : ℝ)`, and since `N₂ = Nat.sqrt U / a` (`√p / a - 2 ≤ N₂ ≤ 2 √p / a`, more precisely `|N₂ - √p / a| ≤ 2`) and `N₁ = (p / H) / a = p / (H * a)` (`|N₁ - √p / (2 * a)| ≤ 2`), `|(N₂ : ℝ) / (N₁ : ℝ) - 2| ≤ 16 * a / √p`, and `|Real.log (2 + δ) - Real.log 2| = |Real.log (1 + δ / 2)| ≤ |δ|` (`via Real.log_le_sub_one_of_pos` on both `1 + δ/2` and `1 / (1 + δ/2)`)!
       - Thus `|Err(a, b)| ≤ 1 * (Real.log 2 + 1) + ((H : ℝ) / (c : ℝ)) * (32 * (a : ℝ) / Real.sqrt (p : ℝ)) ≤ 2 + 128` (`since H ≤ 4 √p` and `a / c = 1 / b ≤ 1` — WAIT: CHECK THAT!! `((H : ℝ) / (a * b)) * (32 * a / √p) = 32 * (H / √p) / b ≤ 128` EVEN WITHOUT CANCELING `R`!!)!
       - Sum `|lam a₁ * lam a₂ * lam b₁ * lam b₂| * (|Err(a, b)| + |S_saw(U/c)| + |S_saw(p/c)|)` over `R^4` tuples (`|lam| ≤ 1`):
         `≤ R^4 * (130 + 2 * C_s * (2 * p)^{11/24}) ≪ p^{1/30 + 11/24} = p^{59/120} ≪ H / (Real.log p)^2`!
       - And the factored main term `(H * Real.log 2) * (∑_{a₁, a₂} lam a₁ * lam a₂ / lcm(a₁, a₂)) * (∑_{b₁, b₂} lam b₁ * lam b₂ / lcm(b₁, b₂))` is `≤ (H * Real.log 2) * (1 / Real.log R)^2 ≤ 57600 * Real.log 2 * H / (Real.log p)^2`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T128.1 (Exact 2D Divisibility Counting Identity on Cofactor Hyperbola Slices)**:
For `p ≤ U` and `1 ≤ a, b`, the number of pairs `(u, v)` with `u ∈ Ioc L₀ U₀`, `a ∣ u`, `v ∈ Ioc (p / u) (U / u)`,
and `b ∣ v` equals `∑_{u' ∈ Ioc (L₀ / a) (U₀ / a)} ((U / (a * b)) / u' - (p / (a * b)) / u')`. -/
theorem card_overlapping_divisible_pairs_eq_sum_div_sub {p U L₀ U₀ a b : ℕ}
    (hpU : p ≤ U) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Finset.Ioc L₀ U₀).filter (fun u ↦ a ∣ u)).sigma
      (fun u ↦ (Finset.Ioc (p / u) (U / u)).filter (fun v ↦ b ∣ v))).card =
      ∑ u' ∈ Finset.Ioc (L₀ / a) (U₀ / a),
        ((U / (a * b)) / u' - (p / (a * b)) / u') := by
  have _ := hpU
  rw [Finset.card_sigma]
  refine (Finset.sum_bij (fun u' _ ↦ a * u') ?_ ?_ ?_ ?_).symm
  · intro u' hu'
    rw [Finset.mem_Ioc] at hu'
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right a u'⟩
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul ha).mp hu'.1
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha).mp hu'.2
  · intro u₁ _ u₂ _ h
    exact Nat.mul_left_cancel ha h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hu
    refine ⟨u / a, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hu.2⟩
    · refine (Nat.div_lt_iff_lt_mul ha).mpr ?_
      rw [mul_comm, Nat.mul_div_cancel' hu.2]
      exact hu.1.1
    · exact Nat.div_le_div_right hu.1.2
  · intro u' hu'
    have hu'_pos : 0 < u' := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hu').1
    rw [← Nat.card_Ioc ((p / (a * b)) / u') ((U / (a * b)) / u')]
    refine Finset.card_bij (fun v' _ ↦ b * v') ?_ ?_ ?_
    · intro v' hv'
      rw [Finset.mem_Ioc] at hv'
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right b v'⟩
      · refine (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hu'_pos)).mpr ?_
        have h1 : p / (a * b) < v' * u' := (Nat.div_lt_iff_lt_mul hu'_pos).mp hv'.1
        have h2 : p < v' * u' * (a * b) := (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hb)).mp h1
        calc
          p < v' * u' * (a * b) := h2
          _ = b * v' * (a * u') := by ring
      · refine (Nat.le_div_iff_mul_le (Nat.mul_pos ha hu'_pos)).mpr ?_
        have h1 : v' * u' ≤ U / (a * b) := (Nat.le_div_iff_mul_le hu'_pos).mp hv'.2
        have h2 : v' * u' * (a * b) ≤ U := (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mp h1
        calc
          b * v' * (a * u') = v' * u' * (a * b) := by ring
          _ ≤ U := h2
    · intro v₁ _ v₂ _ h
      exact Nat.mul_left_cancel hb h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hv
      refine ⟨v / b, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hv.2⟩
      · refine (Nat.div_lt_iff_lt_mul hu'_pos).mpr ?_
        refine (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hb)).mpr ?_
        have h1 : p < v * (a * u') := (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hu'_pos)).mp hv.1.1
        calc
          p < v * (a * u') := h1
          _ = b * (v / b) * (a * u') := by rw [Nat.mul_div_cancel' hv.2]
          _ = v / b * u' * (a * b) := by ring
      · refine (Nat.le_div_iff_mul_le hu'_pos).mpr ?_
        refine (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr ?_
        have h1 : v * (a * u') ≤ U := (Nat.le_div_iff_mul_le (Nat.mul_pos ha hu'_pos)).mp hv.1.2
        calc
          v / b * u' * (a * b) = b * (v / b) * (a * u') := by ring
          _ = v * (a * u') := by rw [Nat.mul_div_cancel' hv.2]
          _ ≤ U := h1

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
  have hcast :
      (((Finset.Ioc L₀ U₀).filter (fun u ↦ a ∣ u)).sigma
        (fun u ↦ (Finset.Ioc (p / u) (U / u)).filter (fun v ↦ b ∣ v))).card =
      ∑ u' ∈ Finset.Ioc (L₀ / a) (U₀ / a),
        ((U / (a * b)) / u' - (p / (a * b)) / u') := hid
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
  rw [hcard_eq, hcast, Nat.cast_sum]

private lemma abs_sum_inv_Ioc_sub_log_two_le {N₁ N₂ a : ℕ} {pR : ℝ}
    (hN₁ : 1 ≤ N₁) (hN₁₂ : N₁ ≤ N₂) (ha : 1 ≤ a) (hpR : 4 ≤ pR)
    (hN₂_bd : |(N₂ : ℝ) - pR / (a : ℝ)| ≤ 2)
    (hN₁_bd : |(N₁ : ℝ) - pR / (2 * (a : ℝ))| ≤ 9 / 4)
    (hN₁_low : pR / (4 * (a : ℝ)) ≤ (N₁ : ℝ))
    (hsmall : 26 * (a : ℝ) ≤ pR / 2) :
    |(∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) - Real.log 2| ≤ 34 * (a : ℝ) / pR := by
  have hpR_pos : 0 < pR := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (le_trans hN₁ hN₁₂)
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
  have hEM₁ := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hN₁
  have hEM₂ := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (le_trans hN₁ hN₁₂)
  have hharm_log :
      |(∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) -
          (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ))| ≤
        8 * (a : ℝ) / pR := by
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
      one_div_le_one_div_of_le hN₁_pos (by exact_mod_cast hN₁₂)
    have hN₁_inv : 2 / (N₁ : ℝ) ≤ 8 * (a : ℝ) / pR := by
      have h1 : 1 / (N₁ : ℝ) ≤ 1 / (pR / (4 * (a : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) hN₁_low
      have h2 : 2 * (1 / (N₁ : ℝ)) ≤ 2 * (1 / (pR / (4 * (a : ℝ)))) := by linarith
      have h3 : 2 * (1 / (N₁ : ℝ)) = 2 / (N₁ : ℝ) := by ring
      have h4 : 2 * (1 / (pR / (4 * (a : ℝ)))) = 8 * (a : ℝ) / pR := by
        field_simp [hpR_pos.ne', ha_pos.ne']
        ring
      linarith
    have hsum_inv : 1 / (N₂ : ℝ) + 1 / (N₁ : ℝ) ≤ 2 / (N₁ : ℝ) := by
      have : 2 / (N₁ : ℝ) = 1 / (N₁ : ℝ) + 1 / (N₁ : ℝ) := by ring
      linarith
    linarith
  have hdiff_N : |(N₂ : ℝ) - 2 * (N₁ : ℝ)| ≤ 13 / 2 := by
    have hid :
        (N₂ : ℝ) - 2 * (N₁ : ℝ) =
          ((N₂ : ℝ) - pR / (a : ℝ)) - 2 * ((N₁ : ℝ) - pR / (2 * (a : ℝ))) := by
      field_simp [ha_pos.ne']
      ring
    rw [hid]
    have htri := abs_sub ((N₂ : ℝ) - pR / (a : ℝ)) (2 * ((N₁ : ℝ) - pR / (2 * (a : ℝ))))
    have h2 : |2 * ((N₁ : ℝ) - pR / (2 * (a : ℝ)))| = 2 * |(N₁ : ℝ) - pR / (2 * (a : ℝ))| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  have hratio_bd : |(N₂ : ℝ) / (N₁ : ℝ) - 2| ≤ 26 * (a : ℝ) / pR := by
    have hid : (N₂ : ℝ) / (N₁ : ℝ) - 2 = ((N₂ : ℝ) - 2 * (N₁ : ℝ)) / (N₁ : ℝ) := by
      field_simp [hN₁_pos.ne']
    rw [hid, abs_div, abs_of_pos hN₁_pos]
    have h1 : |(N₂ : ℝ) - 2 * (N₁ : ℝ)| / (N₁ : ℝ) ≤ (13 / 2) / (pR / (4 * (a : ℝ))) :=
      div_le_div₀ (by positivity) hdiff_N (by positivity) hN₁_low
    have h2 : (13 / 2) / (pR / (4 * (a : ℝ))) = 26 * (a : ℝ) / pR := by
      field_simp [hpR_pos.ne', ha_pos.ne']
      ring
    linarith
  set r : ℝ := ((N₂ : ℝ) / (N₁ : ℝ)) / 2
  have hr_bd : |r - 1| ≤ 13 * (a : ℝ) / pR := by
    have hid : r - 1 = ((N₂ : ℝ) / (N₁ : ℝ) - 2) / 2 := by
      dsimp [r]
      ring
    rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hhalf : (26 * (a : ℝ) / pR) / 2 = 13 * (a : ℝ) / pR := by ring
    linarith only [hratio_bd, hhalf]
  have hr_small : 13 * (a : ℝ) / pR ≤ 1 / 4 := by
    rw [div_le_iff₀ hpR_pos]
    linarith
  have hr_low : 3 / 4 ≤ r := by
    have h := (abs_le.mp hr_bd).1
    linarith
  have hr_pos : 0 < r := by linarith
  have hlog_r : |Real.log r| ≤ 2 * |r - 1| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hinv : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
      rw [Real.log_inv] at hinv
      have hle : r⁻¹ - 1 ≤ 2 * |r - 1| := by
        have hid : r⁻¹ - 1 = (1 - r) / r := by
          field_simp [hr_pos.ne']
        rw [hid]
        have hnum : 1 - r ≤ |r - 1| := by
          have := neg_le_abs (r - 1)
          linarith
        have h1 : (1 - r) / r ≤ |r - 1| / (3 / 4) :=
          div_le_div₀ (abs_nonneg _) hnum (by norm_num) hr_low
        have h2 : |r - 1| / (3 / 4) = (4 / 3) * |r - 1| := by ring
        have h3 : (4 / 3) * |r - 1| ≤ 2 * |r - 1| := by
          have := abs_nonneg (r - 1)
          linarith
        linarith
      linarith
    · have hle : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
      have habs : r - 1 ≤ |r - 1| := le_abs_self _
      have hnonneg : 0 ≤ |r - 1| := abs_nonneg _
      linarith
  have hlog_eq : Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) - Real.log 2 = Real.log r := by
    rw [← Real.log_div hN₂_pos.ne' hN₁_pos.ne']
    have hmul : (N₂ : ℝ) / (N₁ : ℝ) = r * 2 := by
      dsimp [r]
      ring
    rw [hmul, Real.log_mul hr_pos.ne' (by norm_num)]
    ring
  have hlog_bd : |Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) - Real.log 2| ≤ 26 * (a : ℝ) / pR := by
    rw [hlog_eq]
    have h2 : 2 * (13 * (a : ℝ) / pR) = 26 * (a : ℝ) / pR := by ring
    linarith
  have htri :
      |(∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) - Real.log 2| ≤
        |(∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) -
            (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ))| +
          |Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) - Real.log 2| := by
    have hid :
        (∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) - Real.log 2 =
          ((∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)) -
              (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ))) +
            (Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) - Real.log 2) := by ring
    rw [hid]
    exact abs_add_le _ _
  have hsum_34 : 8 * (a : ℝ) / pR + 26 * (a : ℝ) / pR = 34 * (a : ℝ) / pR := by ring
  linarith

private lemma large_p_pair_err_bound {p U H L₀ U₀ a b : ℕ} {C_s : ℝ}
    (hp_pos : (0 : ℝ) < (p : ℝ)) (hp_le_U : p ≤ U) (hU_eq : U = p + H) (hU_le_2p : U ≤ 2 * p)
    (hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ)) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ha_le_p60 : (a : ℝ) ≤ (p : ℝ) ^ (1 / 60 : ℝ))
    (hc_le_p30 : ((a * b : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / 30 : ℝ))
    (hp29_60_ge : (100 : ℝ) ≤ (p : ℝ) ^ (29 / 60 : ℝ))
    (hp13_90_ge : (4 : ℝ) ≤ (p : ℝ) ^ (13 / 90 : ℝ))
    (hp_ge_16 : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ))
    (hU0_bd : |(U₀ : ℝ) - Real.sqrt (p : ℝ)| ≤ 1)
    (hL0_bd : |(L₀ : ℝ) - Real.sqrt (p : ℝ) / 2| ≤ 5 / 4)
    (hL0_le_U0 : L₀ ≤ U₀) (hCs_pos : 0 < C_s)
    (hsaw_bound : ∀ X A B : ℕ, 1 ≤ X → (B : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) →
      |∑ d ∈ Finset.Ioc A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        C_s * (X : ℝ) ^ (11 / 24 : ℝ)) :
    |((∑ u' ∈ Finset.Ioc (L₀ / a) (U₀ / a),
        (((U / (a * b)) / u' - (p / (a * b)) / u' : ℕ) : ℝ)) -
        ((H : ℝ) / ((a * b : ℕ) : ℝ)) * Real.log 2)| ≤
      104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ) := by
  set c := a * b
  have hc1 : 1 ≤ c := Nat.mul_pos ha1 hb1
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hsqrt_p_eq : Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (p : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N₁ := L₀ / a
  set N₂ := U₀ / a
  have hN₁₂ : N₁ ≤ N₂ := Nat.div_le_div_right hL0_le_U0
  have hsqrt_div_a_ge : 52 * (a : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have h1 : 52 * (a : ℝ) ≤ 52 * (p : ℝ) ^ (1 / 60 : ℝ) := by linarith
    have h2 : 52 * (p : ℝ) ^ (1 / 60 : ℝ) ≤ (p : ℝ) ^ (29 / 60 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (p : ℝ) ^ (29 / 60 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    linarith
  have hN₂_bd : |(N₂ : ℝ) - Real.sqrt (p : ℝ) / (a : ℝ)| ≤ 2 := by
    have hN₂_le : (N₂ : ℝ) ≤ (U₀ : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_posR]
      exact_mod_cast Nat.div_mul_le_self U₀ a
    have hN₂_gt : (U₀ : ℝ) / (a : ℝ) - 1 < (N₂ : ℝ) := by
      have hlt : U₀ < (N₂ + 1) * a := (Nat.div_lt_iff_lt_mul ha1).mp (Nat.lt_succ_self N₂)
      have hltR : (U₀ : ℝ) < ((N₂ : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ ha_posR]
      linarith
    have h1 : |(N₂ : ℝ) - (U₀ : ℝ) / (a : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(U₀ : ℝ) / (a : ℝ) - Real.sqrt (p : ℝ) / (a : ℝ)| ≤ 1 / (a : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos ha_posR]
      exact div_le_div_of_nonneg_right hU0_bd ha_posR.le
    have h3 : 1 / (a : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha1) ha_posR.le
    have htri : |(N₂ : ℝ) - Real.sqrt (p : ℝ) / (a : ℝ)| ≤
        |(N₂ : ℝ) - (U₀ : ℝ) / (a : ℝ)| + |(U₀ : ℝ) / (a : ℝ) - Real.sqrt (p : ℝ) / (a : ℝ)| := by
      have hid : (N₂ : ℝ) - Real.sqrt (p : ℝ) / (a : ℝ) =
          ((N₂ : ℝ) - (U₀ : ℝ) / (a : ℝ)) + ((U₀ : ℝ) / (a : ℝ) - Real.sqrt (p : ℝ) / (a : ℝ)) := by ring
      rw [hid]
      exact abs_add_le _ _
    linarith
  have hN₁_bd : |(N₁ : ℝ) - Real.sqrt (p : ℝ) / (2 * (a : ℝ))| ≤ 9 / 4 := by
    have hN₁_le : (N₁ : ℝ) ≤ (L₀ : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_posR]
      exact_mod_cast Nat.div_mul_le_self L₀ a
    have hN₁_gt : (L₀ : ℝ) / (a : ℝ) - 1 < (N₁ : ℝ) := by
      have hlt : L₀ < (N₁ + 1) * a := (Nat.div_lt_iff_lt_mul ha1).mp (Nat.lt_succ_self N₁)
      have hltR : (L₀ : ℝ) < ((N₁ : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ ha_posR]
      linarith
    have h1 : |(N₁ : ℝ) - (L₀ : ℝ) / (a : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(L₀ : ℝ) / (a : ℝ) - Real.sqrt (p : ℝ) / (2 * (a : ℝ))| ≤ (5 / 4) / (a : ℝ) := by
      have hid : (L₀ : ℝ) / (a : ℝ) - Real.sqrt (p : ℝ) / (2 * (a : ℝ)) =
          ((L₀ : ℝ) - Real.sqrt (p : ℝ) / 2) / (a : ℝ) := by
        field_simp [ha_posR.ne']
      rw [hid, abs_div, abs_of_pos ha_posR]
      exact div_le_div_of_nonneg_right hL0_bd ha_posR.le
    have h3 : (5 / 4) / (a : ℝ) ≤ 5 / 4 := by
      rw [div_le_iff₀ ha_posR]
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      linarith
    have htri : |(N₁ : ℝ) - Real.sqrt (p : ℝ) / (2 * (a : ℝ))| ≤
        |(N₁ : ℝ) - (L₀ : ℝ) / (a : ℝ)| +
          |(L₀ : ℝ) / (a : ℝ) - Real.sqrt (p : ℝ) / (2 * (a : ℝ))| := by
      have hid : (N₁ : ℝ) - Real.sqrt (p : ℝ) / (2 * (a : ℝ)) =
          ((N₁ : ℝ) - (L₀ : ℝ) / (a : ℝ)) +
            ((L₀ : ℝ) / (a : ℝ) - Real.sqrt (p : ℝ) / (2 * (a : ℝ))) := by ring
      rw [hid]
      exact abs_add_le _ _
    linarith
  have hN₁_low : Real.sqrt (p : ℝ) / (4 * (a : ℝ)) ≤ (N₁ : ℝ) := by
    have hsub := (abs_le.mp hN₁_bd).1
    have h94 : (9 / 4 : ℝ) ≤ Real.sqrt (p : ℝ) / (4 * (a : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hid : Real.sqrt (p : ℝ) / (2 * (a : ℝ)) = 2 * (Real.sqrt (p : ℝ) / (4 * (a : ℝ))) := by
      ring
    linarith
  have hN₁_ge1 : 1 ≤ N₁ := by
    have h1 : (1 : ℝ) < (N₁ : ℝ) := by
      have h2 : 13 ≤ Real.sqrt (p : ℝ) / (4 * (a : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact (Nat.cast_lt.mp h1).le
  have hM₂_bd := abs_sum_inv_Ioc_sub_log_two_le hN₁_ge1 hN₁₂ ha1
    (by linarith [hsqrt_p_eq, hp_ge_16]) hN₂_bd hN₁_bd hN₁_low (by linarith)
  set M₂ := ∑ u' ∈ Finset.Ioc N₁ N₂, (1 : ℝ) / (u' : ℝ)
  have hM₂_abs : |M₂| ≤ 2 := by
    have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h34_le : 34 * (a : ℝ) / Real.sqrt (p : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have htri : |M₂| ≤ |M₂ - Real.log 2| + |Real.log 2| := by
      calc
        |M₂| = |(M₂ - Real.log 2) + Real.log 2| := by ring_nf
        _ ≤ |M₂ - Real.log 2| + |Real.log 2| := abs_add_le (M₂ - Real.log 2) (Real.log 2)
    rw [abs_of_pos hlog2_pos] at htri
    linarith only [htri, hM₂_bd, h34_le, hlog2_lt]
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
  have hErr_bd : |M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log 2| ≤ 104 := by
    have hid :
        M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log 2 =
          (M₁ - (H : ℝ) / (c : ℝ)) * M₂ + ((H : ℝ) / (c : ℝ)) * (M₂ - Real.log 2) := by ring
    rw [hid]
    have h1 : |(M₁ - (H : ℝ) / (c : ℝ)) * M₂| ≤ 2 := by
      rw [abs_mul]
      have hm := mul_le_mul hM₁_bd hM₂_abs (abs_nonneg _) (by norm_num)
      linarith only [hm]
    have h2 : |((H : ℝ) / (c : ℝ)) * (M₂ - Real.log 2)| ≤ 102 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hprod : ((H : ℝ) / (c : ℝ)) * |M₂ - Real.log 2| ≤
          ((3 * Real.sqrt (p : ℝ)) / ((a : ℝ) * (b : ℝ))) *
            (34 * (a : ℝ) / Real.sqrt (p : ℝ)) := by
        refine mul_le_mul ?_ hM₂_bd (abs_nonneg _) (by positivity)
        have hc_eq : (c : ℝ) = (a : ℝ) * (b : ℝ) := by dsimp [c]; push_cast; rfl
        rw [hc_eq]
        exact div_le_div_of_nonneg_right hH_le_3sqrt (by positivity)
      have hcancel :
          ((3 * Real.sqrt (p : ℝ)) / ((a : ℝ) * (b : ℝ))) *
              (34 * (a : ℝ) / Real.sqrt (p : ℝ)) =
            102 / (b : ℝ) := by
        have hsqrt_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
        field_simp [ha_posR.ne', hb_posR.ne', hsqrt_ne]
        ring
      have h102 : 102 / (b : ℝ) ≤ 102 := div_le_self (by norm_num) (by exact_mod_cast hb1)
      linarith only [hprod, hcancel, h102]
    exact le_trans (abs_add_le _ _) (by linarith only [h1, h2])
  have hpc_low : (1 / 2 : ℝ) * (p : ℝ) ^ (29 / 30 : ℝ) ≤ ((p / c : ℕ) : ℝ) := by
    have h1 : (p : ℝ) / (c : ℝ) - 1 < ((p / c : ℕ) : ℝ) := by
      have hlt : p < (p / c + 1) * c := (Nat.div_lt_iff_lt_mul hc1).mp (Nat.lt_succ_self _)
      have hltR : (p : ℝ) < (((p / c : ℕ) : ℝ) + 1) * (c : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hc_posR]
      linarith only [hltR]
    have h2 : (p : ℝ) ^ (29 / 30 : ℝ) ≤ (p : ℝ) / (c : ℝ) := by
      rw [le_div_iff₀ hc_posR]
      calc
        (p : ℝ) ^ (29 / 30 : ℝ) * (c : ℝ) ≤ (p : ℝ) ^ (29 / 30 : ℝ) * (p : ℝ) ^ (1 / 30 : ℝ) :=
          mul_le_mul_of_nonneg_left hc_le_p30 (by positivity)
        _ = (p : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          have : (29 / 30 + 1 / 30 : ℝ) = 1 := by norm_num
          rw [this, Real.rpow_one]
    have hge2 : (2 : ℝ) ≤ (p : ℝ) ^ (29 / 30 : ℝ) := by
      have h29_ge : (p : ℝ) ^ (29 / 60 : ℝ) ≤ (p : ℝ) ^ (29 / 30 : ℝ) := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          have : (4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hp_ge_16]
          nlinarith only [this, hsqrt_p_eq, Real.sq_sqrt hp_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      linarith only [hp29_60_ge, h29_ge]
    linarith only [h1, h2, hge2]
  have hpc_ge1 : 1 ≤ p / c := by
    have h29_ge100 : (100 : ℝ) ≤ (p : ℝ) ^ (29 / 30 : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        have hsq : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := hp_ge_16
        rw [← hsqrt_p_eq] at hsq
        nlinarith only [hsq, Real.sq_sqrt hp_pos.le]
      exact le_trans hp29_60_ge (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
    have h1 : (1 : ℝ) < ((p / c : ℕ) : ℝ) := by linarith only [hpc_low, h29_ge100]
    exact (Nat.cast_lt.mp h1).le
  have hUc_ge1 : 1 ≤ U / c := le_trans hpc_ge1 (Nat.div_le_div_right hp_le_U)
  have hN₂_rpow : (N₂ : ℝ) ≤ ((p / c : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    have hN₂_le : (N₂ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have hN₂_sub := (abs_le.mp hN₂_bd).2
      have hdiv : Real.sqrt (p : ℝ) / (a : ℝ) ≤ Real.sqrt (p : ℝ) :=
        div_le_self (Real.sqrt_nonneg _) (by exact_mod_cast ha1)
      linarith only [hN₂_sub, hdiv, hsqrt_p_eq, hp_ge_16]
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
      have h3 : (1 / 2 : ℝ) * (p : ℝ) ^ (29 / 45 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) * (p : ℝ) ^ (29 / 45 : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf (by positivity)
      linarith only [hpow, h3]
    have hrhs2 : ((1 / 2 : ℝ) * (p : ℝ) ^ (29 / 30 : ℝ)) ^ (2 / 3 : ℝ) ≤
        ((p / c : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hpc_low (by norm_num)
    linarith only [hN₂_le, hrhs, hrhs2]
  have hN₂_rpow_U : (N₂ : ℝ) ≤ ((U / c : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    refine le_trans hN₂_rpow (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    exact_mod_cast Nat.div_le_div_right hp_le_U
  have hsaw_U := hsaw_bound (U / c) N₁ N₂ hUc_ge1 hN₂_rpow_U
  have hsaw_p := hsaw_bound (p / c) N₁ N₂ hpc_ge1 hN₂_rpow
  have hUc_le_2p : ((U / c : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast le_trans (Nat.div_le_self U c) hU_le_2p
  have hpc_le_2p : ((p / c : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast le_trans (Nat.div_le_self p c) (by omega)
  have hsaw_U_le :
      |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| ≤
        C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ) := by
    refine le_trans hsaw_U (mul_le_mul_of_nonneg_left ?_ hCs_pos.le)
    exact Real.rpow_le_rpow (by positivity) hUc_le_2p (by norm_num)
  have hsaw_p_le :
      |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| ≤
        C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ) := by
    refine le_trans hsaw_p (mul_le_mul_of_nonneg_left ?_ hCs_pos.le)
    exact Real.rpow_le_rpow (by positivity) hpc_le_2p (by norm_num)
  rw [hsum_id]
  have hid :
      (M₁ * M₂ -
          ∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2) +
          ∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) -
          ((H : ℝ) / (c : ℝ)) * Real.log 2 =
        (M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log 2) -
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) +
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) := by ring
  rw [hid]
  have htri1 :
      |(M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log 2) -
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)) +
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2))| ≤
        |(M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log 2) -
            (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2))| +
          |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((p / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| :=
    abs_add_le _ _
  have htri2 :
      |(M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log 2) -
          (∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2))| ≤
        |M₁ * M₂ - ((H : ℝ) / (c : ℝ)) * Real.log 2| +
          |∑ u' ∈ Finset.Ioc N₁ N₂, (Int.fract (((U / c : ℕ) : ℝ) / (u' : ℝ)) - 1 / 2)| :=
    abs_sub _ _
  linarith

/-- **T128.2 (Unconditional `O(H / log p_n) = o(H)` Semiprime `log`-Sum on Overlapping Top Octave `(p_n / H, ⌊√U_n⌋]`)**:
Eliminates 100% of the non-disjoint overlapping balanced-semiprime band (`solving Pruned #17`) via a dispersion-free
2D Selberg sieve at `R = ⌊p_n^{1/120}⌋` paired with the all-scale `O(X^{11/24})` smooth sawtooth bound. -/
theorem exists_overlapping_octave_semiprime_log_sum_le_of_selberg_and_sawtooth
    (hsel : ∃ lam : ℕ → ℕ → ℝ, ∀ R : ℕ, 2 ≤ R →
      lam R 1 = 1 ∧
      (∀ d : ℕ, R < d → lam R d = 0) ∧
      (∀ d : ℕ, |lam R d| ≤ 1) ∧
      (∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → p ≤ R → ¬ p ∣ m) →
        (∑ d ∈ m.divisors, lam R d) ^ 2 = 1) ∧
      0 ≤ (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        lam R a₁ * lam R a₂ / (Nat.lcm a₁ a₂ : ℝ)) ∧
      (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        lam R a₁ * lam R a₂ / (Nat.lcm a₁ a₂ : ℝ)) ≤ 1 / Real.log (R : ℝ))
    (hsaw : ∃ C_s : ℝ, 0 < C_s ∧ ∀ X A B : ℕ, 1 ≤ X →
      (B : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) →
      |∑ d ∈ Finset.Ioc A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        C_s * (X : ℝ) ^ (11 / 24 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      (∑ q₁ ∈ (Finset.Ioc (nthPrime n / andricaSpan n) (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime,
        ∑ q₂ ∈ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter Nat.Prime,
          Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤
        C * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) := by
  obtain ⟨lam, hlam⟩ := hsel
  obtain ⟨C_s, hCs_pos, hsaw_bound⟩ := hsaw
  refine ⟨2 * (480 * Real.log 2) ^ 2 + 2 * (57600 * Real.log 2 + 3000000 + 120000 * C_s) + 1,
    by positivity, ?_⟩
  intro n hp7
  set p := nthPrime n
  set H := andricaSpan n
  set U := counterexampleUpper n
  set L₀ := p / H
  set U₀ := Nat.sqrt U
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have h2sqrt_lt_H : 2 * Real.sqrt (p : ℝ) < (H : ℝ) := by
    have hfl : 2 * Real.sqrt (p : ℝ) < (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    change 2 * Real.sqrt (p : ℝ) < ((1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ)
    push_cast
    linarith
  have hH_le_1_add : (H : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    change ((1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ)
    push_cast
    linarith
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast (by omega : 4 ≤ p)
    linarith
  have hH_le_p : H ≤ p := by
    have hp7R : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    have hsq_lt : (2 * Real.sqrt (p : ℝ)) ^ 2 < ((p : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_pos.le]
      nlinarith
    have h2s_lt : 2 * Real.sqrt (p : ℝ) < (p : ℝ) - 1 := by nlinarith
    have hH_lt : (H : ℝ) < (p : ℝ) := by linarith
    exact (Nat.cast_lt.mp hH_lt).le
  have hU_le_2p : U ≤ 2 * p := by omega
  have hH_pos : 0 < H := by
    change 0 < 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊
    omega
  have hlogU_le : Real.log (U : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (p : ℝ)) :=
      Real.log_le_log hU_pos (by exact_mod_cast hU_le_2p)
    have h2 : Real.log (2 * (p : ℝ)) = Real.log 2 + Real.log (p : ℝ) :=
      Real.log_mul (by norm_num) hp_pos.ne'
    have hlog2_le_p : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ p))
    linarith
  set S₁ := (Finset.Ioc L₀ U₀).filter Nat.Prime
  set S₂ : ℕ → Finset ℕ := fun q₁ ↦ (Finset.Ioc (max q₁ (p / q₁)) (U / q₁)).filter Nat.Prime
  set S_pairs := S₁.sigma S₂
  have hS_pairs_mem :
      ∀ z ∈ S_pairs, z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1 * z.2 ∈ Finset.Ioc p U := by
    intro z hz
    rcases Finset.mem_sigma.mp hz with ⟨hz1, hz2⟩
    have hq1 : z.1.Prime := (Finset.mem_filter.mp hz1).2
    have hz2' := Finset.mem_filter.mp hz2
    have hq2 : z.2.Prime := hz2'.2
    have hz2_ioc := Finset.mem_Ioc.mp hz2'.1
    have h12 : z.1 ≤ z.2 := le_trans (le_max_left _ _) hz2_ioc.1.le
    have hp_div_lt : p / z.1 < z.2 := lt_of_le_of_lt (le_max_right _ _) hz2_ioc.1
    have hp_lt_mul : p < z.1 * z.2 := by
      have h := (Nat.div_lt_iff_lt_mul hq1.pos).mp hp_div_lt
      rwa [mul_comm] at h
    have hmul_le_U : z.1 * z.2 ≤ U := by
      have h := (Nat.le_div_iff_mul_le hq1.pos).mp hz2_ioc.2
      rwa [mul_comm] at h
    exact ⟨hq1, hq2, h12, Finset.mem_Ioc.mpr ⟨hp_lt_mul, hmul_le_U⟩⟩
  have hsum_le_card_log :
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂ q₁, Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤
        (S_pairs.card : ℝ) * (2 * Real.log (p : ℝ)) := by
    calc
      (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂ q₁, Real.log ((q₁ * q₂ : ℕ) : ℝ))
          = ∑ z ∈ S_pairs, Real.log ((z.1 * z.2 : ℕ) : ℝ) := by
              exact (Finset.sum_sigma S₁ S₂ (fun z ↦ Real.log ((z.1 * z.2 : ℕ) : ℝ))).symm
      _ ≤ ∑ _z ∈ S_pairs, 2 * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            obtain ⟨hq1, hq2, _, hz_ioc⟩ := hS_pairs_mem z hz
            have hz_pos : 0 < z.1 * z.2 := Nat.mul_pos hq1.pos hq2.pos
            have hz_le_U : z.1 * z.2 ≤ U := (Finset.mem_Ioc.mp hz_ioc).2
            have hlog_le : Real.log ((z.1 * z.2 : ℕ) : ℝ) ≤ Real.log (U : ℝ) :=
              Real.log_le_log (by exact_mod_cast hz_pos) (by exact_mod_cast hz_le_U)
            linarith
      _ = (S_pairs.card : ℝ) * (2 * Real.log (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hsmall_p : (p : ℝ) < (2 : ℝ) ^ (480 : ℝ)
  · have hcard_le_H : S_pairs.card ≤ H := by
      have h1 : S_pairs.card ≤ (Finset.Ioc p U).card := by
        refine Finset.card_le_card_of_injOn (fun z ↦ z.1 * z.2) ?_ ?_
        · intro z hz
          exact (hS_pairs_mem z hz).2.2.2
        · intro z₁ hz₁ z₂ hz₂ heq
          dsimp only at heq
          obtain ⟨hp1, hq1, hle1, _⟩ := hS_pairs_mem z₁ hz₁
          obtain ⟨hp2, hq2, hle2, _⟩ := hS_pairs_mem z₂ hz₂
          have hdvd1 : z₁.1 ∣ z₂.1 * z₂.2 := by
            rw [← heq]
            exact dvd_mul_right z₁.1 z₁.2
          have hcase1 : z₁.1 = z₂.1 ∨ z₁.1 = z₂.2 := by
            rcases hp1.dvd_mul.mp hdvd1 with h | h
            · exact Or.inl ((Nat.dvd_prime hp2).mp h |>.resolve_left hp1.ne_one)
            · exact Or.inr ((Nat.dvd_prime hq2).mp h |>.resolve_left hp1.ne_one)
          have hdvd2 : z₂.1 ∣ z₁.1 * z₁.2 := by
            rw [heq]
            exact dvd_mul_right z₂.1 z₂.2
          have hcase2 : z₂.1 = z₁.1 ∨ z₂.1 = z₁.2 := by
            rcases hp2.dvd_mul.mp hdvd2 with h | h
            · exact Or.inl ((Nat.dvd_prime hp1).mp h |>.resolve_left hp2.ne_one)
            · exact Or.inr ((Nat.dvd_prime hq1).mp h |>.resolve_left hp2.ne_one)
          have hfst : z₁.1 = z₂.1 := by
            rcases hcase1 with h | h
            · exact h
            · rcases hcase2 with h' | h'
              · exact h'.symm
              · omega
          have hsnd : z₁.2 = z₂.2 := Nat.mul_left_cancel hp1.pos (by simpa [hfst] using heq)
          exact Sigma.ext hfst (heq_of_eq hsnd)
      have hcard_ioc : (Finset.Ioc p U).card = H := by
        rw [Nat.card_Ioc, hU_eq]
        omega
      omega
    have hlogp_lt : Real.log (p : ℝ) < 480 * Real.log 2 := by
      have h1 : Real.log (p : ℝ) < Real.log ((2 : ℝ) ^ (480 : ℝ)) :=
        Real.log_lt_log hp_pos hsmall_p
      rwa [Real.log_rpow (by norm_num)] at h1
    have hlog_sq : (Real.log (p : ℝ)) ^ 2 ≤ (480 * Real.log 2) ^ 2 := by
      have h1 : Real.log (p : ℝ) ≤ 480 * Real.log 2 := hlogp_lt.le
      nlinarith
    have hsmall_bound :
        (S_pairs.card : ℝ) * (2 * Real.log (p : ℝ)) ≤
          2 * (480 * Real.log 2) ^ 2 * (H : ℝ) / Real.log (p : ℝ) := by
      have h1 : (S_pairs.card : ℝ) * (2 * Real.log (p : ℝ)) ≤ (H : ℝ) * (2 * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le_H) (by positivity)
      have h2 : (H : ℝ) * (2 * Real.log (p : ℝ)) =
          (2 * (Real.log (p : ℝ)) ^ 2) * (H : ℝ) / Real.log (p : ℝ) := by
        field_simp [hlogp_pos.ne']
      have h3 : (2 * (Real.log (p : ℝ)) ^ 2) * (H : ℝ) / Real.log (p : ℝ) ≤
          2 * (480 * Real.log 2) ^ 2 * (H : ℝ) / Real.log (p : ℝ) := by
        rw [div_le_div_iff_of_pos_right hlogp_pos]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq (by norm_num))
          (by positivity)
      linarith
    have hfinal :
        2 * (480 * Real.log 2) ^ 2 * (H : ℝ) / Real.log (p : ℝ) ≤
          (2 * (480 * Real.log 2) ^ 2 + 2 * (57600 * Real.log 2 + 3000000 + 120000 * C_s) + 1) *
            (H : ℝ) / Real.log (p : ℝ) := by
      rw [div_le_div_iff_of_pos_right hlogp_pos]
      nlinarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
    exact le_trans hsum_le_card_log (le_trans hsmall_bound hfinal)
  · have hlarge_p : (2 : ℝ) ^ (480 : ℝ) ≤ (p : ℝ) := le_of_not_gt hsmall_p
    set R : ℕ := Nat.floor ((p : ℝ) ^ (1 / 120 : ℝ))
    have hp120_ge16 : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (1 / 120 : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge_p (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (480 * (1 / 120) : ℝ) = 16 := by
        have : (480 * (1 / 120) : ℝ) = (4 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
        norm_num
      linarith
    have hR16 : 16 ≤ R := Nat.le_floor hp120_ge16
    have hR2 : 2 ≤ R := by omega
    have hR_le : (R : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) := Nat.floor_le (by positivity)
    have hp240_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ (1 / 240 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (1 / 240 : ℝ) ≤ (p : ℝ) ^ (1 / 240 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge_p (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (480 * (1 / 240) : ℝ) = 4 := by
        have : (480 * (1 / 240) : ℝ) = (2 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
        norm_num
      linarith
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
    have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith only [hlogp_pos, hlogR_ge]
    have hlogR_inv : 1 / Real.log (R : ℝ) ≤ 240 / Real.log (p : ℝ) := by
      rw [div_le_div_iff₀ hlogR_pos hlogp_pos]
      linarith only [hlogR_ge]
    have hp59_120_ge : (6 : ℝ) ≤ (p : ℝ) ^ (59 / 120 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (59 / 120 : ℝ) ≤ (p : ℝ) ^ (59 / 120 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge_p (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (59 / 120) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith only [h1, h2, h3]
    have hp29_60_ge : (100 : ℝ) ≤ (p : ℝ) ^ (29 / 60 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (29 / 60 : ℝ) ≤ (p : ℝ) ^ (29 / 60 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge_p (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (29 / 60) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith only [h1, h2, h3]
    have hp13_90_ge : (4 : ℝ) ≤ (p : ℝ) ^ (13 / 90 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (13 / 90 : ℝ) ≤ (p : ℝ) ^ (13 / 90 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge_p (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (13 / 90) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith only [h1, h2, h3]
    have hp_ge_16 : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((2 : ℝ) ^ (480 : ℝ)) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge_p (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (7 : ℝ) ≤ (2 : ℝ) ^ (480 * (1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      linarith only [h1, h2, h3]
    have hsqrt_p_eq : Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (p : ℝ)
    have hR_lt_L0 : R < L₀ := by
      have hR1_le : (R : ℝ) + 1 ≤ 2 * (p : ℝ) ^ (1 / 120 : ℝ) := by
        linarith only [hR_le, hp120_ge16]
      have hH_le_rpow : (H : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        rwa [← hsqrt_p_eq]
      have hprod_le : (((R + 1) * H : ℕ) : ℝ) ≤ (p : ℝ) := by
        push_cast
        have h1 : ((R : ℝ) + 1) * (H : ℝ) ≤ (2 * (p : ℝ) ^ (1 / 120 : ℝ)) * (3 * (p : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hR1_le hH_le_rpow (by positivity) (by positivity)
        have h2 : (2 * (p : ℝ) ^ (1 / 120 : ℝ)) * (3 * (p : ℝ) ^ (1 / 2 : ℝ)) =
            6 * (p : ℝ) ^ (61 / 120 : ℝ) := by
          have hexp : (p : ℝ) ^ (1 / 120 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (61 / 120 : ℝ) := by
            rw [← Real.rpow_add hp_pos]
            norm_num
          linarith only [hexp]
        have h3 : 6 * (p : ℝ) ^ (61 / 120 : ℝ) ≤ (p : ℝ) ^ (59 / 120 : ℝ) * (p : ℝ) ^ (61 / 120 : ℝ) :=
          mul_le_mul_of_nonneg_right hp59_120_ge (by positivity)
        have h4 : (p : ℝ) ^ (59 / 120 : ℝ) * (p : ℝ) ^ (61 / 120 : ℝ) = (p : ℝ) := by
          rw [← Real.rpow_add hp_pos]
          have : (59 / 120 + 61 / 120 : ℝ) = 1 := by norm_num
          rw [this, Real.rpow_one]
        linarith only [h1, h2, h3, h4]
      have hprod_nat : (R + 1) * H ≤ p := Nat.cast_le.mp hprod_le
      have hR1_le_L0 : R + 1 ≤ L₀ := (Nat.le_div_iff_mul_le hH_pos).mpr hprod_nat
      omega
    have hU0_bd : |(U₀ : ℝ) - Real.sqrt (p : ℝ)| ≤ 1 := by
      have hU_le_sq : (U : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
        change (⌊(Real.sqrt (p : ℝ) + 1) ^ 2⌋₊ : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2
        exact Nat.floor_le (by positivity)
      have hsqrtU_le : Real.sqrt (U : ℝ) ≤ Real.sqrt (p : ℝ) + 1 :=
        (Real.sqrt_le_iff).mpr ⟨by positivity, hU_le_sq⟩
      have hp_le_U_R : (p : ℝ) ≤ (U : ℝ) := by exact_mod_cast hp_le_U
      have hsqrtp_le_U : Real.sqrt (p : ℝ) ≤ Real.sqrt (U : ℝ) := Real.sqrt_le_sqrt hp_le_U_R
      have hU0_le : (U₀ : ℝ) ≤ Real.sqrt (U : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' U)
      have hU0_gt : Real.sqrt (U : ℝ) - 1 < (U₀ : ℝ) := by
        have hlt : (U : ℝ) < ((U₀ : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' U
        have hsqrt_lt : Real.sqrt (U : ℝ) < (U₀ : ℝ) + 1 :=
          (Real.sqrt_lt' (by positivity)).mpr hlt
        linarith only [hsqrt_lt]
      exact abs_le.mpr ⟨by linarith only [hsqrtp_le_U, hU0_gt],
        by linarith only [hU0_le, hsqrtU_le]⟩
    have hL0_bd : |(L₀ : ℝ) - Real.sqrt (p : ℝ) / 2| ≤ 5 / 4 := by
      have hL0_le : (L₀ : ℝ) ≤ (p : ℝ) / (H : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hH_pos)]
        exact_mod_cast Nat.div_mul_le_self p H
      have hL0_gt : (p : ℝ) / (H : ℝ) - 1 < (L₀ : ℝ) := by
        have hlt : p < (L₀ + 1) * H := (Nat.div_lt_iff_lt_mul hH_pos).mp (Nat.lt_succ_self L₀)
        have hltR : (p : ℝ) < ((L₀ : ℝ) + 1) * (H : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hH_pos)]
        linarith only [hltR]
      have hdiv_bd : |(p : ℝ) / (H : ℝ) - Real.sqrt (p : ℝ) / 2| ≤ 1 / 4 := by
        have hp_sq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
          (Real.mul_self_sqrt hp_pos.le).symm
        have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
        have hid :
            (p : ℝ) / (H : ℝ) - Real.sqrt (p : ℝ) / 2 =
              Real.sqrt (p : ℝ) * (2 * Real.sqrt (p : ℝ) - (H : ℝ)) / (2 * (H : ℝ)) := by
          field_simp [hH_posR.ne']
          linarith only [hp_sq]
        rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * (H : ℝ)),
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hdiff_le : |2 * Real.sqrt (p : ℝ) - (H : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith only [hH_le_1_add], by linarith only [h2sqrt_lt_H]⟩
        have h1 : Real.sqrt (p : ℝ) * |2 * Real.sqrt (p : ℝ) - (H : ℝ)| ≤ Real.sqrt (p : ℝ) := by
          nlinarith only [hdiff_le, Real.sqrt_nonneg (p : ℝ)]
        have h2 : Real.sqrt (p : ℝ) / (2 * (H : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [h2sqrt_lt_H]
        have h3 : Real.sqrt (p : ℝ) * |2 * Real.sqrt (p : ℝ) - (H : ℝ)| / (2 * (H : ℝ)) ≤
            Real.sqrt (p : ℝ) / (2 * (H : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        linarith only [h2, h3]
      have hL0_sub : |(L₀ : ℝ) - (p : ℝ) / (H : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hL0_gt], by linarith only [hL0_le]⟩
      have htri : |(L₀ : ℝ) - Real.sqrt (p : ℝ) / 2| ≤
          |(L₀ : ℝ) - (p : ℝ) / (H : ℝ)| + |(p : ℝ) / (H : ℝ) - Real.sqrt (p : ℝ) / 2| := by
        have hid : (L₀ : ℝ) - Real.sqrt (p : ℝ) / 2 =
            ((L₀ : ℝ) - (p : ℝ) / (H : ℝ)) + ((p : ℝ) / (H : ℝ) - Real.sqrt (p : ℝ) / 2) := by ring
        rw [hid]
        exact abs_add_le _ _
      linarith only [hL0_sub, hdiv_bd, htri]
    have hL0_le_U0 : L₀ ≤ U₀ := by
      have hL0_lt_sqrt : (L₀ : ℝ) < Real.sqrt (p : ℝ) := by
        have h1 := (abs_le.mp hL0_bd).2
        have h2 : (4 : ℝ) ≤ Real.sqrt (p : ℝ) := by linarith only [hsqrt_p_eq, hp_ge_16]
        linarith only [h1, h2]
      have hL0_sq_lt : (L₀ : ℝ) ^ 2 < (p : ℝ) := by
        have h1 : (L₀ : ℝ) ^ 2 < Real.sqrt (p : ℝ) ^ 2 := by
          nlinarith only [hL0_lt_sqrt, show (0 : ℝ) ≤ (L₀ : ℝ) by positivity]
        rwa [Real.sq_sqrt hp_pos.le] at h1
      have hL0_sq_nat : L₀ ^ 2 ≤ U := by
        have : L₀ ^ 2 < p := Nat.cast_lt.mp (by exact_mod_cast hL0_sq_lt)
        omega
      exact Nat.le_sqrt'.mpr hL0_sq_nat
    obtain ⟨_, hlam_zero, hlam_abs, hlam_prime, hlam_sum_nonneg, hlam_sum_le⟩ := hlam R hR2
    have hcard_le_selberg :
        (S_pairs.card : ℝ) ≤
          ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u),
            (∑ d ∈ u.divisors, lam R d) ^ 2 * (∑ d ∈ v.divisors, lam R d) ^ 2 := by
      have hcard_sum :
          (S_pairs.card : ℝ) =
            ∑ u ∈ S₁, ∑ v ∈ S₂ u,
              (∑ d ∈ u.divisors, lam R d) ^ 2 * (∑ d ∈ v.divisors, lam R d) ^ 2 := by
        have hcard_eq : (S_pairs.card : ℝ) = ∑ u ∈ S₁, ∑ _v ∈ S₂ u, (1 : ℝ) := by
          rw [Finset.card_sigma, Nat.cast_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp
        rw [hcard_eq]
        refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
        have hu_f := Finset.mem_filter.mp hu
        have hv_f := Finset.mem_filter.mp hv
        have hu_prime : u.Prime := hu_f.2
        have hv_prime : v.Prime := hv_f.2
        have hu_gt_R : R < u := lt_trans hR_lt_L0 (Finset.mem_Ioc.mp hu_f.1).1
        have hv_gt_R : R < v := by
          have hu_le_v : u ≤ v := le_trans (le_max_left _ _) (Finset.mem_Ioc.mp hv_f.1).1.le
          omega
        have hu_sq : (∑ d ∈ u.divisors, lam R d) ^ 2 = 1 := by
          refine hlam_prime u hu_prime.pos fun r hr _ hdvd ↦ ?_
          rcases (Nat.dvd_prime hu_prime).mp hdvd with rfl | rfl
          · exact hr.ne_one rfl
          · omega
        have hv_sq : (∑ d ∈ v.divisors, lam R d) ^ 2 = 1 := by
          refine hlam_prime v hv_prime.pos fun r hr _ hdvd ↦ ?_
          rcases (Nat.dvd_prime hv_prime).mp hdvd with rfl | rfl
          · exact hr.ne_one rfl
          · omega
        rw [hu_sq, hv_sq, mul_one]
      rw [hcard_sum]
      calc
        ∑ u ∈ S₁, ∑ v ∈ S₂ u, (∑ d ∈ u.divisors, lam R d) ^ 2 * (∑ d ∈ v.divisors, lam R d) ^ 2
            ≤ ∑ u ∈ S₁, ∑ v ∈ Finset.Ioc (p / u) (U / u),
                (∑ d ∈ u.divisors, lam R d) ^ 2 * (∑ d ∈ v.divisors, lam R d) ^ 2 := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro v hv
              have hv_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1
              exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_right _ _) hv_ioc.1, hv_ioc.2⟩
        _ ≤ ∑ u ∈ Finset.Ioc L₀ U₀, ∑ v ∈ Finset.Ioc (p / u) (U / u),
              (∑ d ∈ u.divisors, lam R d) ^ 2 * (∑ d ∈ v.divisors, lam R d) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
              exact Finset.filter_subset _ _
    rw [sum_selberg_2d_expand hp_le_U hlam_zero] at hcard_le_selberg
    set S_main : ℝ :=
      ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
          lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂ *
            (((H : ℝ) / ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ)) * Real.log 2)
    set S_err : ℝ :=
      ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
        ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
          lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂ *
            ((∑ u' ∈ Finset.Ioc (L₀ / Nat.lcm a₁ a₂) (U₀ / Nat.lcm a₁ a₂),
              (((U / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' -
                (p / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' : ℕ) : ℝ)) -
              ((H : ℝ) / ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ)) * Real.log 2)
    have hsplit_sum :
        (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
            lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂ *
              (∑ u' ∈ Finset.Ioc (L₀ / Nat.lcm a₁ a₂) (U₀ / Nat.lcm a₁ a₂),
                (((U / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' -
                  (p / (Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂)) / u' : ℕ) : ℝ))) =
          S_main + S_err := by
      dsimp [S_main, S_err]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
        Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      ring
    have hmain_bound : S_main ≤ 57600 * Real.log 2 * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      set selSum : ℝ :=
        ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          lam R a₁ * lam R a₂ / (Nat.lcm a₁ a₂ : ℝ)
      have hS_main_eq : S_main = (H : ℝ) * Real.log 2 * (selSum * selSum) := by
        dsimp [S_main, selSum]
        have hinner :
            ∀ a₁ a₂ : ℕ,
              (∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
                lam R a₁ * lam R a₂ * lam R b₁ * lam R b₂ *
                  (((H : ℝ) / ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ)) * Real.log 2)) =
              ((H : ℝ) * Real.log 2 * (lam R a₁ * lam R a₂ / (Nat.lcm a₁ a₂ : ℝ))) *
                (∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
                  lam R b₁ * lam R b₂ / (Nat.lcm b₁ b₂ : ℝ)) := by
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
      have hsel_sq : selSum * selSum ≤ (240 / Real.log (p : ℝ)) ^ 2 := by
        have h1 : selSum ≤ 240 / Real.log (p : ℝ) := le_trans hlam_sum_le hlogR_inv
        have h2 : selSum * selSum ≤ (240 / Real.log (p : ℝ)) * (240 / Real.log (p : ℝ)) :=
          mul_le_mul h1 h1 hlam_sum_nonneg (by positivity)
        have h3 : (240 / Real.log (p : ℝ)) * (240 / Real.log (p : ℝ)) =
            (240 / Real.log (p : ℝ)) ^ 2 := by ring
        linarith only [h2, h3]
      have hHlog2_nonneg : 0 ≤ (H : ℝ) * Real.log 2 := by positivity
      calc
        (H : ℝ) * Real.log 2 * (selSum * selSum)
            ≤ (H : ℝ) * Real.log 2 * (240 / Real.log (p : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsel_sq hHlog2_nonneg
        _ = 57600 * Real.log 2 * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by ring
    have hS_err_le :
        S_err ≤ (R : ℝ) ^ (4 : ℝ) * (104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ)) := by
      have habs :
          |S_err| ≤
            ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
              ∑ b₁ ∈ Finset.Icc 1 R, ∑ b₂ ∈ Finset.Icc 1 R,
                (104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ)) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₁ ha₁ ↦ ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₂ ha₂ ↦ ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b₁ hb₁ ↦ ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b₂ hb₂ ↦ ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        have hlam_prod : |lam R a₁| * |lam R a₂| * |lam R b₁| * |lam R b₂| ≤ 1 := by
          have ha1 := hlam_abs a₁
          have ha2 := hlam_abs a₂
          have hb1 := hlam_abs b₁
          have hb2 := hlam_abs b₂
          have h12 : |lam R a₁| * |lam R a₂| ≤ 1 := by
            have h := mul_le_mul ha1 ha2 (abs_nonneg _) zero_le_one
            linarith only [h]
          have h123 : |lam R a₁| * |lam R a₂| * |lam R b₁| ≤ 1 := by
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
        have ha_le_R2 : Nat.lcm a₁ a₂ ≤ R * R := by
          have hdvd : Nat.lcm a₁ a₂ ∣ a₁ * a₂ := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
          have hle : Nat.lcm a₁ a₂ ≤ a₁ * a₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
          exact le_trans hle (Nat.mul_le_mul ha₁_mem.2 ha₂_mem.2)
        have hb_le_R2 : Nat.lcm b₁ b₂ ≤ R * R := by
          have hdvd : Nat.lcm b₁ b₂ ∣ b₁ * b₂ := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
          have hle : Nat.lcm b₁ b₂ ≤ b₁ * b₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
          exact le_trans hle (Nat.mul_le_mul hb₁_mem.2 hb₂_mem.2)
        have ha_le_p60 : (Nat.lcm a₁ a₂ : ℝ) ≤ (p : ℝ) ^ (1 / 60 : ℝ) := by
          have h1 : (Nat.lcm a₁ a₂ : ℝ) ≤ (R : ℝ) * (R : ℝ) := by exact_mod_cast ha_le_R2
          have h2 : (R : ℝ) * (R : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) * (p : ℝ) ^ (1 / 120 : ℝ) :=
            mul_le_mul hR_le hR_le (by positivity) (by positivity)
          have h3 : (p : ℝ) ^ (1 / 120 : ℝ) * (p : ℝ) ^ (1 / 120 : ℝ) = (p : ℝ) ^ (1 / 60 : ℝ) := by
            rw [← Real.rpow_add hp_pos]
            norm_num
          linarith only [h1, h2, h3]
        have hb_le_p60 : (Nat.lcm b₁ b₂ : ℝ) ≤ (p : ℝ) ^ (1 / 60 : ℝ) := by
          have h1 : (Nat.lcm b₁ b₂ : ℝ) ≤ (R : ℝ) * (R : ℝ) := by exact_mod_cast hb_le_R2
          have h2 : (R : ℝ) * (R : ℝ) ≤ (p : ℝ) ^ (1 / 120 : ℝ) * (p : ℝ) ^ (1 / 120 : ℝ) :=
            mul_le_mul hR_le hR_le (by positivity) (by positivity)
          have h3 : (p : ℝ) ^ (1 / 120 : ℝ) * (p : ℝ) ^ (1 / 120 : ℝ) = (p : ℝ) ^ (1 / 60 : ℝ) := by
            rw [← Real.rpow_add hp_pos]
            norm_num
          linarith only [h1, h2, h3]
        have hc_le_p30 : ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 / 30 : ℝ) := by
          have h1 : ((Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ : ℕ) : ℝ) ≤
              (p : ℝ) ^ (1 / 60 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) := by
            push_cast
            exact mul_le_mul ha_le_p60 hb_le_p60 (by positivity) (by positivity)
          have h2 : (p : ℝ) ^ (1 / 60 : ℝ) * (p : ℝ) ^ (1 / 60 : ℝ) = (p : ℝ) ^ (1 / 30 : ℝ) := by
            rw [← Real.rpow_add hp_pos]
            norm_num
          linarith only [h1, h2]
        have hper := large_p_pair_err_bound hp_pos hp_le_U hU_eq hU_le_2p hH_le_3sqrt ha1 hb1
          ha_le_p60 hc_le_p30 hp29_60_ge hp13_90_ge hp_ge_16 hU0_bd hL0_bd hL0_le_U0 hCs_pos hsaw_bound
        have hmul := mul_le_mul hlam_prod hper (abs_nonneg _) zero_le_one
        linarith only [hmul]
      have hconst :
          (∑ _a₁ ∈ Finset.Icc 1 R, ∑ _a₂ ∈ Finset.Icc 1 R,
            ∑ _b₁ ∈ Finset.Icc 1 R, ∑ _b₂ ∈ Finset.Icc 1 R,
              (104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ))) =
            (R : ℝ) ^ (4 : ℝ) * (104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ)) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        ring
      exact le_trans (le_abs_self S_err) (habs.trans_eq hconst)
    have hR4_le : (R : ℝ) ^ (4 : ℝ) ≤ (p : ℝ) ^ (1 / 30 : ℝ) := by
      calc
        (R : ℝ) ^ (4 : ℝ) ≤ ((p : ℝ) ^ (1 / 120 : ℝ)) ^ (4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hR_le (by norm_num)
        _ = (p : ℝ) ^ (1 / 30 : ℝ) := by
          rw [← Real.rpow_mul hp_pos.le]
          norm_num
    have hlogp_sq_le : (Real.log (p : ℝ)) ^ 2 ≤ 57600 * (p : ℝ) ^ (1 / 120 : ℝ) := by
      have hlog1 : (1 / 240 : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) ^ (1 / 240 : ℝ) := by
        have h1 : Real.log ((p : ℝ) ^ (1 / 240 : ℝ)) ≤ (p : ℝ) ^ (1 / 240 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_rpow hp_pos] at h1
        linarith only [h1]
      have hlog2 : Real.log (p : ℝ) ≤ 240 * (p : ℝ) ^ (1 / 240 : ℝ) := by linarith only [hlog1]
      have hsq : (Real.log (p : ℝ)) ^ 2 ≤ (240 * (p : ℝ) ^ (1 / 240 : ℝ)) ^ 2 := by
        nlinarith only [hlog2, hlogp_pos]
      have hpow : (240 * (p : ℝ) ^ (1 / 240 : ℝ)) ^ 2 = 57600 * (p : ℝ) ^ (1 / 120 : ℝ) := by
        rw [mul_pow, ← Real.rpow_two ((p : ℝ) ^ (1 / 240 : ℝ)), ← Real.rpow_mul hp_pos.le]
        norm_num
      linarith only [hsq, hpow]
    have hErr_final :
        S_err ≤ (3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have h2_11_24 : (2 : ℝ) ^ (11 / 24 : ℝ) ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (11 / 24 : ℝ) ≤ 1)
        simpa using h
      have hp30_le_59 : (p : ℝ) ^ (1 / 30 : ℝ) ≤ (p : ℝ) ^ (59 / 120 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
      have hprod_le :
          (R : ℝ) ^ (4 : ℝ) * (104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ)) ≤
            (104 + 4 * C_s) * (p : ℝ) ^ (59 / 120 : ℝ) := by
        have h1 : (2 * (p : ℝ)) ^ (11 / 24 : ℝ) ≤ 2 * (p : ℝ) ^ (11 / 24 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hp_pos.le]
          exact mul_le_mul_of_nonneg_right h2_11_24 (by positivity)
        have h2 : 104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ) ≤
            104 + 4 * C_s * (p : ℝ) ^ (11 / 24 : ℝ) := by
          nlinarith only [h1, hCs_pos]
        have h3 : (R : ℝ) ^ (4 : ℝ) * (104 + 2 * C_s * (2 * (p : ℝ)) ^ (11 / 24 : ℝ)) ≤
            (p : ℝ) ^ (1 / 30 : ℝ) * (104 + 4 * C_s * (p : ℝ) ^ (11 / 24 : ℝ)) :=
          mul_le_mul hR4_le h2 (by positivity) (by positivity)
        have h4 : (p : ℝ) ^ (1 / 30 : ℝ) * (104 + 4 * C_s * (p : ℝ) ^ (11 / 24 : ℝ)) =
            104 * (p : ℝ) ^ (1 / 30 : ℝ) + 4 * C_s * (p : ℝ) ^ (59 / 120 : ℝ) := by
          have hexp : (p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ) = (p : ℝ) ^ (59 / 120 : ℝ) := by
            rw [← Real.rpow_add hp_pos]
            norm_num
          calc
            (p : ℝ) ^ (1 / 30 : ℝ) * (104 + 4 * C_s * (p : ℝ) ^ (11 / 24 : ℝ))
                = 104 * (p : ℝ) ^ (1 / 30 : ℝ) +
                    4 * C_s * ((p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (11 / 24 : ℝ)) := by ring
            _ = 104 * (p : ℝ) ^ (1 / 30 : ℝ) + 4 * C_s * (p : ℝ) ^ (59 / 120 : ℝ) := by
                  rw [hexp]
        have h5 : 104 * (p : ℝ) ^ (1 / 30 : ℝ) + 4 * C_s * (p : ℝ) ^ (59 / 120 : ℝ) ≤
            (104 + 4 * C_s) * (p : ℝ) ^ (59 / 120 : ℝ) := by
          nlinarith only [hp30_le_59, hCs_pos]
        linarith only [h3, h4, h5]
      have h59_mul_log :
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
        have h3 : 2 * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
          rw [← hsqrt_p_eq]
          exact h2sqrt_lt_H.le
        linarith only [h1, h2, h3]
      have hdiv_le :
          (104 + 4 * C_s) * (p : ℝ) ^ (59 / 120 : ℝ) ≤
            (3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hlogp_pos)]
        calc
          (104 + 4 * C_s) * (p : ℝ) ^ (59 / 120 : ℝ) * (Real.log (p : ℝ)) ^ 2
              = (104 + 4 * C_s) * ((p : ℝ) ^ (59 / 120 : ℝ) * (Real.log (p : ℝ)) ^ 2) := by ring
          _ ≤ (104 + 4 * C_s) * (28800 * (H : ℝ)) :=
              mul_le_mul_of_nonneg_left h59_mul_log (by positivity)
          _ ≤ (3000000 + 120000 * C_s) * (H : ℝ) := by
              nlinarith only [hCs_pos, show (0 : ℝ) ≤ (H : ℝ) by positivity]
      linarith only [hS_err_le, hprod_le, hdiv_le]
    have hcard_total :
        (S_pairs.card : ℝ) ≤
          (57600 * Real.log 2 + 3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      have h1 : (S_pairs.card : ℝ) ≤ S_main + S_err := by
        linarith only [hcard_le_selberg, hsplit_sum]
      have h2 : S_main + S_err ≤
          57600 * Real.log 2 * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 +
            (3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
        linarith only [hmain_bound, hErr_final]
      have h3 :
          57600 * Real.log 2 * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 +
              (3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 =
            (57600 * Real.log 2 + 3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
        ring
      linarith only [h1, h2, h3]
    have hmul_log :
        (S_pairs.card : ℝ) * (2 * Real.log (p : ℝ)) ≤
          2 * (57600 * Real.log 2 + 3000000 + 120000 * C_s) * (H : ℝ) / Real.log (p : ℝ) := by
      have h1 :
          (S_pairs.card : ℝ) * (2 * Real.log (p : ℝ)) ≤
            ((57600 * Real.log 2 + 3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2) *
              (2 * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_total (by positivity)
      have h2 :
          ((57600 * Real.log 2 + 3000000 + 120000 * C_s) * (H : ℝ) / (Real.log (p : ℝ)) ^ 2) *
              (2 * Real.log (p : ℝ)) =
            2 * (57600 * Real.log 2 + 3000000 + 120000 * C_s) * (H : ℝ) / Real.log (p : ℝ) := by
        field_simp [hlogp_pos.ne']
      linarith only [h1, h2]
    have hfinal :
        2 * (57600 * Real.log 2 + 3000000 + 120000 * C_s) * (H : ℝ) / Real.log (p : ℝ) ≤
          (2 * (480 * Real.log 2) ^ 2 + 2 * (57600 * Real.log 2 + 3000000 + 120000 * C_s) + 1) *
            (H : ℝ) / Real.log (p : ℝ) := by
      rw [div_le_div_iff_of_pos_right hlogp_pos]
      nlinarith only [show (0 : ℝ) ≤ (H : ℝ) by positivity, sq_nonneg (480 * Real.log 2)]
    exact le_trans hsum_le_card_log (le_trans hmul_log hfinal)

/-- **T128.3 (Unconditional Zero-Hypothesis `O(H / log p_n) = o(H)` Semiprime `log`-Sum on Overlapping Top Octave)**:
Wires `T128.2` directly to `T126` (`selbergWeight`) and `T127.3` (`exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths`). -/
theorem exists_overlapping_octave_semiprime_log_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      (∑ q₁ ∈ (Finset.Ioc (nthPrime n / andricaSpan n) (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime,
        ∑ q₂ ∈ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter Nat.Prime,
          Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤
        C * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) := by
  refine exists_overlapping_octave_semiprime_log_sum_le_of_selberg_and_sawtooth
    ⟨selbergWeight, fun R hR ↦ ?_⟩
    exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths
  have hR1 : 1 ≤ R := by omega
  obtain ⟨hJ1, _⟩ := selbergSumJ_ge_one_and_log_le hR1
  obtain ⟨hw1, hsupp, hsift⟩ := selbergWeight_one_support_and_sifted hR1
  obtain ⟨hq_eq, hq_le⟩ := sum_selbergWeight_div_lcm_eq_and_le_inv_log hR
  refine ⟨hw1, hsupp, abs_selbergWeight_le_one hR1, hsift, ?_, ?_⟩
  · rw [hq_eq]
    have hJ_pos : 0 < selbergSumJ R := by linarith
    positivity
  · linarith only [hq_eq, hq_le]

end Andrica
