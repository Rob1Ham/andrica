import Andrica.MinimalCounterexampleAndContiguity

/-!
# Task `T125` — Gapless Contiguous Cofactor Union Coverage, Inductive Prime-Cofactor Guarantee & Archimedean Quotient-Remainder Cofactor Congruence

Isolated Neon proof task (`Andrica/Tasks/T125_InductiveContiguousCofactorPrimes.lean`).
Read `Andrica/MinimalCounterexampleAndContiguity.lean` (`T120`: all 200 lines) and
`research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations** across all record-gap primes up to `9,999,991` and `1,346` cofactor factorizations in
`research/scratch/wave27_harman_buchstab_and_inductive_sieve.py` and `research/scratch/wave27_narrow_band_duality_and_endgame.py`:
1. `exists_mul_mem_counterexampleInterval_of_contiguous_range`:
   Combines `cofactor_window_contiguous_of_mul_ge` (`T120.3`) by induction across `[d₀, d₁]`: whenever `1 ≤ d₀ ≤ d₁`
   and `nthPrime n ≤ d₀ * andricaSpan n`, the individual cofactor windows `Finset.Ioc (p_n / d) (U_n / d)` cover the
   macro-interval **`Finset.Ioc (nthPrime n / d₁) (counterexampleUpper n / d₀)` WITH ZERO GAPS**, so **every** integer
   `q` in that macro-interval satisfies `d * q ∈ counterexampleInterval n` for some `d ∈ Finset.Icc d₀ d₁`!
2. `exists_prime_cofactor_mem_counterexampleInterval_of_forall_lt_andricaAt`:
   Pairs `1` with `exists_prime_Ioo_sq_of_forall_lt_andricaAt` (`T120.1`): under minimal-counterexample strong induction
   `∀ k < n, AndricaAt k`, every contiguous divisor block `[d₀, d₁]` above `⌈p_n / H⌉` whose macro-window spans a square
   step `(√(p_n / d₁) + 1)^2 ≤ U_n / d₀ < p_n` **unconditionally forces a prime cofactor hit `d * q ∈ counterexampleInterval n`**!
3. `archimedean_cofactor_quotient_congruence`:
   Exact division-free cofactor congruence (`W27-2` Section 3.2): for any factorization `d * q = m` with `(m : ℤ) = A^2 + δ`
   and any integer quotient `k : ℤ`, setting `u := (A : ℤ) - k * d` gives `(d : ℤ) ∣ (u^2 + δ)`, and with `c := (u^2 + δ) / d`,
   `(q : ℤ) = k * (2 * (A : ℤ) - k * (d : ℤ)) + c` AND `Int.gcd q k = Int.gcd c k`!

Complete Proof Guide:
1. **`exists_mul_mem_counterexampleInterval_of_contiguous_range` (~45 lines)**:
   - First prove a 20-line induction helper on `m : ℕ` (`for d₁ = d₀ + m`):
     `Finset.Ioc (nthPrime n / (d₀ + m)) (counterexampleUpper n / d₀) ⊆ (Finset.Icc d₀ (d₀ + m)).biUnion (fun d ↦ Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d))`!
     * Base `m = 0`: `Finset.Icc d₀ d₀ = {d₀}`, `biUnion` is `Finset.Ioc (p / d₀) (U / d₀)`.
     * Step `m + 1`: take `q ∈ Finset.Ioc (p / (d₀ + m + 1)) (U / d₀)`.
       By `cofactor_window_contiguous_of_mul_ge` at `d := d₀ + m` (`1 ≤ d` and `nthPrime n ≤ d₀ * H ≤ d * H` by `Nat.mul_le_mul_right`):
       **`p / (d₀ + m) ≤ U / (d₀ + m + 1)`**!
       Now split `by_cases hq : q ≤ U / (d₀ + m + 1)`:
       - If `q ≤ U / (d₀ + m + 1)`: then `q ∈ Finset.Ioc (p / (d₀ + m + 1)) (U / (d₀ + m + 1))`, witness `d = d₀ + m + 1 ∈ Finset.Icc d₀ (d₀ + m + 1)`!
       - If `¬(q ≤ U / (d₀ + m + 1))`: then **`p / (d₀ + m) ≤ U / (d₀ + m + 1) < q`**, so `q ∈ Finset.Ioc (p / (d₀ + m)) (U / d₀)`, apply `ih` (`and Finset.Icc_subset_Icc_right`)!
   - Given `d ∈ Finset.Icc d₀ d₁` (`so 1 ≤ d`) with `q ∈ Finset.Ioc (p / d) (U / d)`:
     * `p / d < q ⟹ p / d + 1 ≤ q ⟹ p < d * (p / d + 1) ≤ d * q` (`Nat.lt_mul_div_succ p hd_pos` + `Nat.mul_le_mul_left`)!
     * `q ≤ U / d ⟹ d * q ≤ U` (`(Nat.le_div_iff_mul_le hd_pos).mp` + `mul_comm`)!
     * Hence `d * q ∈ Finset.Ioc p U = counterexampleInterval n`!

2. **`exists_prime_cofactor_mem_counterexampleInterval_of_forall_lt_andricaAt` (~35 lines)**:
   - Set `t : ℝ := Real.sqrt ((nthPrime n / d₁ : ℕ) : ℝ)`.
   - Since `2 ≤ nthPrime n / d₁`, `Real.sqrt 2 ≤ t` (`Real.sqrt_le_sqrt`).
   - Since `(t + 1) ^ 2 ≤ ((counterexampleUpper n / d₀ : ℕ) : ℝ)` and `counterexampleUpper n / d₀ < nthPrime n`?
     Wait: even simpler, assume `nthPrime n / d₁ < nthPrime n` (`which follows from (t + 1)^2 ≤ U / d₀ ≤ nthPrime n`! In fact if `counterexampleUpper n / d₀ ≤ nthPrime n`, `(t : ℝ)^2 < (t + 1)^2 ≤ U / d₀ ≤ p_n`, so `t < Real.sqrt (nthPrime n : ℝ)` by `Real.lt_sqrt_of_sq_lt` / `Real.sqrt_lt_sqrt`!)!
   - Apply `exists_prime_Ioo_sq_of_forall_lt_andricaAt hind ht_lo ht_hi` (`T120.1`):
     obtain `q` with `q.Prime`, `q ≤ nthPrime n`, `t ^ 2 < (q : ℝ)`, and `(q : ℝ) < (t + 1) ^ 2`!
   - Note `t ^ 2 = ((nthPrime n / d₁ : ℕ) : ℝ)` (`Real.sq_sqrt`), so `nthPrime n / d₁ < q` (`Nat.cast_lt.mp`),
     and `(q : ℝ) < (t + 1) ^ 2 ≤ ((counterexampleUpper n / d₀ : ℕ) : ℝ)`, so `q ≤ counterexampleUpper n / d₀`!
   - Apply `exists_mul_mem_counterexampleInterval_of_contiguous_range` to get `d ∈ Finset.Icc d₀ d₁` with `d * q ∈ counterexampleInterval n`!

3. **`archimedean_cofactor_quotient_congruence` (~35 lines)**:
   - Given `(d : ℤ) * (q : ℤ) = (A : ℤ) ^ 2 + δ` and `u : ℤ := (A : ℤ) - k * (d : ℤ)` (`with hd : d ≠ 0`):
     * Expand `u ^ 2 + δ = ((A : ℤ) - k * d) ^ 2 + ((d : ℤ) * q - (A : ℤ) ^ 2) = (d : ℤ) * ((q : ℤ) - k * (2 * (A : ℤ) - k * d))` (`by ring` / `linear_combination`)!
     * Thus `(d : ℤ) ∣ (u ^ 2 + δ)`!
     * And since `(d : ℤ) ≠ 0`, `c := (u ^ 2 + δ) / (d : ℤ)` satisfies `(d : ℤ) * c = u ^ 2 + δ` (`Int.mul_ediv_cancel'`), cancelling `(d : ℤ) ≠ 0` (`mul_left_cancel₀`) gives **`(q : ℤ) = k * (2 * (A : ℤ) - k * (d : ℤ)) + c`**!
     * Finally, `Int.gcd q k = Int.gcd c k`: rewrite `q = c + (2 * (A : ℤ) - k * (d : ℤ)) * k` and apply `Int.gcd_add_mul_left_left` (`check exact name via kb_search.py "Int.gcd_add"` or prove `((Int.gcd q k : ℕ) : ℤ) ∣ c` and `((Int.gcd c k : ℕ) : ℤ) ∣ q` via `Int.gcd_dvd_left`, `Int.gcd_dvd_right`, `Int.dvd_gcd`, `Nat.dvd_antisymm` in 10 lines — 100% immune to lemma-name variance!)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma mem_biUnion_Ioc_of_contiguous_range {n d₀ m q : ℕ}
    (hd₀ : 1 ≤ d₀) (hge : nthPrime n ≤ d₀ * andricaSpan n)
    (hq : q ∈ Finset.Ioc (nthPrime n / (d₀ + m)) (counterexampleUpper n / d₀)) :
    ∃ d ∈ Finset.Icc d₀ (d₀ + m),
      q ∈ Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d) := by
  induction m generalizing q with
  | zero =>
    refine ⟨d₀, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simpa using hq
  | succ m ih =>
    have hcontig :
        nthPrime n / (d₀ + m) ≤ counterexampleUpper n / (d₀ + m + 1) :=
      cofactor_window_contiguous_of_mul_ge (n := n) (d := d₀ + m) (by omega)
        (le_trans hge (Nat.mul_le_mul_right _ (by omega)))
    rw [Finset.mem_Ioc] at hq
    by_cases hq_le : q ≤ counterexampleUpper n / (d₀ + m + 1)
    · refine ⟨d₀ + m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Finset.mem_Ioc.mpr ⟨hq.1, hq_le⟩⟩
    · have hlt : nthPrime n / (d₀ + m) < q :=
        lt_of_le_of_lt hcontig (Nat.lt_of_not_le hq_le)
      rcases ih (Finset.mem_Ioc.mpr ⟨hlt, hq.2⟩) with ⟨d, hd_mem, hq_mem⟩
      rw [Finset.mem_Icc] at hd_mem
      exact ⟨d, Finset.mem_Icc.mpr ⟨hd_mem.1, by omega⟩, hq_mem⟩

/-- **T125.1 (Gapless Macro-Window Coverage Across `[d₀, d₁]` Above `⌈p_n / H⌉`)**:
Whenever `1 ≤ d₀ ≤ d₁` and `nthPrime n ≤ d₀ * andricaSpan n`, every integer `q ∈ Ioc (p_n / d₁) (U_n / d₀)`
multiplies some `d ∈ Finset.Icc d₀ d₁` into `counterexampleInterval n`. -/
theorem exists_mul_mem_counterexampleInterval_of_contiguous_range {n d₀ d₁ q : ℕ}
    (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d₁) (hge : nthPrime n ≤ d₀ * andricaSpan n)
    (hq : q ∈ Finset.Ioc (nthPrime n / d₁) (counterexampleUpper n / d₀)) :
    ∃ d ∈ Finset.Icc d₀ d₁, d * q ∈ counterexampleInterval n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rcases mem_biUnion_Ioc_of_contiguous_range hd₀ hge hq with ⟨d, hd_mem, hqd⟩
  rw [Finset.mem_Ioc] at hqd
  have hd_mem' := Finset.mem_Icc.mp hd_mem
  have hd_pos : 0 < d := by omega
  refine ⟨d, hd_mem, ?_⟩
  rw [counterexampleInterval, Finset.mem_Ioc]
  constructor
  · calc
      nthPrime n < d * (nthPrime n / d + 1) := Nat.lt_mul_div_succ (nthPrime n) hd_pos
      _ ≤ d * q := Nat.mul_le_mul_left d (by omega)
  · have hle : q * d ≤ counterexampleUpper n := (Nat.le_div_iff_mul_le hd_pos).mp hqd.2
    linarith

/-- **T125.2 (Inductive Prime-Cofactor Guarantee on Contiguous Divisor Blocks)**:
Under `∀ k < n, AndricaAt k`, any contiguous block `[d₀, d₁]` above `⌈p_n / H⌉` whose macro-window spans
`(√(p_n / d₁) + 1)^2 ≤ U_n / d₀ ≤ p_n` contains a prime `q` with `d * q ∈ counterexampleInterval n`. -/
theorem exists_prime_cofactor_mem_counterexampleInterval_of_forall_lt_andricaAt {n d₀ d₁ : ℕ}
    (hind : ∀ k < n, AndricaAt k)
    (hd₀ : 1 ≤ d₀) (hd : d₀ ≤ d₁) (hge : nthPrime n ≤ d₀ * andricaSpan n)
    (hlo : 2 ≤ nthPrime n / d₁)
    (hhi : counterexampleUpper n / d₀ ≤ nthPrime n)
    (hspan : (Real.sqrt ((nthPrime n / d₁ : ℕ) : ℝ) + 1) ^ 2 ≤
      ((counterexampleUpper n / d₀ : ℕ) : ℝ)) :
    ∃ q : ℕ, Nat.Prime q ∧ ∃ d ∈ Finset.Icc d₀ d₁, d * q ∈ counterexampleInterval n := by
  set t : ℝ := Real.sqrt ((nthPrime n / d₁ : ℕ) : ℝ)
  have ht_lo : Real.sqrt 2 ≤ t := Real.sqrt_le_sqrt (by exact_mod_cast hlo)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = ((nthPrime n / d₁ : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have htsq_lt_pn : t ^ 2 < (nthPrime n : ℝ) := by
    calc
      t ^ 2 < (t + 1) ^ 2 := by nlinarith
      _ ≤ ((counterexampleUpper n / d₀ : ℕ) : ℝ) := hspan
      _ ≤ (nthPrime n : ℝ) := by exact_mod_cast hhi
  have ht_hi : t < Real.sqrt (nthPrime n : ℝ) := Real.lt_sqrt_of_sq_lt htsq_lt_pn
  obtain ⟨q, hq_prime, _, hq_lo, hq_hi⟩ :=
    exists_prime_Ioo_sq_of_forall_lt_andricaAt hind ht_lo ht_hi
  have hq_gt : nthPrime n / d₁ < q := by
    rw [htsq] at hq_lo
    exact Nat.cast_lt.mp hq_lo
  have hq_le : q ≤ counterexampleUpper n / d₀ :=
    Nat.cast_le.mp (le_of_lt (lt_of_lt_of_le hq_hi hspan))
  exact ⟨q, hq_prime, exists_mul_mem_counterexampleInterval_of_contiguous_range hd₀ hd hge
    (Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩)⟩

/-- **T125.3 (Exact Division-Free Archimedean Quotient-Remainder Cofactor Congruence)**:
For any factorization `(d : ℤ) * q = A^2 + δ` (`d ≠ 0`) and any `k : ℤ`, setting `u := A - k * d` gives
`d ∣ u^2 + δ`, `q = k * (2 * A - k * d) + (u^2 + δ) / d`, and `Int.gcd q k = Int.gcd ((u^2 + δ) / d) k`. -/
theorem archimedean_cofactor_quotient_congruence {A d : ℕ} {q δ k : ℤ}
    (hd : d ≠ 0) (hmul : (d : ℤ) * q = (A : ℤ) ^ 2 + δ) :
    let u : ℤ := (A : ℤ) - k * (d : ℤ)
    (d : ℤ) ∣ (u ^ 2 + δ) ∧
      q = k * (2 * (A : ℤ) - k * (d : ℤ)) + (u ^ 2 + δ) / (d : ℤ) ∧
      Int.gcd q k = Int.gcd ((u ^ 2 + δ) / (d : ℤ)) k := by
  dsimp only
  set u : ℤ := (A : ℤ) - k * (d : ℤ)
  have hid : u ^ 2 + δ = (d : ℤ) * (q - k * (2 * (A : ℤ) - k * (d : ℤ))) := by
    dsimp [u]
    linear_combination -hmul
  have hdvd : (d : ℤ) ∣ (u ^ 2 + δ) := ⟨q - k * (2 * (A : ℤ) - k * (d : ℤ)), hid⟩
  have hd_ne : (d : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hd
  have hdiv_mul : (d : ℤ) * ((u ^ 2 + δ) / (d : ℤ)) = u ^ 2 + δ := Int.mul_ediv_cancel' hdvd
  have hq_eq : q = k * (2 * (A : ℤ) - k * (d : ℤ)) + (u ^ 2 + δ) / (d : ℤ) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination -hdiv_mul - hid
  have hgcd : Int.gcd q k = Int.gcd ((u ^ 2 + δ) / (d : ℤ)) k := by
    apply Nat.dvd_antisymm
    · apply Int.dvd_gcd
      · have hsub : (u ^ 2 + δ) / (d : ℤ) = q - k * (2 * (A : ℤ) - k * (d : ℤ)) := by
          linarith [hq_eq]
        rw [hsub]
        exact dvd_sub (Int.gcd_dvd_left q k) (dvd_mul_of_dvd_left (Int.gcd_dvd_right q k) _)
      · exact Int.gcd_dvd_right q k
    · apply Int.dvd_gcd
      · rw [hq_eq]
        exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_right ((u ^ 2 + δ) / (d : ℤ)) k) _)
          (Int.gcd_dvd_left ((u ^ 2 + δ) / (d : ℤ)) k)
      · exact Int.gcd_dvd_right ((u ^ 2 + δ) / (d : ℤ)) k
  exact ⟨hdvd, hq_eq, hgcd⟩

end Andrica
