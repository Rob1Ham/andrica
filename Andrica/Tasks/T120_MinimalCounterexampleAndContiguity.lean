import Andrica.Counterexample
import Andrica.OppermannSpanAndQuarterCeiling

/-!
# Task `T120` — Minimal-Counterexample Inductive Legendre (`∀ t ∈ [√2, √p_n)`), Reflected Predecessor Prime `2 p_n - p_{n-1} ∈ I_n` & Upper-Octave Cofactor Window Contiguity

Isolated Neon proof task (`Andrica/Tasks/T120_MinimalCounterexampleAndContiguity.lean`).
Read `Andrica/Defs.lean`, `Andrica/Equivalences.lean`, `Andrica/Counterexample.lean` (`lines 1–130`),
`Andrica/OppermannSpanAndQuarterCeiling.lean` (`oppermann_span_and_upper_dichotomy`), and
`research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations across `664,577` primes in `[5, 10^7]` and `10,908` contiguity windows** in
`research/scratch/wave26_prime_anchor_and_induction.py` and `research/scratch/wave26_gate0_t118_t121.py`:
Formalizes the three exact structural properties separating a minimal Andrica counterexample (`∀ k < n, AndricaAt k`,
`Nat.Prime p_n`, full span `H = 1 + ⌊2√p_n⌋₊`) from arbitrary prime-free subintervals `L = g_n - 1`:
1. `exists_prime_Ioo_sq_of_forall_lt_andricaAt`:
   Under minimal-counterexample strong induction `∀ k < n, AndricaAt k`, **every** open real square interval
   `(t^2, (t + 1)^2)` with `Real.sqrt 2 ≤ t < Real.sqrt (nthPrime n)` contains a prime `q ≤ nthPrime n`!
2. `reflected_prev_prime_mem_and_coprime`:
   For every `2 ≤ n` with `AndricaAt (n - 1)`, the predecessor prime shift `j₁ := nthPrime n - nthPrime (n - 1)`
   is even with `2 ≤ j₁ ≤ andricaSpan n - 2`, its reflection `m_+ := 2 * nthPrime n - nthPrime (n - 1)` lies
   strictly inside `counterexampleInterval n`, is coprime to both `nthPrime (n - 1)` and `nthPrime n`, and
   satisfies the exact reflection norm identity `nthPrime (n - 1) * m_+ + j₁ ^ 2 = (nthPrime n) ^ 2`!
3. `cofactor_window_contiguous_of_mul_ge`:
   For all `n : ℕ` and `1 ≤ d` with `nthPrime n ≤ d * andricaSpan n` (`i.e. d ≥ ⌈p_n / H⌉ ≈ s / 2`),
   consecutive cofactor endpoints satisfy `nthPrime n / d ≤ counterexampleUpper n / (d + 1)` (`contiguous union
   of cofactor windows across the entire upper octave [⌈p_n / H⌉, s]`, completely absent when `L ≪ √p_n`!).

Complete Proof Guide:
1. **`exists_prime_Ioo_sq_of_forall_lt_andricaAt` (~50 lines)**:
   - Let `K_set := (Finset.range (n + 1)).filter (fun k ↦ (nthPrime k : ℝ) ≤ t ^ 2)`.
   - Show `0 ∈ K_set`: `nthPrime 0 = 2` (`check via kb_search.py "nth_prime_zero"` or prove `nthPrime 0 = 2` in 4 lines:
     `2 ≤ nthPrime 0` by `two_le_nthPrime 0`, and since `Nat.Prime 2`, `nthPrime 0 ≤ 2` via `Nat.nth_le_of_lt_count` / `Nat.nth_prime_zero_eq_two`!),
     and `(2 : ℝ) = (Real.sqrt 2) ^ 2 ≤ t ^ 2` (`by rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [Real.sqrt_nonneg 2]`)!
   - Set `k := K_set.max' ⟨0, h0_mem⟩`. Since `k ∈ K_set`, `k ≤ n` and `(nthPrime k : ℝ) ≤ t ^ 2`.
   - Show `k < n`: since `0 ≤ t` (`le_trans (Real.sqrt_nonneg 2) ht_lo`) and `t < Real.sqrt (nthPrime n : ℝ)`,
     `t ^ 2 < (Real.sqrt (nthPrime n : ℝ)) ^ 2 = (nthPrime n : ℝ)` (`Real.sq_sqrt`), so `(nthPrime k : ℝ) < (nthPrime n : ℝ)`,
     hence `nthPrime k < nthPrime n`, which implies `k ≠ n`, so `k < n` (`omega`)!
   - Thus `k + 1 ≤ n`, so `nthPrime (k + 1) ≤ nthPrime n` (`StrictMono.monotone` on `nthPrime`, check `Defs.lean`: `nthPrime_lt_succ` gives strict monotonicity by induction or `Nat.nth_strictMono Nat.infinite_setOfPred_prime`!).
   - Could `(nthPrime (k + 1) : ℝ) ≤ t ^ 2`? Then `k + 1 ∈ K_set` (`since k + 1 < n + 1`), so `k + 1 ≤ K_set.max' _ = k` (`Finset.le_max'`), `omega` contradiction! Hence `t ^ 2 < (nthPrime (k + 1) : ℝ)`!
   - Apply `hind k hk : AndricaAt k` (`unfold AndricaAt andricaDiff`):
     `Real.sqrt (nthPrime (k + 1) : ℝ) - Real.sqrt (nthPrime k : ℝ) < 1`.
     Since `(nthPrime k : ℝ) ≤ t ^ 2` and `0 ≤ t`, `Real.sqrt (nthPrime k : ℝ) ≤ t` (`Real.sqrt_le_iff.mpr ⟨ht_nn, hk_le⟩`),
     so `Real.sqrt (nthPrime (k + 1) : ℝ) < t + 1`!
     Square both sides (`0 ≤ Real.sqrt _`): `(nthPrime (k + 1) : ℝ) = (Real.sqrt _)^2 < (t + 1) ^ 2`!
   - Witness `q := nthPrime (k + 1)` (`nthPrime_prime (k + 1)`)!

2. **`reflected_prev_prime_mem_and_coprime` (~70 lines)**:
   - Let `k := n - 1` (`so k + 1 = n` since `2 ≤ n`, `1 ≤ k`). Set `q := nthPrime k`, `p := nthPrime n = nthPrime (k + 1)`, `j₁ := p - q`, `m_+ := 2 * p - q`.
   - Note `3 ≤ q` (`since 1 ≤ k`, `nthPrime 0 = 2 < nthPrime 1 ≤ q`) and `5 ≤ p` (`2 ≤ n`, `nthPrime 2 = 5 ≤ p`, see `SieveBounds.lean` line 72: `Nat.nth_prime_two_eq_five`!), and `q < p` (`nthPrime_lt_succ k`).
   - Both `q` and `p` are primes `≥ 3`, hence both are `Odd` (`Nat.Prime.odd_of_ne_two`), so `Even (p - q)` (`check Nat.Odd.sub_odd` or unfold `Odd`: `p = 2*a + 1, q = 2*b + 1, q < p ⟹ p - q = 2*(a - b)`) and `2 ≤ p - q`!
   - From `hprev : AndricaAt k`: `Real.sqrt (p : ℝ) - Real.sqrt (q : ℝ) < 1`, so `Real.sqrt (p : ℝ) - 1 < Real.sqrt (q : ℝ)`.
     Since `5 ≤ p`, `2 < Real.sqrt (p : ℝ)`, so `0 < Real.sqrt (p : ℝ) - 1`; squaring gives `(Real.sqrt (p : ℝ) - 1) ^ 2 < (q : ℝ)`,
     i.e., `(p : ℝ) - 2 * Real.sqrt (p : ℝ) + 1 < (q : ℝ)`, so `(j₁ : ℝ) = (p : ℝ) - (q : ℝ) < 2 * Real.sqrt (p : ℝ) - 1`!
     Wait: since `andricaSpan n = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊`, `2 * Real.sqrt (p : ℝ) < (andricaSpan n : ℝ)`, wait:
     `(j₁ : ℝ) < 2 * Real.sqrt (p : ℝ) - 1` means `j₁ + 1 ≤ ⌊2 * Real.sqrt (p : ℝ)⌋₊`? Check!
     In `ℕ`: `j₁ + 1 < 2 * Real.sqrt (p : ℝ)` in `ℝ` (`since (j₁ : ℝ) + 1 < 2 * Real.sqrt (p : ℝ)`!), and `Nat.le_floor` on `((j₁ + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ)` gives `j₁ + 1 ≤ ⌊2 * Real.sqrt (p : ℝ)⌋₊ = andricaSpan n - 1`, i.e., **`j₁ ≤ andricaSpan n - 2`**!! (`10` lines, ZERO case splits!)
   - Then `m_+ = 2 * p - q = p + j₁` (`by omega` since `q < p`), so `p < m_+` and `m_+ ≤ p + (andricaSpan n - 2) ≤ p + andricaSpan n = counterexampleUpper n`, hence `m_+ ∈ counterexampleInterval n`!
   - Coprimality:
     * `Nat.Coprime p m_+`: since `p.Prime`, `(Nat.Prime.coprime_iff_not_dvd hp).mpr`: if `p ∣ p + j₁`, then `p ∣ j₁` (`Nat.dvd_sub'`), impossible since `0 < j₁ < p` (`Nat.le_of_dvd` gives `p ≤ j₁`, contradiction since `j₁ = p - q < p`)!
     * `Nat.Coprime q m_+`: since `q.Prime`, `(Nat.Prime.coprime_iff_not_dvd hq).mpr`: note `m_+ + q = 2 * p` (`omega`), so if `q ∣ m_+`, then `q ∣ 2 * p` (`dvd_add hqm (dvd_refl q)`). Since `q.Prime` and `3 ≤ q`, `¬(q ∣ 2)`, so `q ∣ p` (`hq.dvd_mul.mp`), hence `q = p` (`(Nat.dvd_prime hp).mp`), contradicting `q < p`!
   - Identity `q * m_+ + j₁ ^ 2 = p ^ 2`: `zify [hq.pos.le, (by omega : q ≤ p), (by omega : q ≤ 2 * p)]`, `ring`!

3. **`cofactor_window_contiguous_of_mul_ge` (~15 lines)**:
   - Goal: `nthPrime n / d ≤ counterexampleUpper n / (d + 1)`.
   - Rewrite via `Nat.le_div_iff_mul_le (by omega : 0 < d + 1)`: need `(nthPrime n / d) * (d + 1) ≤ counterexampleUpper n`.
   - Note `(nthPrime n / d) * d ≤ nthPrime n` (`Nat.div_mul_le_self`), and combining with `hge : nthPrime n ≤ d * andricaSpan n` gives `(nthPrime n / d) * d ≤ andricaSpan n * d`, so `nthPrime n / d ≤ andricaSpan n` (`Nat.le_of_mul_le_mul_right · hd`)!
   - Then `(nthPrime n / d) * (d + 1) = (nthPrime n / d) * d + (nthPrime n / d) ≤ nthPrime n + andricaSpan n = counterexampleUpper n` (`counterexampleUpper_eq_add_andricaSpan n`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T120.1 (Minimal-Counterexample Inductive Legendre Theorem Across `[√2, √p_n)`)**:
If `AndricaAt k` holds for all `k < n`, then every open real square window `(t^2, (t + 1)^2)` with
`√2 ≤ t < √p_n` contains a prime `q ≤ nthPrime n`. -/
theorem exists_prime_Ioo_sq_of_forall_lt_andricaAt {n : ℕ}
    (hind : ∀ k < n, AndricaAt k) {t : ℝ}
    (ht_lo : Real.sqrt 2 ≤ t) (ht_hi : t < Real.sqrt (nthPrime n : ℝ)) :
    ∃ q : ℕ, Nat.Prime q ∧ q ≤ nthPrime n ∧ t ^ 2 < (q : ℝ) ∧ (q : ℝ) < (t + 1) ^ 2 := by
  let K_set : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ (nthPrime k : ℝ) ≤ t ^ 2)
  have ht_nn : 0 ≤ t := le_trans (Real.sqrt_nonneg 2) ht_lo
  have h2_le_tsq : (2 : ℝ) ≤ t ^ 2 := by
    rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.sqrt_nonneg 2]
  have h0_mem : 0 ∈ K_set := by
    simp only [K_set, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ n, ?_⟩
    rw [nthPrime, Nat.nth_prime_zero_eq_two]
    exact_mod_cast h2_le_tsq
  set k := K_set.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ K_set := Finset.max'_mem K_set ⟨0, h0_mem⟩
  have hk_le_n : k ≤ n := by
    have hk_range := (Finset.mem_filter.mp hk_mem).1
    rw [Finset.mem_range] at hk_range
    omega
  have hk_le_tsq : (nthPrime k : ℝ) ≤ t ^ 2 := (Finset.mem_filter.mp hk_mem).2
  have htsq_lt_pn : t ^ 2 < (nthPrime n : ℝ) := by
    calc
      t ^ 2 < (Real.sqrt (nthPrime n : ℝ)) ^ 2 := by nlinarith [ht_nn, ht_hi]
      _ = (nthPrime n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hk_lt_n : k < n := by
    by_contra hge
    have hkn : k = n := by omega
    rw [hkn] at hk_le_tsq
    linarith
  have hsucc_le : nthPrime (k + 1) ≤ nthPrime n :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have htsq_lt_succ : t ^ 2 < (nthPrime (k + 1) : ℝ) := by
    by_contra hle
    push Not at hle
    have hmem : k + 1 ∈ K_set := by
      simp only [K_set, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩
    have hle_max : k + 1 ≤ k := Finset.le_max' K_set (k + 1) hmem
    omega
  have hand : AndricaAt k := hind k hk_lt_n
  unfold AndricaAt andricaDiff at hand
  have hsqrt_k_le : Real.sqrt (nthPrime k : ℝ) ≤ t :=
    Real.sqrt_le_iff.mpr ⟨ht_nn, hk_le_tsq⟩
  have hsqrt_succ_lt : Real.sqrt (nthPrime (k + 1) : ℝ) < t + 1 := by linarith
  have hsucc_lt_sq : (nthPrime (k + 1) : ℝ) < (t + 1) ^ 2 := by
    calc
      (nthPrime (k + 1) : ℝ) = (Real.sqrt (nthPrime (k + 1) : ℝ)) ^ 2 :=
        (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      _ < (t + 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (nthPrime (k + 1) : ℝ), hsqrt_succ_lt]
  exact ⟨nthPrime (k + 1), nthPrime_prime (k + 1), hsucc_le, htsq_lt_succ, hsucc_lt_sq⟩

/-- **T120.2 (Reflected Predecessor Prime Localization, Double Coprimality & Norm Identity)**:
For every `2 ≤ n` with `AndricaAt (n - 1)`, `j₁ = p_n - p_{n-1}` is even in `[2, H - 2]`, and its
reflection `m_+ = 2 p_n - p_{n-1}` lies in `counterexampleInterval n` coprime to both `p_{n-1}` and `p_n`. -/
theorem reflected_prev_prime_mem_and_coprime {n : ℕ}
    (hn : 2 ≤ n) (hprev : AndricaAt (n - 1)) :
    Even (nthPrime n - nthPrime (n - 1)) ∧
      2 ≤ nthPrime n - nthPrime (n - 1) ∧
      nthPrime n - nthPrime (n - 1) ≤ andricaSpan n - 2 ∧
      2 * nthPrime n - nthPrime (n - 1) ∈ counterexampleInterval n ∧
      Nat.Coprime (nthPrime (n - 1)) (2 * nthPrime n - nthPrime (n - 1)) ∧
      Nat.Coprime (nthPrime n) (2 * nthPrime n - nthPrime (n - 1)) ∧
      nthPrime (n - 1) * (2 * nthPrime n - nthPrime (n - 1)) +
        (nthPrime n - nthPrime (n - 1)) ^ 2 = (nthPrime n) ^ 2 := by
  set k := n - 1
  have hk1 : k + 1 = n := by omega
  set q := nthPrime k
  set p := nthPrime n
  have hq_prime : Nat.Prime q := nthPrime_prime k
  have hp_prime : Nat.Prime p := nthPrime_prime n
  have hq_lt_p : q < p := by
    have hlt := nthPrime_lt_succ k
    rwa [hk1] at hlt
  have hq3 : 3 ≤ q := by
    have h01 : nthPrime 0 < nthPrime 1 := nthPrime_lt_succ 0
    have h0eq : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two
    have h1lek : nthPrime 1 ≤ q :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    omega
  have hp5 : 5 ≤ p := by
    have h2eq : nthPrime 2 = 5 := Nat.nth_prime_two_eq_five
    have h2len : nthPrime 2 ≤ p :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hn
    omega
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have heven : Even (p - q) := by
    rcases hq_odd with ⟨a, ha⟩
    rcases hp_odd with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    omega
  have h2le : 2 ≤ p - q := by
    rcases heven with ⟨r, hr⟩
    omega
  have hspan : p - q ≤ andricaSpan n - 2 := by
    unfold AndricaAt andricaDiff at hprev
    rw [hk1] at hprev
    have hp_gt2 : (2 : ℝ) < Real.sqrt (p : ℝ) :=
      (Real.lt_sqrt (by norm_num)).mpr (by exact_mod_cast (by omega : 4 < p))
    have hsqrt_q_gt : Real.sqrt (p : ℝ) - 1 < Real.sqrt (q : ℝ) := by linarith
    have hsq_lt_q : (Real.sqrt (p : ℝ) - 1) ^ 2 < (q : ℝ) := by
      calc
        (Real.sqrt (p : ℝ) - 1) ^ 2 < (Real.sqrt (q : ℝ)) ^ 2 := by
          nlinarith [hp_gt2, hsqrt_q_gt]
        _ = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hpq_lt : (p : ℝ) - (q : ℝ) < 2 * Real.sqrt (p : ℝ) - 1 := by
      have hsqp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith
    have hcast_le : ((p - q + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hq_lt_p.le]
      push_cast
      linarith
    have hfloor : p - q + 1 ≤ ⌊2 * Real.sqrt (p : ℝ)⌋₊ := Nat.le_floor hcast_le
    unfold andricaSpan
    dsimp only [p] at hfloor ⊢
    omega
  have hmem : 2 * p - q ∈ counterexampleInterval n := by
    rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq n]
    unfold andricaSpan at hspan
    dsimp only [p] at hspan ⊢
    omega
  have hcop_q : Nat.Coprime q (2 * p - q) := by
    refine (Nat.Prime.coprime_iff_not_dvd hq_prime).mpr ?_
    intro hdvd
    have hdvd_2p : q ∣ 2 * p := by
      have hsum : 2 * p = q + (2 * p - q) := by omega
      rw [hsum]
      exact dvd_add (dvd_refl q) hdvd
    rcases hq_prime.dvd_mul.mp hdvd_2p with hq2 | hqp
    · exact absurd (Nat.le_of_dvd (by norm_num) hq2) (by omega)
    · rcases (Nat.dvd_prime hp_prime).mp hqp with h1 | heq
      · omega
      · omega
  have hcop_p : Nat.Coprime p (2 * p - q) := by
    refine (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr ?_
    intro hdvd
    have h_eq : 2 * p - q = p + (p - q) := by omega
    rw [h_eq] at hdvd
    have hdvd_sub : p ∣ p - q := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
    have hle : p ≤ p - q := Nat.le_of_dvd (by omega) hdvd_sub
    omega
  have hid : q * (2 * p - q) + (p - q) ^ 2 = p ^ 2 := by
    zify [hq_lt_p.le, (by omega : q ≤ 2 * p)]
    ring
  exact ⟨heven, h2le, hspan, hmem, hcop_q, hcop_p, hid⟩

/-- **T120.3 (Upper-Octave Cofactor Window Contiguity Above `⌈p_n / H⌉`)**:
Whenever `1 ≤ d` and `nthPrime n ≤ d * andricaSpan n` (`d ≥ ⌈p_n / H⌉ ≈ s / 2`), consecutive cofactor
intervals overlap/touch in `ℕ`: `nthPrime n / d ≤ counterexampleUpper n / (d + 1)`. -/
theorem cofactor_window_contiguous_of_mul_ge {n d : ℕ}
    (hd : 1 ≤ d) (hge : nthPrime n ≤ d * andricaSpan n) :
    nthPrime n / d ≤ counterexampleUpper n / (d + 1) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < d + 1)]
  have h1 : (nthPrime n / d) * d ≤ nthPrime n := Nat.div_mul_le_self (nthPrime n) d
  have h2 : (nthPrime n / d) * d ≤ andricaSpan n * d := by
    calc
      (nthPrime n / d) * d ≤ nthPrime n := h1
      _ ≤ d * andricaSpan n := hge
      _ = andricaSpan n * d := mul_comm _ _
  have h3 : nthPrime n / d ≤ andricaSpan n := Nat.le_of_mul_le_mul_right h2 hd
  have hupper : counterexampleUpper n = nthPrime n + andricaSpan n := by
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  rw [hupper]
  calc
    (nthPrime n / d) * (d + 1) = (nthPrime n / d) * d + nthPrime n / d := by ring
    _ ≤ nthPrime n + andricaSpan n := Nat.add_le_add h1 h3

end Andrica
