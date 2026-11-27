import Andrica.Verified10M
import Andrica.HyperbolicBinomialEquiv

/-!
# Task `T135` — Strict `(s + 1)^2 < U_n` Inequality, `⌊√p_n⌋` Counterexample Separation & `√p_N - 3162` Exception Bound

Isolated Neon proof task (`Andrica/Tasks/T135_SquareIndexCounterexampleSeparation.lean`).
Read `Andrica/Verified10M.lean` (`lines 385–392`: `andricaAt_of_nthPrime_lt_10000000`),
`Andrica/HyperbolicBinomialEquiv.lean` (`floor_two_mul_sqrt_eq_natSqrt_four_mul`),
`Andrica/Counterexample.lean` (`not_prime_of_mem_counterexampleInterval`, `counterexampleUpper_eq`),
and `research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0 / 664,579` violations** across all primes `< 10^7` in
`research/scratch/wave30_shifted_square_and_divisor_graph.py` and `research/scratch/wave30_gate0_t134_t137.py`:
1. `succ_sqrt_sq_lt_counterexampleUpper`:
   For **every** `n : ℕ`, `(Nat.sqrt (nthPrime n) + 1) ^ 2 < counterexampleUpper n` (`since p_n is never a square s^2`).
2. `natSqrt_nthPrime_lt_of_lt_of_not_andricaAt`:
   Strict `ℕ`-square-root separation: whenever `k₁ < k₂` and `¬ AndricaAt k₁`,
   `Nat.sqrt (nthPrime k₁) < Nat.sqrt (nthPrime k₂)` (at most one Andrica violation can ever occur per square interval `[s^2, (s+1)^2)`!).
3. `card_not_andricaAt_range_le_natSqrt_sub_3162`:
   Combines Step 2 (`pure-ℕ Finset.card_le_card_of_injOn` pigeonhole into `Finset.Ico 3162 (Nat.sqrt (nthPrime N))`)
   with `andricaAt_of_nthPrime_lt_10000000` (`T70.2`) to prove for **every** `N : ℕ`:
   `((Finset.range N).filter (fun k ↦ ¬ AndricaAt k)).card ≤ Nat.sqrt (nthPrime N) - 3162`
   (strictly sharpening `T06` `card_not_andricaAt_le_sqrt` with zero real analysis!).

Complete Proof Guide:
1. **`succ_sqrt_sq_lt_counterexampleUpper` (~20 lines)**:
   - Set `p := nthPrime n`, `s := Nat.sqrt p`.
   - Rewrite `counterexampleUpper n = p + 1 + Nat.sqrt (4 * p)` (`counterexampleUpper_eq`, `floor_two_mul_sqrt_eq_natSqrt_four_mul`).
   - Note `s ^ 2 ≤ p` (`Nat.sqrt_le' p`) and `2 * s ≤ Nat.sqrt (4 * p)` (`Nat.le_sqrt.mpr (by nlinarith)`).
   - Claim `s ^ 2 < p`: `rcases lt_or_ge s 2 with hs | hs`:
     * If `s < 2`: since `2 ≤ p` (`two_le_nthPrime n`), `s = 1` (`Nat.le_sqrt.mpr`), so `s ^ 2 = 1 < 2 ≤ p`!
     * If `2 ≤ s`: `p` is prime (`nthPrime_prime n`), whereas `s * s` is not prime (`Nat.not_prime_mul (by omega) (by omega)`), so `p ≠ s ^ 2` (`intro heq; rw [sq] at heq; exact ...`), hence `s ^ 2 < p`!
   - Then `(s + 1) ^ 2 = s ^ 2 + 2 * s + 1 < (s ^ 2 + 1) + 1 + 2 * s ≤ p + 1 + Nat.sqrt (4 * p)` (`by nlinarith`)!

2. **`natSqrt_nthPrime_lt_of_lt_of_not_andricaAt` (~20 lines)**:
   - First show `counterexampleUpper k₁ < nthPrime (k₁ + 1)`:
     `by_contra hle` (`so nthPrime (k₁ + 1) ≤ counterexampleUpper k₁`). Since `nthPrime k₁ < nthPrime (k₁ + 1)` (`nthPrime_lt_succ k₁`), `nthPrime (k₁ + 1) ∈ counterexampleInterval k₁` (`Finset.mem_Ioc`), contradicting `not_prime_of_mem_counterexampleInterval hnot` and `nthPrime_prime (k₁ + 1)`!
   - Next show `nthPrime (k₁ + 1) ≤ nthPrime k₂`:
     note `StrictMono nthPrime` (`from fun a b hab ↦ (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hab`, `.monotone (by omega : k₁ + 1 ≤ k₂)`).
   - By Step 1, `(Nat.sqrt (nthPrime k₁) + 1) ^ 2 < nthPrime k₂`, so `Nat.sqrt (nthPrime k₁) + 1 ≤ Nat.sqrt (nthPrime k₂)` (`Nat.le_sqrt'.mpr (by omega)`), hence `Nat.sqrt (nthPrime k₁) < Nat.sqrt (nthPrime k₂)`!

3. **`card_not_andricaAt_range_le_natSqrt_sub_3162` (~25 lines)**:
   - Use `open Classical in` inside the proof (`recall Classical.decPred if needed, or classical` — notice the theorem signature uses `[DecidablePred ...]`? Wait: `AndricaAt` may not have a `DecidablePred` instance without `open Classical in` BEFORE the theorem signature, just like `T06` in `Andrica/Density.lean`! We put `open Classical in` right above the theorem!).
   - Map `f := fun k ↦ Nat.sqrt (nthPrime k)` from `S := (Finset.range N).filter (fun k ↦ ¬ AndricaAt k)` into `T := Finset.Ico 3162 (Nat.sqrt (nthPrime N))` via `Finset.card_le_card_of_injOn f`:
     * **Maps into `T`**: for `k ∈ S`, `k < N` and `¬ AndricaAt k`. By Step 2 (`with k₂ = N`), `Nat.sqrt (nthPrime k) < Nat.sqrt (nthPrime N)`. And by contraposing `andricaAt_of_nthPrime_lt_10000000`, `10000000 ≤ nthPrime k`; since `3162 ^ 2 ≤ 10000000` (`by norm_num`), `3162 ≤ Nat.sqrt (nthPrime k)` (`Nat.le_sqrt'.mpr (by omega)`).
     * **Injective on `S`**: for `k₁, k₂ ∈ S`, `rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt`, apply Step 2 (`omega`).
   - Rewrite `T.card = Nat.sqrt (nthPrime N) - 3162` (`Nat.card_Ico`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T135.1 (Universal Strict Square-Plus-One Lower Bound on `counterexampleUpper n`)**:
For every `n : ℕ`, `(Nat.sqrt (nthPrime n) + 1) ^ 2 < counterexampleUpper n`. -/
theorem succ_sqrt_sq_lt_counterexampleUpper (n : ℕ) :
    (Nat.sqrt (nthPrime n) + 1) ^ 2 < counterexampleUpper n := by
  set p := nthPrime n
  set s := Nat.sqrt p
  rw [counterexampleUpper_eq, floor_two_mul_sqrt_eq_natSqrt_four_mul]
  have hs_le : s ^ 2 ≤ p := Nat.sqrt_le' p
  have htwo_s_le : 2 * s ≤ Nat.sqrt (4 * p) := Nat.le_sqrt'.mpr (by nlinarith)
  have hs_sq_lt : s ^ 2 < p := by
    rcases lt_or_ge s 2 with hs | hs
    · have hp2 : 2 ≤ p := two_le_nthPrime n
      have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
      have : s = 1 := by omega
      rw [this]
      omega
    · have hp_prime : Nat.Prime p := nthPrime_prime n
      have hss_not_prime : ¬ Nat.Prime (s * s) := Nat.not_prime_mul (by omega) (by omega)
      have hne : p ≠ s ^ 2 := by
        intro heq
        rw [sq] at heq
        exact hss_not_prime (heq ▸ hp_prime)
      omega
  have h1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  dsimp only [p, s] at htwo_s_le hs_sq_lt h1 ⊢
  omega

/-- **T135.2 (Strict `⌊√p_n⌋` Separation Across Hypothetical Counterexamples)**:
Whenever `k₁ < k₂` and `¬ AndricaAt k₁`, `Nat.sqrt (nthPrime k₁) < Nat.sqrt (nthPrime k₂)`. -/
theorem natSqrt_nthPrime_lt_of_lt_of_not_andricaAt {k₁ k₂ : ℕ}
    (hlt : k₁ < k₂) (hnot : ¬ AndricaAt k₁) :
    Nat.sqrt (nthPrime k₁) < Nat.sqrt (nthPrime k₂) := by
  have hU_lt : counterexampleUpper k₁ < nthPrime (k₁ + 1) := by
    by_contra hle
    push Not at hle
    have hmem : nthPrime (k₁ + 1) ∈ counterexampleInterval k₁ :=
      Finset.mem_Ioc.mpr ⟨nthPrime_lt_succ k₁, hle⟩
    exact not_prime_of_mem_counterexampleInterval hnot hmem (nthPrime_prime (k₁ + 1))
  have hstrict : StrictMono nthPrime := fun a b hab ↦
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hab
  have hmono : nthPrime (k₁ + 1) ≤ nthPrime k₂ := hstrict.monotone (by omega)
  have hsq_lt : (Nat.sqrt (nthPrime k₁) + 1) ^ 2 < nthPrime k₂ :=
    lt_of_lt_of_le (succ_sqrt_sq_lt_counterexampleUpper k₁) (lt_of_lt_of_le hU_lt hmono).le
  have hle_sqrt : Nat.sqrt (nthPrime k₁) + 1 ≤ Nat.sqrt (nthPrime k₂) :=
    Nat.le_sqrt'.mpr (by omega)
  omega

open Classical in
/-- **T135.3 (`10^7`-Sharpened Discrete `ℕ` Exception Cardinality Bound)**:
For every `N : ℕ`, at most `Nat.sqrt (nthPrime N) - 3162` indices `k < N` can fail `AndricaAt k`. -/
theorem card_not_andricaAt_range_le_natSqrt_sub_3162 (N : ℕ) :
    ((Finset.range N).filter (fun k ↦ ¬ AndricaAt k)).card ≤
      Nat.sqrt (nthPrime N) - 3162 := by
  let S := (Finset.range N).filter (fun k ↦ ¬ AndricaAt k)
  let T := Finset.Ico 3162 (Nat.sqrt (nthPrime N))
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ Nat.sqrt (nthPrime k)) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨hkN, hnot⟩
      have hlt_sqrt : Nat.sqrt (nthPrime k) < Nat.sqrt (nthPrime N) :=
        natSqrt_nthPrime_lt_of_lt_of_not_andricaAt hkN hnot
      have hp_ge : 10000000 ≤ nthPrime k := by
        by_contra hlt
        exact hnot (andricaAt_of_nthPrime_lt_10000000 (Nat.lt_of_not_le hlt))
      have h3162_le : 3162 ≤ Nat.sqrt (nthPrime k) :=
        Nat.le_sqrt'.mpr (by norm_num at *; omega)
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨h3162_le, hlt_sqrt⟩)
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact False.elim ((natSqrt_nthPrime_lt_of_lt_of_not_andricaAt hlt hk₁.2).ne heq)
      · rfl
      · exact False.elim ((natSqrt_nthPrime_lt_of_lt_of_not_andricaAt hgt hk₂.2).ne heq.symm)
  simpa [T, Nat.card_Ico] using hcard

end Andrica
