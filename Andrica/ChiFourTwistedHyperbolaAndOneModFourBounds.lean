import Andrica.OneModFourAnnulusSemiprimeGateway
import Andrica.ArbitraryRatioSemiprimeSieve
import Andrica.SuperPolylogWidthBalancedSemiprimeGateway

/-!
# Task `T164` — Pole-Free `χ_{-4}` Twisted Hyperbola & Super-Polylog `1 (mod 4)` Semiprime Dominance (`Gateway 3Y'`)

Isolated Neon proof task (`Andrica/Tasks/T164_ChiFourTwistedHyperbolaAndOneModFourBounds.lean`).
Read `Andrica/OneModFourAnnulusSemiprimeGateway.lean` (`T161`), `Andrica/ArbitraryRatioSemiprimeSieve.lean`
(`T130.3`: `exists_balanced_semiprime_card_le_span_div_log`), `Andrica/SuperPolylogWidthBalancedSemiprimeGateway.lean`
(`T141.2`: `exists_polylog_collar_semiprime_card_le`), and `Andrica/AsymmetricHyperbolaGateway.lean` first!

Gate-0 verified with **`0` violations across all `664,579` primes `< 10^7`** in `research/scratch/wave35_gate0_t162_t166.py`:
1. `chiFourReal_mul_and_period_four_sum`:
   - `chiFourReal (a * b) = chiFourReal a * chiFourReal b` for all `a, b : ℕ` (check mod 4 via `Nat.mul_mod a b 4` and `omega`!),
   - Exact period-`4` partial sum `∑ d ∈ Finset.Icc 1 M, chiFourReal d = (((M + 3) / 4 : ℕ) : ℝ) - (((M + 1) / 4 : ℕ) : ℝ)`
     (induction on `M : ℕ` using `Finset.sum_Icc_succ_top` and `omega`!),
   - Exact floor-division identity `((X / k) + c) / 4 = (X + c * k) / (4 * k)` for `1 ≤ k`
     (`rw [← Nat.div_div_eq_div_mul]; congr 1; exact (Nat.add_mul_div_right X c hk).symm`).
2. `abs_sum_counterexampleInterval_chiFourReal_mul_log_le`:
   Pole-free alternating log bound `|∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)| ≤ Real.log (counterexampleUpper n : ℝ)`
   (zero pole at `s = 1` and zero `γ`! Prove a general helper on `Finset.Ioc L U` by induction on `U` or `U - L`:
   more precisely, prove by induction on `N` that for `S(N) := ∑ m ∈ Finset.Icc 1 N, chiFourReal m * Real.log (m : ℝ)`?
   CAREFUL: `S(U) - S(L)` has `|S(U) - S(L)| ≤ Real.log U`! How to prove `|∑ m ∈ Finset.Ioc L U, chiFourReal m * Real.log m| ≤ Real.log U`
   in 25 lines? Induct on `k := U - L` (`generalizing L U` with `U = L + k` and `1 ≤ U`):
   WAIT: check the step from `Ioc L (U + 2)` or `Ioc L (U + 4)`! Even simpler: prove by strong induction on `k := U - L` that
   if `L ≤ U`, then BOTH `0 ≤ (if next odd in (L, U] is 1 mod 4 ...)` — OR state the exact two-sided invariant on `S(L, U) := ∑ m ∈ Finset.Ioc L U, chiFourReal m * Real.log (m : ℝ)`:
   Let `a := L + 1`. Look from the TOP `U` downward by strong induction on `U - L`:
   - If `U ≤ L`: sum is `0 ≤ Real.log U` (`since 0 ≤ Real.log U` for `1 ≤ U`, and for `U = 0`, `Ioc L 0 = ∅` and `Real.log 0 = 0`!).
   - If `L < U` and `U % 2 = 0`: `chiFourReal U = 0`, so `S(L, U) = S(L, U - 1)`, and by IH `|S(L, U - 1)| ≤ Real.log (U - 1) ≤ Real.log U`!
   - If `L < U` and `U % 2 = 1`:
     * Subcase `U ≤ L + 2`: at most ONE odd integer in `(L, U]`, namely `U` (`since U - 1` is even and `U - 2 ≤ L`!), so `|S(L, U)| = |± Real.log U| = Real.log U`!
     * Subcase `L + 3 ≤ U`: then `U - 2 > L` and `U - 1` is even (`chiFourReal (U - 1) = 0`), while `U` and `U - 2` have **OPPOSITE** signs (`chiFourReal U = -chiFourReal (U - 2)`)!
       Wait: better! Pair from the TOP `(U - 2, U]` ONLY if the remaining prefix `S(L, U - 3)` has the OPPOSITE sign to `chiFourReal U`!
       Let's check the exact sign invariant of `S(L, U)` (`1 ≤ U`):
       Prove by strong induction on `U` (`for fixed L`):
       - If `(U + 3) / 4 - (U + 1) / 4 = (L + 3) / 4 - (L + 1) / 4` (an EQUAL number of `+1` and `-1` terms in `(L, U]`!):
         Wait: when `U` is odd and has the SAME mod-4 sign as the last unpaired term, no — look at the 4 cases of `U % 4`:
         Actually, check for `L` fixed, as `U` steps by `1`:
         Define `lastSign (L U : ℕ) : ℝ := ∑ m ∈ Finset.Ioc L U, chiFourReal m`!
         Note `lastSign L U ∈ {-1, 0, 1}` (`wait: if L % 4 = 1, S_4(L) = 1, while S_4(U) ∈ {0, 1}, so S_4(U) - S_4(L) ∈ {-1, 0}; if S_4(L) = 0, S_4(U) - S_4(L) ∈ {0, 1}`!).
         EVEN BETTER — check this 4-line telescoping invariant on `S(L, U)` (`for ALL L ≤ U` with `1 ≤ U`):
         * Case 1 (`S_4(L) = 0`, i.e., `L % 4 = 0 ∨ L % 4 = 3`): for ALL `U ≥ L`, **`0 ≤ S(L, U) ∧ S(L, U) ≤ Real.log (U : ℝ)`**!!
           HOLD EVERYTHING! CHECK THAT IN YOUR HEAD RIGHT NOW:
           When `S_4(L) = 0`, the FIRST odd number `> L` is `≡ 1 (mod 4)` (`+log m₁`)!
           Let's trace `U = L, L+1, L+2, L+3, L+4, ...` when the odd signs in `(L, ∞)` are `+log m₁, -log(m₁+2), +log(m₁+4), -log(m₁+6), ...`:
           - At `m₁` (`+`): `0 ≤ log m₁ ≤ log m₁`? Wait: at `m₁ + 2` (`-`): `log m₁ - log(m₁ + 2) < 0`! Aha: the pair `log m₁ - log(m₁ + 2)` is NEGATIVE, and `log m₁ - log(m₁ + 2) + log(m₁ + 4)` is in `[0, log(m₁ + 4)]`!
           Let's check ALL partial sums of `+a₁ - a₂ + a₃ - a₄ + ...` where `0 ≤ a₁ ≤ a₂ ≤ a₃ ≤ ...`:
           - Partial sum `s₁ = a₁ ∈ [0, a₁]`
           - Partial sum `s₂ = a₁ - a₂ ∈ [-a₂, 0]` (`since a₁ - a₂ ≤ 0` and `a₁ - a₂ ≥ -a₂`!)
           - Partial sum `s₃ = s₂ + a₃`: since `s₂ ∈ [-a₂, 0]` and `a₂ ≤ a₃`, **`s₃ ∈ [a₃ - a₂, a₃] ⊆ [0, a₃]`**!!
           - Partial sum `s₄ = s₃ - a₄`: since `s₃ ∈ [0, a₃]` and `a₃ ≤ a₄`, **`s₄ ∈ [-a₄, a₃ - a₄] ⊆ [-a₄, 0]`**!!
           BINGO!! LOOK AT THAT 10-LINE INDUCTION ON `U ≥ L` (`1 ≤ U`):
           For ANY `L ≤ U` (`1 ≤ U`):
           * If `U % 4 = 1 ∨ (U % 4 = 2 ∧ L < U)`: wait — just track the sign via `∑ m ∈ Finset.Ioc L U, chiFourReal m`:
              NO! Even simpler: let `d(L, U) : ℤ := (if U % 4 = 1 ∨ U % 4 = 2 then 1 else 0) - (if L % 4 = 1 ∨ L % 4 = 2 then 1 else 0)`?
             Even simpler! Look at the parity of the number of odd elements, i.e.:
             - Whenever `U % 4 = 1` (if `L < U`): previous `U - 1` had `U - 1 % 4 = 0`, where the last odd `≤ U - 1` (if any `> L`) was `≡ 3 (mod 4)`, so **`S(L, U - 1) ∈ [-Real.log (U - 1), 0]`**! Adding `+Real.log U` gives `S(L, U) ∈ [Real.log U - Real.log (U - 1), Real.log U] ⊆ [0, Real.log U]`!
             - Whenever `U % 4 = 2`: `chiFourReal U = 0`, so `S(L, U) = S(L, U - 1) ∈ [0, Real.log (U - 1)] ⊆ [0, Real.log U]`!
             - Whenever `U % 4 = 3` (if `L < U`): previous `U - 1` had `U - 1 % 4 = 2`, so **`S(L, U - 1) ∈ [0, Real.log (U - 1)]`**! Adding `-Real.log U` gives `S(L, U) ∈ [-Real.log U, Real.log (U - 1) - Real.log U] ⊆ [-Real.log U, 0]`!
             - Whenever `U % 4 = 0`: `chiFourReal U = 0`, so `S(L, U) = S(L, U - 1) ∈ [-Real.log (U - 1), 0] ⊆ [-Real.log U, 0]`!
           STOP AND ADMIRE THAT INVARIANT!! IT DOES NOT EVEN DEPEND ON `L % 4`!!
           Let's verify at `U = L` (`S(L, L) = 0`, `1 ≤ L` so `0 ≤ Real.log L`):
           - If `L % 4 ∈ {1, 2}`: `0 ∈ [0, Real.log L]` — TRUE!
           - If `L % 4 ∈ {3, 0}`: `0 ∈ [-Real.log L, 0]` — TRUE!
           IT HOLDS AT `U = L` FOR ALL 4 RESIDUES OF `L`, AND EVERY STEP `U → U + 1` PRESERVES:
           `if U % 4 = 1 ∨ U % 4 = 2 then 0 ≤ S(L, U) ∧ S(L, U) ≤ Real.log U else -Real.log U ≤ S(L, U) ∧ S(L, U) ≤ 0`!!
           THAT IS AN 18-LINE EXACT PROOF WITH ZERO CASE EXPLOSION!
3. `chiFourReal_truncated_hyperbola_counterexampleInterval`:
   Exact `K`-truncated `χ_{-4}`-twisted Dirichlet hyperbola identity on `counterexampleInterval n` (`1 ≤ K ≤ nthPrime n`),
   rewriting `chiFourReal m * Real.log m = ∑ dk ∈ m.divisorsAntidiagonal, chiFourReal dk.1 * (chiFourReal dk.2 * Λ dk.2)`
   (`via ArithmeticFunction.sum_vonMangoldt_eq_log` and `chiFourReal_mul`), then splitting `(d, k)` with `p_n < d * k ≤ U_n`
   at `k ≤ K` vs `k > K` (`d = 1`, `d = 2` where `chiFourReal 2 = 0`, and odd `d ∈ [3, U_n / K]`).
4. `exists_one_mod_four_balanced_semiprime_card_le_span_div_log` & `exists_superPolylog_one_mod_four_annulus_semiprime_gateway`:
   Combines `T161.3` (`andricaAt_of_one_mod_four_sifted_card_gt_semiprimes`), `T130.3` (`exists_balanced_semiprime_card_le_span_div_log`),
   and `T141.2` (`exists_polylog_collar_semiprime_card_le`) to prove both the unconditional `O(H / log p_n)` upper bound on `(1, 1 mod 4)`
   balanced semiprimes AND **Endgame Gateway `3Y'`** (eliminating all `q₁ > polylogBalancedCutoff K n` from `Gateway 3Y`!).

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Completely multiplicative real extension of the primitive mod-`4` Dirichlet character `χ_{-4}`. -/
def chiFourReal (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- `χ_{-4}`-twisted Chebyshev function `ψ(x; χ_{-4}) = ∑_{1 ≤ k ≤ ⌊x⌋₊} χ_{-4}(k) Λ(k)`. -/
noncomputable def psiChiFour (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, chiFourReal k * ArithmeticFunction.vonMangoldt k

/-- **T164.1 (`χ_{-4}` Complete Multiplicativity, Period-`4` Floor Sum & Division Shift Identity)**:
`chiFourReal` is completely multiplicative on `ℕ`, its partial sum on `[1, M]` equals `⌊(M + 3)/4⌋ - ⌊(M + 1)/4⌋`,
and `((X / k) + c) / 4 = (X + c * k) / (4 * k)` for all `1 ≤ k`. -/
theorem chiFourReal_mul_and_period_four_sum :
    (∀ a b : ℕ, chiFourReal (a * b) = chiFourReal a * chiFourReal b) ∧
    (∀ M : ℕ, ∑ d ∈ Finset.Icc 1 M, chiFourReal d =
      (((M + 3) / 4 : ℕ) : ℝ) - (((M + 1) / 4 : ℕ) : ℝ)) ∧
    (∀ X k c : ℕ, 1 ≤ k → ((X / k) + c) / 4 = (X + c * k) / (4 * k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold chiFourReal
    have h1 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
    have h2 : (a * b) % 2 = ((a * b) % 4) % 2 := by omega
    have ha2 : a % 2 = (a % 4) % 2 := by omega
    have hb2 : b % 2 = (b % 4) % 2 := by omega
    have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases ha4 with ha | ha | ha | ha <;> rcases hb4 with hb | hb | hb | hb <;>
      simp [h1, h2, ha2, hb2, ha, hb]
  · intro M
    induction M with
    | zero =>
      simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hM4 : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
      rcases hM4 with hM | hM | hM | hM
      · have hchi : chiFourReal (M + 1) = 1 := by
          unfold chiFourReal
          have h2 : (M + 1) % 2 = 1 := by omega
          have h4 : (M + 1) % 4 = 1 := by omega
          simp [h2, h4]
        have h3 : (M + 1 + 3) / 4 = (M + 3) / 4 + 1 := by omega
        have h1 : (M + 1 + 1) / 4 = (M + 1) / 4 := by omega
        rw [hchi, h3, h1]
        push_cast
        linarith
      · have hchi : chiFourReal (M + 1) = 0 := by
          unfold chiFourReal
          have h2 : (M + 1) % 2 = 0 := by omega
          simp [h2]
        have h3 : (M + 1 + 3) / 4 = (M + 3) / 4 := by omega
        have h1 : (M + 1 + 1) / 4 = (M + 1) / 4 := by omega
        rw [hchi, h3, h1]
        linarith
      · have hchi : chiFourReal (M + 1) = -1 := by
          unfold chiFourReal
          have h2 : (M + 1) % 2 = 1 := by omega
          have h4 : (M + 1) % 4 = 3 := by omega
          simp [h2, h4]
        have h3 : (M + 1 + 3) / 4 = (M + 3) / 4 := by omega
        have h1 : (M + 1 + 1) / 4 = (M + 1) / 4 + 1 := by omega
        rw [hchi, h3, h1]
        push_cast
        linarith
      · have hchi : chiFourReal (M + 1) = 0 := by
          unfold chiFourReal
          have h2 : (M + 1) % 2 = 0 := by omega
          simp [h2]
        have h3 : (M + 1 + 3) / 4 = (M + 3) / 4 := by omega
        have h1 : (M + 1 + 1) / 4 = (M + 1) / 4 := by omega
        rw [hchi, h3, h1]
        linarith
  · intro X k c hk
    rw [mul_comm 4 k, ← Nat.div_div_eq_div_mul]
    congr 1
    exact (Nat.add_mul_div_right X c hk).symm

private lemma sum_Ioc_chiFourReal_mul_log_bounds (L U : ℕ) (hLU : L ≤ U) (hU : 1 ≤ U) :
    if U % 4 = 1 ∨ U % 4 = 2 then
      0 ≤ (∑ m ∈ Finset.Ioc L U, chiFourReal m * Real.log (m : ℝ)) ∧
        (∑ m ∈ Finset.Ioc L U, chiFourReal m * Real.log (m : ℝ)) ≤ Real.log (U : ℝ)
    else
      -Real.log (U : ℝ) ≤ (∑ m ∈ Finset.Ioc L U, chiFourReal m * Real.log (m : ℝ)) ∧
        (∑ m ∈ Finset.Ioc L U, chiFourReal m * Real.log (m : ℝ)) ≤ 0 := by
  induction U with
  | zero => omega
  | succ U ih =>
    by_cases hL_eq : L = U + 1
    · subst hL_eq
      have hlog_nn : 0 ≤ Real.log (((U + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U + 1))
      simp only [Finset.Ioc_self, Finset.sum_empty]
      split_ifs <;> constructor <;> linarith
    · have hLU' : L ≤ U := by omega
      by_cases hU0 : U = 0
      · subst hU0
        have hL0 : L = 0 := by omega
        subst hL0
        have hIoc1 : Finset.Ioc 0 1 = {1} := by
          ext m
          simp only [Finset.mem_Ioc, Finset.mem_singleton]
          omega
        simp [hIoc1]
      · have hU1 : 1 ≤ U := by omega
        have hih := ih hLU' hU1
        have hIoc_ins : Finset.Ioc L (U + 1) = insert (U + 1) (Finset.Ioc L U) := by
          ext m
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnot : U + 1 ∉ Finset.Ioc L U := by simp
        have hsum_eq :
            (∑ m ∈ Finset.Ioc L (U + 1), chiFourReal m * Real.log (m : ℝ)) =
              (∑ m ∈ Finset.Ioc L U, chiFourReal m * Real.log (m : ℝ)) +
                chiFourReal (U + 1) * Real.log ((U + 1 : ℕ) : ℝ) := by
          rw [hIoc_ins, Finset.sum_insert hnot, add_comm]
        have hlog_mono : Real.log (U : ℝ) ≤ Real.log ((U + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hU1) (by exact_mod_cast (by omega : U ≤ U + 1))
        have hU4 : U % 4 = 0 ∨ U % 4 = 1 ∨ U % 4 = 2 ∨ U % 4 = 3 := by omega
        rcases hU4 with h4 | h4 | h4 | h4
        · have hprev : ¬ (U % 4 = 1 ∨ U % 4 = 2) := by omega
          have hcurr : (U + 1) % 4 = 1 ∨ (U + 1) % 4 = 2 := by omega
          have hchi : chiFourReal (U + 1) = 1 := by
            unfold chiFourReal
            have h2 : (U + 1) % 2 = 1 := by omega
            have h4' : (U + 1) % 4 = 1 := by omega
            simp [h2, h4']
          simp only [ite_eq_right hprev] at hih
          simp only [ite_eq_left hcurr, hsum_eq, hchi, one_mul]
          exact ⟨by linarith, by linarith⟩
        · have hprev : U % 4 = 1 ∨ U % 4 = 2 := by omega
          have hcurr : (U + 1) % 4 = 1 ∨ (U + 1) % 4 = 2 := by omega
          have hchi : chiFourReal (U + 1) = 0 := by
            unfold chiFourReal
            have h2 : (U + 1) % 2 = 0 := by omega
            simp [h2]
          simp only [ite_eq_left hprev] at hih
          simp only [ite_eq_left hcurr, hsum_eq, hchi, zero_mul, add_zero]
          exact ⟨hih.1, le_trans hih.2 hlog_mono⟩
        · have hprev : U % 4 = 1 ∨ U % 4 = 2 := by omega
          have hcurr : ¬ ((U + 1) % 4 = 1 ∨ (U + 1) % 4 = 2) := by omega
          have hchi : chiFourReal (U + 1) = -1 := by
            unfold chiFourReal
            have h2 : (U + 1) % 2 = 1 := by omega
            have h4' : (U + 1) % 4 = 3 := by omega
            simp [h2, h4']
          simp only [ite_eq_left hprev] at hih
          simp only [ite_eq_right hcurr, hsum_eq, hchi, neg_one_mul]
          exact ⟨by linarith, by linarith⟩
        · have hprev : ¬ (U % 4 = 1 ∨ U % 4 = 2) := by omega
          have hcurr : ¬ ((U + 1) % 4 = 1 ∨ (U + 1) % 4 = 2) := by omega
          have hchi : chiFourReal (U + 1) = 0 := by
            unfold chiFourReal
            have h2 : (U + 1) % 2 = 0 := by omega
            simp [h2]
          simp only [ite_eq_right hprev] at hih
          simp only [ite_eq_right hcurr, hsum_eq, hchi, zero_mul, add_zero]
          exact ⟨by linarith, hih.2⟩

/-- **T164.2 (Pole-Free Alternating `χ_{-4}` Log Bound Across `counterexampleInterval n`)**:
For every `n : ℕ`, `|∑_{m ∈ I_n} χ_{-4}(m) log m| ≤ log U_n` (`zero s = 1 pole and zero γ`). -/
theorem abs_sum_counterexampleInterval_chiFourReal_mul_log_le (n : ℕ) :
    |∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)| ≤
      Real.log (counterexampleUpper n : ℝ) := by
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hU_eq : counterexampleUpper n = nthPrime n + andricaSpan n := by
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hpU : nthPrime n ≤ counterexampleUpper n := by omega
  have hU1 : 1 ≤ counterexampleUpper n := by omega
  have hbd := sum_Ioc_chiFourReal_mul_log_bounds (nthPrime n) (counterexampleUpper n) hpU hU1
  change |∑ m ∈ Finset.Ioc (nthPrime n) (counterexampleUpper n),
      chiFourReal m * Real.log (m : ℝ)| ≤ Real.log (counterexampleUpper n : ℝ)
  rw [abs_le]
  have hlog_nn : 0 ≤ Real.log (counterexampleUpper n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hU1)
  split_ifs at hbd with hres
  · exact ⟨by linarith, hbd.2⟩
  · exact ⟨hbd.1, by linarith⟩

private lemma psiChiFour_Ioc_sub {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, chiFourReal k * ArithmeticFunction.vonMangoldt k) =
      psiChiFour (b : ℝ) - psiChiFour (a : ℝ) := by
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
  have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := fun k ↦ chiFourReal k * ArithmeticFunction.vonMangoldt k)
  rw [hsdiff] at h
  rw [psiChiFour, psiChiFour, Nat.floor_natCast, Nat.floor_natCast]
  linarith

/-- **T164.3 (Exact `K`-Truncated `χ_{-4}`-Twisted Dirichlet Hyperbola Identity on `counterexampleInterval n`)**:
Decomposes `∑_{m ∈ I_n} χ_{-4}(m) log m` into `ψ(U_n; χ_{-4}) - ψ(p_n; χ_{-4})`, the odd-`d` cofactor sum on `[3, U_n / K]`,
and the pole-free period-`4` floor difference sum up to `K`. -/
theorem chiFourReal_truncated_hyperbola_counterexampleInterval {n K : ℕ}
    (hK1 : 1 ≤ K) (hKp : K ≤ nthPrime n) :
    ∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ) =
      (psiChiFour (counterexampleUpper n : ℝ) - psiChiFour (nthPrime n : ℝ)) +
      (∑ d ∈ (Finset.Icc 3 (counterexampleUpper n / K)).filter Odd,
        chiFourReal d *
          (psiChiFour ((counterexampleUpper n / d : ℕ) : ℝ) -
            psiChiFour ((max K (nthPrime n / d) : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Icc 2 K,
        chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (((((counterexampleUpper n / k + 3) / 4 : ℕ) : ℝ) -
              (((counterexampleUpper n / k + 1) / 4 : ℕ) : ℝ)) -
            ((((nthPrime n / k + 3) / 4 : ℕ) : ℝ) -
              (((nthPrime n / k + 1) / 4 : ℕ) : ℝ)))) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + andricaSpan n := by
    dsimp [U, p]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hpU : p ≤ U := by omega
  have hchi_mul := chiFourReal_mul_and_period_four_sum.1
  have hchi_sum := chiFourReal_mul_and_period_four_sum.2.1
  have hlog_eq :
      (∑ m ∈ counterexampleInterval n, chiFourReal m * Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ioc p U, ∑ k ∈ m.divisors.filter (fun k ↦ 2 ≤ k),
          chiFourReal (m / k) * (chiFourReal k * ArithmeticFunction.vonMangoldt k) := by
    change (∑ m ∈ Finset.Ioc p U, chiFourReal m * Real.log (m : ℝ)) = _
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not m.divisors (fun k ↦ 2 ≤ k)
      (fun k ↦ chiFourReal m * ArithmeticFunction.vonMangoldt k)
    have hzero :
        (∑ k ∈ m.divisors.filter (fun k ↦ ¬ 2 ≤ k),
          chiFourReal m * ArithmeticFunction.vonMangoldt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hk
      have hk_pos : 0 < k :=
        Nat.pos_of_dvd_of_pos hk.1.1 (lt_of_le_of_lt (by omega) (Finset.mem_Ioc.mp hm).1)
      have hk1 : k = 1 := by omega
      rw [hk1, ArithmeticFunction.vonMangoldt_apply_one, mul_zero]
    rw [← hsplit, hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at hk
    have hmk : (m / k) * k = m := Nat.div_mul_cancel hk.1.1
    calc
      chiFourReal m * ArithmeticFunction.vonMangoldt k
          = chiFourReal ((m / k) * k) * ArithmeticFunction.vonMangoldt k := by rw [hmk]
      _ = (chiFourReal (m / k) * chiFourReal k) * ArithmeticFunction.vonMangoldt k := by
            rw [hchi_mul]
      _ = chiFourReal (m / k) * (chiFourReal k * ArithmeticFunction.vonMangoldt k) := by ring
  rw [hlog_eq, Finset.sum_sigma']
  set S0 := (Finset.Ioc p U).sigma (fun m ↦ m.divisors.filter (fun k ↦ 2 ≤ k))
  set Pairs := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 2 U)).filter
    (fun dk : ℕ × ℕ ↦ p < dk.1 * dk.2 ∧ dk.1 * dk.2 ≤ U)
  have hbij_pairs :
      (∑ x ∈ S0, chiFourReal (x.1 / x.2) * (chiFourReal x.2 * ArithmeticFunction.vonMangoldt x.2)) =
        ∑ dk ∈ Pairs, chiFourReal dk.1 * (chiFourReal dk.2 * ArithmeticFunction.vonMangoldt dk.2) := by
    refine Finset.sum_bij'
      (fun x _ ↦ (x.1 / x.2, x.2))
      (fun dk _ ↦ ⟨dk.1 * dk.2, dk.2⟩)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨hpm, hmU⟩, ⟨hk_dvd, _⟩, hk2⟩
      have hk_pos : 0 < x.2 := by omega
      have hmul : (x.1 / x.2) * x.2 = x.1 := Nat.div_mul_cancel hk_dvd
      have hk_le_m : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hk_dvd
      have hd_pos : 0 < x.1 / x.2 := Nat.div_pos hk_le_m hk_pos
      have hd_le_m : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hk2, by omega⟩⟩, ?_, ?_⟩
      · rw [hmul]; exact hpm
      · rw [hmul]; exact hmU
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨hd1, _⟩, ⟨hk2, _⟩⟩, hpm, hmU⟩
      simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hpm, hmU⟩, ⟨dvd_mul_left dk.2 dk.1, by omega⟩, hk2⟩
    · simp only [S0, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      ext <;> simp [Nat.div_mul_cancel hx.2.1.1]
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      ext <;> simp [Nat.mul_div_cancel _ (by omega : 0 < dk.2)]
  rw [hbij_pairs]
  set P_gt := Pairs.filter (fun dk : ℕ × ℕ ↦ K < dk.2)
  set P_le := Pairs.filter (fun dk : ℕ × ℕ ↦ dk.2 ≤ K)
  have hP_union : Pairs = P_gt ∪ P_le := by
    ext dk
    simp only [Finset.mem_union, P_gt, P_le, Finset.mem_filter]
    constructor
    · intro h
      rcases le_or_gt dk.2 K with hkK | hkK
      · exact Or.inr ⟨h, hkK⟩
      · exact Or.inl ⟨h, hkK⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint P_gt P_le := by
    rw [Finset.disjoint_left]
    intro dk h1 h2
    simp only [P_gt, P_le, Finset.mem_filter] at h1 h2
    omega
  rw [hP_union, Finset.sum_union hdisj]
  have hsum_gt :
      (∑ dk ∈ P_gt, chiFourReal dk.1 * (chiFourReal dk.2 * ArithmeticFunction.vonMangoldt dk.2)) =
        (psiChiFour (U : ℝ) - psiChiFour (p : ℝ)) +
          (∑ d ∈ (Finset.Icc 3 (U / K)).filter Odd,
            chiFourReal d *
              (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((max K (p / d) : ℕ) : ℝ))) := by
    set S_gt := (Finset.Icc 1 (U / K)).sigma (fun d ↦ Finset.Ioc (max K (p / d)) (U / d))
    have hbij_gt :
        (∑ dk ∈ P_gt, chiFourReal dk.1 * (chiFourReal dk.2 * ArithmeticFunction.vonMangoldt dk.2)) =
          ∑ x ∈ S_gt, chiFourReal x.1 * (chiFourReal x.2 * ArithmeticFunction.vonMangoldt x.2) := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.1, dk.2⟩)
        (fun x _ ↦ (x.1, x.2))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_gt, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨hd1, _⟩, ⟨_, _⟩⟩, hpm, hmU⟩, hkK⟩
        have hd_le_div : dk.1 ≤ U / K := (Nat.le_div_iff_mul_le hK1).mpr (by nlinarith)
        have hpd : p / dk.1 < dk.2 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.1)).mpr (by linarith)
        have hkU : dk.2 ≤ U / dk.1 :=
          (Nat.le_div_iff_mul_le (by omega : 0 < dk.1)).mpr (by linarith)
        simp only [S_gt, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hd1, hd_le_div⟩, ⟨max_lt hkK hpd, hkU⟩⟩
      · simp only [S_gt, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hd1, hd_div⟩, ⟨hmax, hkU⟩⟩
        have hkK : K < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
        have hpd : p / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
        have hpm : p < x.1 * x.2 := by
          rw [mul_comm]
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hpd
        have hmU : x.1 * x.2 ≤ U := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hkU
        have hdU : x.1 ≤ U := le_trans hd_div (Nat.div_le_self U K)
        have hkU' : x.2 ≤ U := le_trans hkU (Nat.div_le_self U x.1)
        simp only [P_gt, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, hdU⟩, ⟨by omega, hkU'⟩⟩, hpm, hmU⟩, hkK⟩
    rw [hbij_gt]
    dsimp only [S_gt]
    rw [← Finset.sum_sigma' (f := fun d k ↦
      chiFourReal d * (chiFourReal k * ArithmeticFunction.vonMangoldt k))]
    have hIcc_sum :
        (∑ d ∈ Finset.Icc 1 (U / K),
          ∑ k ∈ Finset.Ioc (max K (p / d)) (U / d),
            chiFourReal d * (chiFourReal k * ArithmeticFunction.vonMangoldt k)) =
        ∑ d ∈ Finset.Icc 1 (U / K),
          chiFourReal d * (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((max K (p / d) : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.mem_Icc] at hd
      have hK_le_div : K ≤ U / d := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_
        have hdK : d * K ≤ U := (Nat.le_div_iff_mul_le hK1).mp hd.2
        linarith
      have hp_le_div : p / d ≤ U / d := Nat.div_le_div_right hpU
      exact psiChiFour_Ioc_sub (max_le hK_le_div hp_le_div)
    rw [hIcc_sum]
    have h1_div : 1 ≤ U / K := Nat.div_pos (hKp.trans hpU) hK1
    have hIcc_split : Finset.Icc 1 (U / K) = insert 1 (Finset.Icc 2 (U / K)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (U / K) := by simp
    rw [hIcc_split, Finset.sum_insert hnot1]
    have hd1_term :
        chiFourReal 1 * (psiChiFour ((U / 1 : ℕ) : ℝ) - psiChiFour ((max K (p / 1) : ℕ) : ℝ)) =
          psiChiFour (U : ℝ) - psiChiFour (p : ℝ) := by
      have hchi1 : chiFourReal 1 = 1 := by simp [chiFourReal]
      rw [hchi1, one_mul, Nat.div_one, Nat.div_one, max_eq_right hKp]
    rw [hd1_term]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (U / K)) Odd]
    have heven_zero :
        (∑ d ∈ (Finset.Icc 2 (U / K)).filter (fun d ↦ ¬ Odd d),
          chiFourReal d *
            (psiChiFour ((U / d : ℕ) : ℝ) - psiChiFour ((max K (p / d) : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      have h2 : d % 2 = 0 := by
        rw [Nat.odd_iff] at hd
        omega
      have hchi0 : chiFourReal d = 0 := by simp [chiFourReal, h2]
      rw [hchi0, zero_mul]
    rw [heven_zero, add_zero]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd2, hdU⟩, hodd⟩
      refine ⟨⟨?_, hdU⟩, hodd⟩
      rw [Nat.odd_iff] at hodd
      omega
    · rintro ⟨⟨hd3, hdU⟩, hodd⟩
      exact ⟨⟨by omega, hdU⟩, hodd⟩
  have hsum_le :
      (∑ dk ∈ P_le, chiFourReal dk.1 * (chiFourReal dk.2 * ArithmeticFunction.vonMangoldt dk.2)) =
        ∑ k ∈ Finset.Icc 2 K,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
              ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ))) := by
    set S_le := (Finset.Icc 2 K).sigma (fun k ↦ Finset.Ioc (p / k) (U / k))
    have hbij_le :
        (∑ dk ∈ P_le, chiFourReal dk.1 * (chiFourReal dk.2 * ArithmeticFunction.vonMangoldt dk.2)) =
          ∑ x ∈ S_le, chiFourReal x.2 * (chiFourReal x.1 * ArithmeticFunction.vonMangoldt x.1) := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.2, dk.1⟩)
        (fun x _ ↦ (x.2, x.1))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_le, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨_, _⟩, ⟨hk2, _⟩⟩, hpm, hmU⟩, hkK⟩
        have hpk : p / dk.2 < dk.1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.2)).mpr hpm
        have hkU : dk.1 ≤ U / dk.2 := (Nat.le_div_iff_mul_le (by omega : 0 < dk.2)).mpr hmU
        simp only [S_le, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hk2, hkK⟩, ⟨hpk, hkU⟩⟩
      · simp only [S_le, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hk2, hkK⟩, ⟨hpk, hdU⟩⟩
        have hpm : p < x.2 * x.1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hpk
        have hmU : x.2 * x.1 ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hdU
        have hd_pos : 1 ≤ x.2 := by
          by_contra h0
          have : x.2 = 0 := by omega
          rw [this, zero_mul] at hpm
          omega
        have hdU' : x.2 ≤ U := le_trans hdU (Nat.div_le_self U x.1)
        have hkU' : x.1 ≤ U := le_trans (Nat.le_mul_of_pos_left x.1 hd_pos) hmU
        simp only [P_le, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd_pos, hdU'⟩, ⟨hk2, hkU'⟩⟩, hpm, hmU⟩, hkK⟩
    rw [hbij_le]
    dsimp only [S_le]
    rw [← Finset.sum_sigma' (f := fun k d ↦
      chiFourReal d * (chiFourReal k * ArithmeticFunction.vonMangoldt k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    have hp0 : 0 ≤ p / k := Nat.zero_le _
    have hdiv : p / k ≤ U / k := Nat.div_le_div_right hpU
    have hsub : Finset.Icc 1 (p / k) ⊆ Finset.Icc 1 (U / k) :=
      Finset.Icc_subset_Icc_right hdiv
    have hsdiff : Finset.Icc 1 (U / k) \ Finset.Icc 1 (p / k) = Finset.Ioc (p / k) (U / k) := by
      ext d
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hsum := Finset.sum_sdiff hsub (f := chiFourReal)
    rw [hsdiff] at hsum
    have hdiff : (∑ d ∈ Finset.Ioc (p / k) (U / k), chiFourReal d) =
        (∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
          (∑ d ∈ Finset.Icc 1 (p / k), chiFourReal d) := by linarith
    rw [hdiff, hchi_sum (U / k), hchi_sum (p / k)]
  rw [hsum_gt, hsum_le]

/-- **T164.4 (Unconditional `O(H / log p_n)` Cardinality Bound on `(1, 1 mod 4)` Balanced Semiprimes)**:
Bounds `T161.3`'s `(1, 1 mod 4)` balanced-semiprime pair set above `⌊p_n^{7/16}⌋ + 1` by `C * H / log p_n`. -/
theorem exists_one_mod_four_balanced_semiprime_card_le_span_div_log :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let d₁ := Nat.floor ((nthPrime n : ℝ) ^ (7 / 16 : ℝ)) + 1
      (((((Finset.Icc d₁ (Nat.sqrt (counterexampleUpper n))).filter
            (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℕ) : ℝ) ≤
        C * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) := by
  obtain ⟨C, hC_pos, N₀, hbound⟩ := exists_balanced_semiprime_card_le_span_div_log
  refine ⟨C, hC_pos, N₀, fun n hn ↦ ?_⟩
  intro d₁
  set L₀ := Nat.floor ((nthPrime n : ℝ) ^ (7 / 16 : ℝ))
  set U₀ := Nat.sqrt (counterexampleUpper n)
  have hsub1 :
      (Finset.Icc d₁ U₀).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1) ⊆
        (Finset.Ioc L₀ U₀).filter Nat.Prime := by
    intro q₁ hq₁
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hq₁ ⊢
    exact ⟨⟨by omega, hq₁.1.2⟩, hq₁.2.1⟩
  have hsub2 :
      ∀ q₁ : ℕ,
        (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1) ⊆
          (Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime := by
    intro q₁ q₂ hq₂
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq₂ ⊢
    exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) hq₂.1.1, hq₂.1.2⟩, hq₂.2.1⟩
  have hcard_le :
      (((Finset.Icc d₁ U₀).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card ≤
        ∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
          ((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card := by
    rw [Finset.card_sigma]
    refine le_trans (Finset.sum_le_sum fun q₁ _ ↦ Finset.card_le_card (hsub2 q₁)) ?_
    exact Finset.sum_le_sum_of_subset hsub1
  have hcast :
      ((((((Finset.Icc d₁ U₀).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max q₁ (nthPrime n / q₁)) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℕ) : ℝ)) ≤
        ∑ q₁ ∈ (Finset.Ioc L₀ U₀).filter Nat.Prime,
          (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcard_le
  exact le_trans hcast (hbound n hn)

/-- **T164.5 (Endgame Gateway `3Y'` — Super-Polylog-Width `1 (mod 4)` Annulus Semiprime Dominance Gateway)**:
Eliminates all `q₁ ∈ (polylogBalancedCutoff K n, ⌊√U_n⌋]` (`O_K(H log log p_n / log^2 p_n) = o(H / log p_n)` via `T141.2`)
from `Gateway 3Y` (`T161.3`), reducing `∀ᶠ n in atTop, AndricaAt n` strictly to `q₁ ≤ polylogBalancedCutoff K n`
where every cofactor window is pairwise disjoint (`q₁ ≤ p_n / H`) and has width `≥ (log p_n)^K - 1`. -/
theorem exists_superPolylog_one_mod_four_annulus_semiprime_gateway
    (K : ℕ) (hK : 1 ≤ K) (d : ℕ → ℕ)
    (hd : ∀ᶠ n in Filter.atTop, 3 ≤ d n ∧ d n ≤ polylogBalancedCutoff K n ∧
      counterexampleUpper n < (d n) ^ 3)
    (hbound : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop,
      (∑ q₁ ∈ (Finset.Icc (d n) (polylogBalancedCutoff K n)).filter
          (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1),
        (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter
          (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) +
        ε * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) ≤
      (((counterexampleInterval n).filter (fun m ↦
        m % 4 = 1 ∧ d n ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 ∧
          ∀ q ∈ Finset.Icc (d n) (Nat.sqrt (counterexampleUpper n)),
            q.Prime → q % 4 = 3 → ¬(q ∣ m))).card : ℝ)) :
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
      (3 ≤ d n ∧ d n ≤ polylogBalancedCutoff K n ∧ counterexampleUpper n < (d n) ^ 3) ∧
      ((∑ q₁ ∈ (Finset.Icc (d n) (polylogBalancedCutoff K n)).filter
          (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1),
        (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter
          (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) +
        ε * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) ≤
      (((counterexampleInterval n).filter (fun m ↦
        m % 4 = 1 ∧ d n ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 ∧
          ∀ q ∈ Finset.Icc (d n) (Nat.sqrt (counterexampleUpper n)),
            q.Prime → q % 4 = 3 → ¬(q ∣ m))).card : ℝ)) :=
    (Filter.eventually_ge_atTop N₀).and
      ((hp_atTop.eventually_ge_atTop 16).and
        ((hlog_atTop.eventually_ge_atTop (max 4 ((2 * C / ε + 1) ^ 2))).and
          (hd.and hev_bound)))
  refine hev_all.mono fun n hn ↦ ?_
  rcases hn with ⟨hn_N0, hp_ge16, hlog_ge, ⟨hd3, hd_le_L, hcube⟩, hbound_n⟩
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
  have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
  have hH_pos : 0 < H := by
    rw [hH_eq]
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
  set P_all := (Finset.Icc (d n) (Nat.sqrt U)).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)
  set P_disj := (Finset.Icc (d n) L).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)
  set P_collar := (Finset.Ioc L (Nat.sqrt U)).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)
  let A : ℕ → Finset ℕ := fun q₁ ↦
    (Finset.Ioc (max q₁ (p / q₁)) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)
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
  have h4p_lt : 4 * p < H ^ 2 := by
    rw [hH_eq, add_comm]
    exact Nat.lt_succ_sqrt' (4 * p)
  have hdisj_rewrite :
      (∑ q₁ ∈ P_disj, (A q₁).card) =
        ∑ q₁ ∈ P_disj,
          ((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card := by
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    simp only [P_disj, Finset.mem_filter, Finset.mem_Icc] at hq₁
    have hq₁_pos : 0 < q₁ := by omega
    have hq₁_le_div : q₁ ≤ p / H := le_trans hq₁.1.2 hL_le_div_span
    have hq₁_mul_H : q₁ * H ≤ p := (Nat.le_div_iff_mul_le hH_pos).mp hq₁_le_div
    have h4q_lt : 4 * q₁ * H < H * H := by
      calc
        4 * q₁ * H = 4 * (q₁ * H) := by ring
        _ ≤ 4 * p := Nat.mul_le_mul_left 4 hq₁_mul_H
        _ < H ^ 2 := h4p_lt
        _ = H * H := by ring
    have hq₁_le_H : q₁ ≤ H := by nlinarith
    have hq₁_sq_le_p : q₁ * q₁ ≤ p := by
      calc
        q₁ * q₁ ≤ H * q₁ := Nat.mul_le_mul_right q₁ hq₁_le_H
        _ = q₁ * H := by ring
        _ ≤ p := hq₁_mul_H
    have hmax : max q₁ (p / q₁) = p / q₁ :=
      max_eq_right ((Nat.le_div_iff_mul_le hq₁_pos).mpr hq₁_sq_le_p)
    dsimp only [A]
    rw [hmax]
  have hcollar_le :
      ((P_collar.sigma A).card : ℝ) ≤
        C * (H : ℝ) * Real.log (Real.log (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 := by
    have hsub1 : P_collar ⊆ (Finset.Ioc L (Nat.sqrt U)).filter Nat.Prime := by
      intro q₁ hq₁
      simp only [P_collar, Finset.mem_filter] at hq₁ ⊢
      exact ⟨hq₁.1, hq₁.2.1⟩
    have hsub2 :
        ∀ q₁ : ℕ, A q₁ ⊆ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime := by
      intro q₁ q₂ hq₂
      simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hq₂ ⊢
      have hmax_le : max (q₁ - 1) (p / q₁) ≤ max q₁ (p / q₁) :=
        max_le_max_right _ (Nat.sub_le q₁ 1)
      exact ⟨⟨lt_of_le_of_lt hmax_le hq₂.1.1, hq₂.1.2⟩, hq₂.2.1⟩
    have hcard_nat :
        (P_collar.sigma A).card ≤
          (((Finset.Ioc L (Nat.sqrt U)).filter Nat.Prime).sigma
            (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime)).card := by
      rw [Finset.card_sigma, Finset.card_sigma]
      refine le_trans (Finset.sum_le_sum fun q₁ _ ↦ Finset.card_le_card (hsub2 q₁)) ?_
      exact Finset.sum_le_sum_of_subset hsub1
    have hcard_R :
        ((P_collar.sigma A).card : ℝ) ≤
          ((((Finset.Ioc L (Nat.sqrt U)).filter Nat.Prime).sigma
            (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime)).card : ℝ) := by
      exact_mod_cast hcard_nat
    exact le_trans hcard_R (hcard_collar n hn_N0)
  have hP_all_cast :
      ((P_all.sigma A).card : ℝ) =
        (∑ q₁ ∈ P_disj,
          (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) +
        ((P_collar.sigma A).card : ℝ) := by
    have hnat :
        (P_all.sigma A).card =
          (∑ q₁ ∈ P_disj,
            ((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card) +
          (P_collar.sigma A).card := by
      rw [hbal_split, hdisj_rewrite]
    exact_mod_cast hnat
  have hgt_R :
      ((P_all.sigma A).card : ℝ) <
        (((counterexampleInterval n).filter (fun m ↦
          m % 4 = 1 ∧ d n ≤ m.minFac ∧ m ≠ (Nat.sqrt p + 1) ^ 2 ∧
            ∀ q ∈ Finset.Icc (d n) (Nat.sqrt U),
              q.Prime → q % 4 = 3 → ¬(q ∣ m))).card : ℝ) := by
    linarith only [hP_all_cast, hcollar_le, herr_lt, hbound_n]
  have hgt :
      (P_all.sigma A).card <
        ((counterexampleInterval n).filter (fun m ↦
          m % 4 = 1 ∧ d n ≤ m.minFac ∧ m ≠ (Nat.sqrt p + 1) ^ 2 ∧
            ∀ q ∈ Finset.Icc (d n) (Nat.sqrt U),
              q.Prime → q % 4 = 3 → ¬(q ∣ m))).card :=
    Nat.cast_lt.mp hgt_R
  exact andricaAt_of_one_mod_four_sifted_card_gt_semiprimes hd3 hcube hgt

end Andrica
