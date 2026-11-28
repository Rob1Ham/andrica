import Andrica.MidpointReflectedRoughCoprimeUniqueness
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Wilson

/-!
# Task `T193` — Exact Midpoint-Wing Rising-Factorial Identity, Wilson Reflection & Rough Valuation Dichotomy

Isolated Neon proof task (`Andrica/Tasks/T193_MidpointRisingFactorialAndSmoothValuation.lean`).
Read `Andrica/MidpointSagittaGateway.lean` (`midpoint_halfGap_and_equal_area_pi_annuli`),
`Andrica/ContextualBitCollarsAndEqualWings.lean` (`T160.4`: `card_midpoint_left_and_right_wings_eq`), and
`Andrica/MidpointReflectedRoughCoprimeUniqueness.lean` (`T169.2`–`T169.3`) first!

The Wave 41 numerical probe compares the sets of factors in the midpoint decomposition on 1,999 consecutive odd prime pairs.
At revision `77ca32e`, the four statements below each contain a Lean placeholder.
The proposed identities for Prong `3W` (`D^2 < M`) are
1. **`T193.1` (`midpoint_wing_prod_mul_eq_Ioo_prod`)**:
   For every `1 ≤ n`, the open prime-gap product `∏ m ∈ Finset.Ioo p_n p_{n+1}, m` factors symmetrically around
   `M = primeMidpoint n` into `M * ∏ j ∈ Finset.Ico 1 D, ((M - j) * (M + j))` (`= M * ∏_{j=1}^{D-1} (M^2 - j^2)`).
2. **`T193.2` (`factorial_mul_midpoint_wing_prod_eq_pred_factorial`)**:
   Exact rising-factorial / central-binomial identity:
   `(nthPrime n).factorial * primeMidpoint n * (∏ j ∈ Finset.Ico 1 (primeHalfGap n), ((primeMidpoint n - j) * (primeMidpoint n + j))) = (nthPrime (n + 1) - 1).factorial`!
3. **`T193.3` (`factorial_mul_midpoint_wing_prod_add_one_dvd_succ`)**:
   Wilson reflection law across consecutive primes (`∀ n ≥ 1`):
   `nthPrime (n + 1) ∣ ((nthPrime n).factorial * primeMidpoint n * (∏ j ∈ Finset.Ico 1 (primeHalfGap n), ((primeMidpoint n - j) * (primeMidpoint n + j))) + 1)`
   (`via Nat.Prime.dvd_factorial_pred_add_one` / `ZMod.wilsons_lemma`!).
4. **`T193.4` (`rough_prime_dvd_Ioo_prod_iff_dvd_wing_and_not_sq`)**:
   For `1 ≤ n` and any prime `q ≥ 2 * primeHalfGap n - 1`:
   if `¬ (q ∣ primeMidpoint n)`, then `q ∣ (∏ m ∈ Finset.Ioo (nthPrime n) (nthPrime (n + 1)), m) ↔ ∃! j ∈ Finset.Ico 1 (primeHalfGap n), q ∣ (primeMidpoint n - j) * (primeMidpoint n + j)`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T193.1 (Symmetric Midpoint-Wing Factorization of the Open Prime-Gap Product)**:
For every `1 ≤ n`, `M * ∏_{1 ≤ j < D} ((M - j) * (M + j)) = ∏_{p_n < m < p_{n+1}} m`. -/
theorem midpoint_wing_prod_mul_eq_Ioo_prod {n : ℕ} (hn : 1 ≤ n) :
    primeMidpoint n *
        (∏ j ∈ Finset.Ico 1 (primeHalfGap n),
          ((primeMidpoint n - j) * (primeMidpoint n + j))) =
      ∏ m ∈ Finset.Ioo (nthPrime n) (nthPrime (n + 1)), m := by
  sorry

/-- **T193.2 (ExactFactorial-Midpoint Wing Product Identity)**:
For every `1 ≤ n`, `p_n! * M * ∏_{1 ≤ j < D} ((M - j) * (M + j)) = (p_{n+1} - 1)!`. -/
theorem factorial_mul_midpoint_wing_prod_eq_pred_factorial {n : ℕ} (hn : 1 ≤ n) :
    (nthPrime n).factorial * primeMidpoint n *
        (∏ j ∈ Finset.Ico 1 (primeHalfGap n),
          ((primeMidpoint n - j) * (primeMidpoint n + j))) =
      (nthPrime (n + 1) - 1).factorial := by
  sorry

/-- **T193.3 (Wilson Prime-Gap Reflection Congruence Across `2M`-Complement Wings)**:
For every `1 ≤ n`, `p_{n+1}` divides `p_n! * M * ∏_{1 ≤ j < D} ((M - j) * (M + j)) + 1`. -/
theorem factorial_mul_midpoint_wing_prod_add_one_dvd_succ {n : ℕ} (hn : 1 ≤ n) :
    nthPrime (n + 1) ∣
      ((nthPrime n).factorial * primeMidpoint n *
        (∏ j ∈ Finset.Ico 1 (primeHalfGap n),
          ((primeMidpoint n - j) * (primeMidpoint n + j))) + 1) := by
  sorry

/-- **T193.4 (Unique Wing Localization of Rough Prime Factors of the Gap Product)**:
For `1 ≤ n` and any prime `q ≥ 2D - 1` not dividing `M`, `q` divides `∏_{p_n < m < p_{n+1}} m`
if and only if `q` divides `(M - j) * (M + j)` for a **unique** `j ∈ [1, D)`. -/
theorem rough_prime_dvd_Ioo_prod_iff_existsUnique_wing {n q : ℕ} (hn : 1 ≤ n)
    (hq : q.Prime) (hq_ge : 2 * primeHalfGap n - 1 ≤ q) (hqM : ¬ q ∣ primeMidpoint n) :
    q ∣ (∏ m ∈ Finset.Ioo (nthPrime n) (nthPrime (n + 1)), m) ↔
      ∃! j, j ∈ Finset.Ico 1 (primeHalfGap n) ∧
        q ∣ (primeMidpoint n - j) * (primeMidpoint n + j) := by
  sorry

end Andrica
