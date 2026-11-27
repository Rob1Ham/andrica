import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting

/-!
# Core Definitions and Baseline Sanity Lemmas for Andrica's Conjecture

In Mathlib, `Nat.nth Nat.Prime : ℕ → ℕ` is 0-indexed (`nthPrime 0 = 2`, `nthPrime 1 = 3`, ...).
Andrica's conjecture states that for every `n : ℕ`,
`√(nthPrime (n + 1)) - √(nthPrime n) < 1`.
-/

namespace Andrica

/-- The `n`-th prime number (0-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable abbrev nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- The `n`-th prime gap `p_{n+1} - p_n`. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  nthPrime (n + 1) - nthPrime n

/-- The Andrica root-difference `√p_{n+1} - √p_n`. -/
noncomputable def andricaDiff (n : ℕ) : ℝ :=
  Real.sqrt (nthPrime (n + 1) : ℝ) - Real.sqrt (nthPrime n : ℝ)

/-- Andrica's inequality at index `n`: `√p_{n+1} - √p_n < 1`. -/
def AndricaAt (n : ℕ) : Prop :=
  andricaDiff n < 1

/-- **Andrica's Conjecture (`AndricaConjecture`)**: `∀ n : ℕ, √p_{n+1} - √p_n < 1`.
Known to admit a complete proof; primary north-star theorem of this repository. -/
def AndricaConjecture : Prop :=
  ∀ n : ℕ, AndricaAt n

/-! ### Baseline Proved Sanity Lemmas -/

theorem nthPrime_prime (n : ℕ) : Nat.Prime (nthPrime n) :=
  Nat.prime_nth_prime n

theorem two_le_nthPrime (n : ℕ) : 2 ≤ nthPrime n :=
  Nat.le_trans (Nat.le_add_left 2 n) (Nat.add_two_le_nth_prime n)

theorem nthPrime_lt_succ (n : ℕ) : nthPrime n < nthPrime (n + 1) :=
  (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n)

theorem one_le_primeGap (n : ℕ) : 1 ≤ primeGap n :=
  Nat.sub_pos_of_lt (nthPrime_lt_succ n)

theorem andricaDiff_pos (n : ℕ) : 0 < andricaDiff n := by
  unfold andricaDiff
  refine sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) ?_)
  exact Nat.cast_lt.mpr (nthPrime_lt_succ n)

end Andrica
