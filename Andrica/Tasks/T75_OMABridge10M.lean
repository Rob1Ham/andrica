import Andrica.Verified10M
import Andrica.OMABridge
import Andrica.MultiplicativeSidonCoprimeEquiv

/-!
# Task `T75` — Ten-Million (`10^7`) Open Math Agents (`FormalConjectures`) & Coprime-Isolation Bridges

Isolated Neon proof task (`Andrica/Tasks/T75_OMABridge10M.lean`).
Read `Andrica/OMABridge.lean`, `Andrica/Verified10M.lean`, and
`Andrica/MultiplicativeSidonCoprimeEquiv.lean` first!

Upgrades the `FormalConjectures.Wikipedia.Andrica` tail-reduction bridge and `Gateway 3L`
coprime-isolation equivalence to our newly certified `10,000,000` (`10^7`, `664,579` primes)
zero-`native_decide` Pratt ladder horizon!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T75.1 (`Verified10M` + Tail Bridge to `type_of% @Andrica.andrica_conjecture`)**:
Combines our `native_decide`-free `10,000,000` Pratt ladder (`andricaAt_of_nthPrime_lt_10000000`)
with any tail proof for `10000000 ≤ nthPrime n` to produce the exact upstream target type. -/
theorem formalConjectures_of_nthPrime_ge_10000000
    (h_large : ∀ n : ℕ, 10000000 ≤ nthPrime n → AndricaAt n) (n : ℕ) :
    Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  rcases lt_or_ge (nthPrime n) 10000000 with hlt | hge
  · exact andricaAt_of_nthPrime_lt_10000000 hlt
  · exact h_large n hge

private lemma one_le_of_ten_million_le_nthPrime {n : ℕ} (hge : 10000000 ≤ nthPrime n) :
    1 ≤ n := by
  rcases n with _ | n
  · have h0 : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two
    omega
  · exact Nat.succ_le_succ (Nat.zero_le n)

/-- **T75.2 (Pillai–Brauer Coprime-Isolation Equivalence Above `10,000,000`)**:
Combines `andricaAt_of_nthPrime_lt_10000000` with `andricaAt_iff_exists_coprime_all` (`T72.5`). -/
theorem andricaConjecture_iff_coprime_all_ge_10000k :
    AndricaConjecture ↔
      ∀ n : ℕ, 10000000 ≤ nthPrime n →
        ∃ m ∈ counterexampleInterval n,
          ∀ m' ∈ counterexampleInterval n, m' ≠ m → Nat.Coprime m m' := by
  constructor
  · intro h n hge
    exact (andricaAt_iff_exists_coprime_all (one_le_of_ten_million_le_nthPrime hge)).mp (h n)
  · intro h n
    rcases lt_or_ge (nthPrime n) 10000000 with hlt | hge
    · exact andricaAt_of_nthPrime_lt_10000000 hlt
    · exact (andricaAt_iff_exists_coprime_all (one_le_of_ten_million_le_nthPrime hge)).mpr (h n hge)

end Andrica
