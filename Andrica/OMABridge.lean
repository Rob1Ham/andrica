import Andrica.Verified4M

/-!
# Open Math Agents (`FormalConjectures.Wikipedia.Andrica`) Target Bridges (`T65`)

Pins byte-exact definitional and reduction bridges between our internal `AndricaConjecture`
development and the two upstream `google-deepmind/formal-conjectures` declarations graded by
Open Math Agents (`GuillaumeBAUD-coder/open-math-agents`, `research/OMA_TARGET.md`):

1. `Andrica.andrica_conjecture` (`FormalConjectures/Wikipedia/Andrica.lean:38`):
   `∀ (n : ℕ), Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1`
2. `Andrica.andrica_conjecture.ferreira_large_n` (`FormalConjectures/Wikipedia/Andrica.lean:46`):
   `∀ᶠ n in Filter.atTop, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1`

Note: Upstream `FormalConjectures.Wikipedia.Andrica` opens `namespace Andrica`, so we never
declare `andrica_conjecture` in `namespace Andrica` to avoid identifier collisions.
-/

namespace Andrica

/-- **T65.1 (Definitional Equivalence with `FormalConjectures.Wikipedia.Andrica`)**:
`AndricaConjecture` unfolds definitionally (`Iff.rfl`) to `type_of% @Andrica.andrica_conjecture`. -/
theorem andricaConjecture_iff_formalConjectures :
    AndricaConjecture ↔
      ∀ n : ℕ, Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 :=
  Iff.rfl

/-- **T65.2 (Effective Threshold Bridge to `andrica_conjecture.ferreira_large_n`)**:
Any bound establishing `AndricaAt n` above a prime threshold `N₀ ≤ nthPrime n` immediately
yields the upstream `Filter.atTop` asymptotic statement. -/
theorem eventually_formalConjectures_of_nthPrime_ge
    (N₀ : ℕ) (h_large : ∀ n : ℕ, N₀ ≤ nthPrime n → AndricaAt n) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 :=
  Filter.eventually_atTop.mpr ⟨N₀, fun n hn =>
    h_large n (Nat.le_trans hn (Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)))⟩

/-- **T65.3 (`Verified4M` + Tail Bridge to `type_of% @Andrica.andrica_conjecture`)**:
Combines our `native_decide`-free `4,000,000` Pratt ladder (`andricaAt_of_nthPrime_lt_4000000`)
with any tail proof for `4000000 ≤ nthPrime n` to produce the exact upstream target type. -/
theorem formalConjectures_of_nthPrime_ge_4000000
    (h_large : ∀ n : ℕ, 4000000 ≤ nthPrime n → AndricaAt n) (n : ℕ) :
    Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  rcases lt_or_ge (nthPrime n) 4000000 with hlt | hge
  · exact andricaAt_of_nthPrime_lt_4000000 hlt
  · exact h_large n hge

/-- **T65.4 (Standalone Two-Step OMA Reduction Combiner)**:
Zero-`Andrica`-definition split (`H1`: finite prefix `< N₀`; `H2`: tail `≥ N₀`) ready for
verbatim inclusion in `reductions/Andrica.andrica_conjecture.R1.lean` if splitting across
multiple `512 KiB` OMA step files. -/
theorem formalConjectures_of_prefix_and_tail (N₀ : ℕ)
    (h_prefix : ∀ n : ℕ, n.nth Nat.Prime < N₀ →
      Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1)
    (h_tail : ∀ n : ℕ, N₀ ≤ n.nth Nat.Prime →
      Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1)
    (n : ℕ) :
    Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1 := by
  rcases lt_or_ge (n.nth Nat.Prime) N₀ with hlt | hge
  · exact h_prefix n hlt
  · exact h_tail n hge

end Andrica
