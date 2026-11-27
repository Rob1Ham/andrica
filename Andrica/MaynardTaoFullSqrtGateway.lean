import Andrica.SmoothDivisorCubicAndDuality

/-!
# Task `T87` — Non-CRT Full-`√p` Hyperbolic Divisor-Duality Sieve Gateway (`Gateway 3R`)

Isolated Neon proof task (`Andrica/Tasks/T87_MaynardTaoFullSqrtGateway.lean`).
Read `Andrica/QuarterRoughnessTrichotomy.lean` (`four_le_card_divisors_of_not_andricaAt`) and
`Andrica/SmoothDivisorCubicAndDuality.lean` (`card_divisors_eq_two_mul_le_sqrt_succ`, `T80.2`) first!

Combines `T65.2` (`τ(m) ≥ 4` on non-square counterexamples) with `T80.2` (`τ(m) = 2 * #{d ≤ s+1 : d ∣ m}`
outside `{s(s+1), (s+1)^2}`) to establish **Endgame Gateway 3R**:
- On every prime `q ∈ counterexampleInterval n`, `#{d ≤ s + 1 : d ∣ q} = 1`, so `2 - #{d ≤ s+1 : d ∣ q} = +1`!
- Under `¬ AndricaAt n`, every `m ∈ counterexampleInterval n \ {s * (s + 1), (s + 1) ^ 2}` has
  `2 - #{d ≤ s + 1 : d ∣ m} ≤ 0`!
- Gate-0 verified up to `p = 20,831,323` (`wave20_deep_probe.py`): with Maynard–Tao polynomial
  `w m = (∑_{d ∣ m, d ≤ s+1} μ(d) (log((s+2)/d)/log(s+2))^{8/5})^2`, the sum is strictly positive
  (`+14.3 → +30.6 → +64.5 → +75.2 → +91.9 → +210.5 → +208.0 > 0`) across all record gaps while `< 0` on `J_CRT`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T87.1 (Pointwise Nonpositivity of `2 - #{d ≤ s+1 : d ∣ m}` Under `¬ AndricaAt n`)**:
If `¬ AndricaAt n`, then every `m ∈ counterexampleInterval n \ {s * (s + 1), (s + 1) ^ 2}` has at least
`2` divisors in `[1, Nat.sqrt (nthPrime n) + 1]`. -/
theorem two_le_card_divisors_le_sqrt_succ_of_not_andricaAt {n m : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n)
    (hne_pronic : m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1))
    (hne_sq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    2 ≤ (m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card := by
  have h4 := four_le_card_divisors_of_not_andricaAt hnot hm hne_sq
  have hdual := card_divisors_eq_two_mul_le_sqrt_succ hm hne_pronic hne_sq
  omega

/-- **T87.2 (Endgame Gateway 3R — Weighted Hyperbolic Divisor-Duality Sieve Gateway)**:
For every `n : ℕ` and any nonnegative weight `w : ℕ → ℝ` (`∀ m, 0 ≤ w m`, e.g., squared Maynard–Tao /
Selberg weights `w m = (∑_{d ∣ m, d ≤ R} λ_d) ^ 2`), if
`0 < ∑ m ∈ I_n \ {s(s+1), (s+1)^2}, (2 - #{d ≤ s+1 : d ∣ m}) * w m`, then `AndricaAt n` holds! -/
theorem andricaAt_of_weighted_divisor_duality_pos {n : ℕ} (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hpos :
      0 < ∑ m ∈ (counterexampleInterval n).filter
            (fun m ↦ m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) ∧
              m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
          (2 - ((m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card : ℝ)) * w m) :
    AndricaAt n := by
  by_contra hnot
  have hsum_nonpos :
      ∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) ∧
            m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
        (2 - ((m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card : ℝ)) * w m ≤ 0 := by
    refine Finset.sum_nonpos fun m hm ↦ ?_
    rcases Finset.mem_filter.mp hm with ⟨hmI, hne_pronic, hne_sq⟩
    have h2 : 2 ≤ (m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card :=
      two_le_card_divisors_le_sqrt_succ_of_not_andricaAt hnot hmI hne_pronic hne_sq
    have hcoeff :
        2 - ((m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card : ℝ) ≤ 0 := by
      have h2' : (2 : ℝ) ≤ (m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card := by
        exact_mod_cast h2
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (hw m)
  linarith

end Andrica
