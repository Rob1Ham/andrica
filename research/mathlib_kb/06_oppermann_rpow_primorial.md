# 06 — `Nat.sqrt` (Oppermann), `Real.rpow` Thresholds, and `primorial` Wheel Sieves

Verified directly against `.lake/packages/mathlib/Mathlib` (v4.36.0) by `neon-mathlib-scout`.

## 1. `Nat.sqrt` & Oppermann's Conjecture (`Mathlib.Data.Nat.Sqrt`)

- `Nat.sqrt_le' (n : ℕ) : Nat.sqrt n ^ 2 ≤ n`
- `Nat.lt_succ_sqrt' (n : ℕ) : n < (Nat.sqrt n + 1) ^ 2`
- `Nat.le_sqrt' {m n : ℕ} : m ≤ Nat.sqrt n ↔ m ^ 2 ≤ n`
- `Nat.sqrt_lt' {m n : ℕ} : Nat.sqrt m < n ↔ m < n ^ 2`

### Critical Mathematical Guardrail for `T08` (`OppermannConjecture → AndricaConjecture`)
1. **Domain `2 ≤ m`**: At `m = 1`, `1^2 < p < 1 * 2` is empty! Always formulate Oppermann for `∀ m ≥ 2`:
   `∃ p, p.Prime ∧ m ^ 2 < p ∧ p < m * (m + 1)` and `∃ q, q.Prime ∧ m * (m + 1) < q ∧ q < (m + 1) ^ 2`.
   Handle `n = 0` (`p_0 = 2`) and `n = 1` (`p_1 = 3`) via `andricaAt_of_nthPrime_lt_100000`!
2. **Use Discrete `ℕ` Bounds, NEVER Continuous Real Relaxation**:
   In the second half-interval `m * (m + 1) < p_n < (m + 1)^2`, the continuous inequality `√((m+1)(m+2)) - √(m(m+1)) < 1` is **FALSE** (`(2m + 1)^2 > 4(m^2 + m)`).
   Instead, use integer integrality `m * (m + 1) + 1 ≤ p_n` and `q ≤ (m + 1) * (m + 2) - 1`:
   then `q - p_n - 1 ≤ 2 * m - 1`, so `(q - p_n - 1)^2 ≤ 4*m^2 - 4*m + 1 < 4*(m^2 + m + 1) ≤ 4 * p_n`, which feeds directly into `andricaAt_of_prime_ladder_step`!

## 2. `Real.rpow` Explicit Thresholds (`Mathlib.Analysis.SpecialFunctions.Pow.Real`)

- `Real.rpow_sub {x : ℝ} (hx : 0 < x) (y z : ℝ) : x ^ (y - z) = x ^ y / x ^ z`
- `Real.rpow_inv_lt_iff_of_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) : x ^ z⁻¹ < y ↔ x < y ^ z` *(note `_of_pos` suffix in v4.36!)*
- `Real.rpow_pos_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) : 0 < x ^ y`
- `Real.sqrt_eq_rpow (x : ℝ) : √x = x ^ (1 / (2 : ℝ))`
- `tendsto_rpow_atTop {y : ℝ} (hy : 0 < y) : Tendsto (fun x : ℝ => x ^ y) atTop atTop` *(root namespace!)*

*Explicit Power-Gap Threshold (`T10`)*: If `0 < C`, `0 ≤ θ < 1 / 2`, and `(C / 2) ^ ((1 / 2 - θ)⁻¹) < (p_n : ℝ)`, then `rpow_inv_lt_iff_of_pos` + `rpow_sub` immediately gives `C * p_n ^ θ < 2 * √p_n`.

## 3. Primorial Wheel Sieve & Totient (`Mathlib.NumberTheory.Primorial`, `Data.Nat.Totient`)

> **Namespace Gotcha**: `primorial`, `primorial_pos`, `primorial_ne_zero`, `primeFactors_primorial`, `primorial_le_four_pow` are in the **root** namespace (NOT `Nat.primorial`).

- `Nat.primeCounting_add_le {a k : ℕ} (h0 : a ≠ 0) (h1 : a ≤ k) (n : ℕ) : π (k + n) ≤ π k + Nat.totient a * (n / a + 1)`
- `Nat.totient_eq_div_primeFactors_mul (n : ℕ) : φ n = (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1)`
- `primeFactors_primorial (m : ℕ) : (primorial m).primeFactors = Nat.primesLE m`
- `primorial_eq_prod_primesLE (m : ℕ) : primorial m = ∏ p ∈ Nat.primesLE m, p`
