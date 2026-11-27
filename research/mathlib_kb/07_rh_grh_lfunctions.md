# 07 — `lsernau/grh-lean` Signatures, Dirichlet $L$-Functions, Schoenfeld & Dyadic Shells

Verified against `.lake/packages/mathlib/Mathlib` (`v4.36.0`) and `lsernau/grh-lean` (`2026-11-25`, compact ~76k-line formalization of Levent Alpöge's Nov 2026 RH & Dirichlet GRH proof under standard axioms `[propext, Classical.choice, Quot.sound]`).

## 1. Headline Theorem Signatures in `lsernau/grh-lean`

1. `theorem riemannHypothesis : RiemannHypothesis`
2. `theorem riemannZeta_eq_zero_re : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2`
3. `theorem LFunction_ne_zero_of_half_lt_re : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0`
4. `theorem LFunction_eq_zero_re : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2`
5. `theorem LFunction_eq_zero_re_of_isPrimitive : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2`

## 2. Local Mathlib v4.36.0 `LSeries` & Functional Equation Declarations (`T14`)

- `Mathlib.NumberTheory.LSeries.RiemannZeta`:
  - `RiemannHypothesis : Prop := ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2`
  - `riemannZeta_zero : riemannZeta 0 = -1 / 2`
  - `riemannZeta_neg_two_mul_nat_add_one (n : ℕ) : riemannZeta (-2 * (n + 1)) = 0`
  - `riemannZeta_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) : riemannZeta (1 - s) = 2 * (2 * π) ^ (-s) * Gamma s * cos (π * s / 2) * riemannZeta s`
- `Mathlib.NumberTheory.LSeries.DirichletContinuation`:
  - `DirichletCharacter.LFunction (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ`
  - `DirichletCharacter.LFunction_modOne_eq {χ : DirichletCharacter ℂ 1} : LFunction χ = riemannZeta` (`@[simp]`)
- `Mathlib.NumberTheory.LSeries.Nonvanishing`:
  - `_root_.riemannZeta_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hs : 1 ≤ s.re) : riemannZeta s ≠ 0`
  - `DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ : DirichletCharacter ℂ N) ⦃s : ℂ⦄ (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) : LFunction χ s ≠ 0` *(note explicit `χ` argument)*
- `Mathlib.Analysis.SpecialFunctions.Gamma.Beta` & `Trigonometric.Complex`:
  - `Complex.Gamma_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gamma s ≠ 0`
  - `Complex.cos_eq_zero_iff {θ : ℂ} : Complex.cos θ = 0 ↔ ∃ k : ℤ, θ = (2 * k + 1) * π / 2`
  - `Complex.cpow_eq_zero_iff (x z : ℂ) : x ^ z = 0 ↔ x = 0 ∧ z ≠ 0`

### Key Analytic Trick for `s.re ≤ 0` (`riemannHypothesis_of_dirichletGRH`)
When `s.re ≤ 0` and `riemannZeta s = 0`:
- First rule out `s = 0` via `riemannZeta_zero` (`-1 / 2 ≠ 0`).
- Apply `riemannZeta_one_sub` at **`t = 1 - s`** (NOT at `s`!): since `1 ≤ t.re`, we automatically have `∀ n : ℕ, t ≠ -n` (comparing real parts) and `t ≠ 1` (since `s ≠ 0`), plus `1 - t = s`!
- In `riemannZeta (1 - t) = 2 * (2 * π) ^ (-t) * Complex.Gamma t * Complex.cos (π * t / 2) * riemannZeta t`:
  - `(2 * π : ℂ) ^ (-t) ≠ 0` (since `(2 * π : ℂ) ≠ 0` via `Real.pi_pos`),
  - `Complex.Gamma t ≠ 0` (`Complex.Gamma_ne_zero_of_re_pos` since `0 < 1 ≤ t.re`),
  - `riemannZeta t ≠ 0` (`_root_.riemannZeta_ne_zero_of_one_le_re` since `1 ≤ t.re`).
- Hence `Complex.cos (π * (1 - s) / 2) = 0`. By `Complex.cos_eq_zero_iff`, `1 - s = 2 * k + 1`, so `s = -2 * k` with `1 ≤ k` (as `s.re ≤ 0` and `s ≠ 0`), giving `n = (k - 1).toNat` with `s = -2 * (n + 1)`.

## 3. Elementary `log` & `π` Bounds for Schoenfeld's RH `θ(x)` Bridge (`T15`)

- `Mathlib.Analysis.Real.Pi.Bounds`: `Real.pi_gt_three : 3 < Real.pi` (hence `1 / (8 * Real.pi) < 1 / 24`).
- `Mathlib.Analysis.SpecialFunctions.Log.Basic`: `Real.log_le_sub_one_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1`.
- **2-line `(log p)^2 < 16 * √p` trick**: For `p ≥ 100000`, set `q4 = Real.sqrt (Real.sqrt p) > 0`. Since `p = q4 ^ 4`, `Real.log p = 4 * Real.log q4 < 4 * q4`, so `(Real.log p) ^ 2 < 16 * q4 ^ 2 = 16 * Real.sqrt p`.
- Setting `L = (1 / 4) * (Real.log p) ^ 2` and `y = (Real.sqrt p + L) ^ 2`:
  - `L < 4 * Real.sqrt p` and `316 < Real.sqrt p` imply `Real.sqrt y = Real.sqrt p + L < 5 * Real.sqrt p < p`, hence `y < p ^ 2`, so `Real.log y < 2 * Real.log p` and `(Real.log y) ^ 2 < 4 * (Real.log p) ^ 2` without any calculus!
  - Then `E(p) + E(y) < (5 / 24) * √p * (log p)^2 + (1 / 24) * (log p)^4 < (1 / 2) * √p * (log p)^2 + (1 / 16) * (log p)^4 = y - p`, so `Chebyshev.exists_prime_of_theta_lt` yields a prime `q ∈ Set.Ioc p y`, proving `andricaDiff n ≤ (1 / 4) * (Real.log p) ^ 2`.

## 4. `Nat.log` Dyadic Shell Decomposition (`T16`, `Mathlib.Data.Nat.Log`)

- `Nat.pow_log_le_self (b : ℕ) {x : ℕ} (hx : x ≠ 0) : b ^ Nat.log b x ≤ x`
- `Nat.log_lt_iff_lt_pow {b : ℕ} (hb : 1 < b) {x y : ℕ} (hy : y ≠ 0) : Nat.log b y < x ↔ y < b ^ x`
- `Nat.le_log_of_pow_le {b x y : ℕ} (hb : 1 < b) (h : b ^ x ≤ y) : x ≤ Nat.log b y`
- For `100000 ≤ nthPrime k < nthPrime N`, setting `j = Nat.log 2 (nthPrime k / 100000)` and `L = Nat.log 2 (nthPrime N / 100000)` places `k` in shell `j ∈ Finset.range (L + 1)` with `100000 * 2 ^ j ≤ nthPrime k < 2 * (100000 * 2 ^ j)` and `2 ^ (L + 1) ≤ 2 * nthPrime N`.
