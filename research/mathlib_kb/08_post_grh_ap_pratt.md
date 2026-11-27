# 08 — Post-`grh-lean` Bridge, Analytic `entireL`, Primes in APs & Pierpont–Lucas Ladders

Verified against `.lake/packages/mathlib/Mathlib` (`v4.36.0`) and `external/grh-lean/grh-compact/src/` (`Statements.lean`, `Main.lean`, `New/Main.lean`).

## 1. `lsernau/grh-lean` v4.35 → Mathlib v4.36 Bridge (`T17`)

- Upstream `external/grh-lean/grh-compact/src/Statements.lean` defines 4 propositions (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`) and `Main.lean` derives all 5 headline theorems from `DirichletLNonvanishingRightOfHalf`.
- **v4.36 Gotcha**: `LFunction_one_sub_eq_zero` (used in `grh-lean` v4.35 `New/Main.lean:195`) does **not** exist in Mathlib v4.36.0.
- **v4.36 Proof Recipe (`DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine`)**:
  1. **Primitive case (`PrimitiveDirichletLZerosOnLine`)**: Given `hχ : χ.IsPrimitive`, `0 < s.re`, `s.re < 1`, `LFunction χ s = 0`:
     - `1 / 2 < s.re` contradicts `h N χ s _ (Or.inr hs1)`.
     - `s.re < 1 / 2`: `1 / 2 < (1 - s).re` and `1 - s ≠ 1` (since `s ≠ 0`), so `h N χ⁻¹ (1 - s) _ (Or.inr _) : LFunction χ⁻¹ (1 - s) ≠ 0`.
     - By `LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl _)` (`1 - s ≠ 0` since `s ≠ 1`), `completedLFunction χ⁻¹ (1 - s) ≠ 0`!
     - By `hχ.completedLFunction_one_sub (1 - s)` (`Mathlib.NumberTheory.LSeries.DirichletContinuation`):
       `completedLFunction χ (1 - (1 - s)) = N ^ ((1 - s) - 1 / 2) * rootNumber χ * completedLFunction χ⁻¹ (1 - s)`.
     - Every factor on the RHS is nonzero (`DirichletCharacter.rootNumber_ne_zero hχ` in `Mathlib.NumberTheory.LSeries.Nonvanishing`, `(N : ℂ) ^ _ ≠ 0` via `Complex.cpow_eq_zero_iff`), so `completedLFunction χ s ≠ 0`.
     - Also `gammaFactor χ s ≠ 0` (`Even.gammaFactor_def` / `Odd.gammaFactor_def` + `Complex.Gammaℝ_ne_zero_of_re_pos`), so `LFunction χ s = completedLFunction χ s / gammaFactor χ s ≠ 0`, contradiction!
  2. **General level `N` via `primitiveCharacter`**:
     - `haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩`
     - `rw [← χ.changeLevel_primitiveCharacter, DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hs1)]`
     - Each Euler factor `1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)` (`p ∈ N.primeFactors`) is nonzero for `0 < s.re` because `‖χ.primitiveCharacter p‖ ≤ 1` (zero on non-units via `MulChar.map_nonunit`; root of unity on units `(ZMod M)ˣ` via `pow_card_eq_one` + `Complex.norm_eq_one_of_pow_eq_one`) and `‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) < 1` (`Complex.norm_cpow_eq_rpow_re_of_pos`, `Real.rpow_lt_one_of_one_lt_of_neg`).
  3. **Zeta case (`RiemannZetaZerosOnLine` / `RiemannHypothesis`)**:
     - For `s.re ≤ 0`, Mathlib v4.36 ALREADY has `_root_.riemannZeta_eq_zero_iff_of_re_nonpos` in `Mathlib.NumberTheory.LSeries.Nonvanishing`!
     - For `1 ≤ s.re`, `_root_.riemannZeta_ne_zero_of_one_le_re`.
     - For `0 < s.re < 1`, apply `DirichletLZerosOnLine` at `N = 1, χ = 1` (`DirichletCharacter.LFunction_modOne_eq`).

## 2. Complex-Analytic `entireL`, `logDeriv` & Critical-Line Modulus (`T18`)

- `DirichletCharacter.LFunctionTrivChar₁ N : ℂ → ℂ` (`Mathlib.NumberTheory.LSeries.DirichletContinuation`):
  - `differentiable_LFunctionTrivChar₁ N : Differentiable ℂ (LFunctionTrivChar₁ N)`
  - `LFunctionTrivChar₁_apply_one_ne_zero N : LFunctionTrivChar₁ N 1 ≠ 0`
  - For `s ≠ 1`, `LFunctionTrivChar₁ N s = (s - 1) * LFunction (1 : DirichletCharacter ℂ N) s` (`Function.update_of_ne`).
- `DirichletCharacter.differentiable_LFunction {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) : Differentiable ℂ (LFunction χ)`
- Analyticity on open sets (`Mathlib.Analysis.Complex.CauchyIntegral`, `FDeriv.Analytic`, `Analytic.Constructions`):
  - `(hf : Differentiable ℂ f) ↦ fun s _ ↦ hf.analyticAt s` gives `AnalyticOnNhd ℂ f U`.
  - `logDeriv f = deriv f / f` (`Mathlib.Analysis.Calculus.LogDeriv`, `logDeriv_apply`); combine `hf_an.deriv.div hf_an h_ne_zero`.
- Complex power modulus (`Mathlib.Analysis.SpecialFunctions.Pow.Real`):
  - `Complex.norm_cpow_eq_rpow_re_of_pos {x : ℝ} (hx : 0 < x) (y : ℂ) : ‖(x : ℂ) ^ y‖ = x ^ y.re`
  - Combine with `Real.sqrt_eq_rpow x : Real.sqrt x = x ^ (1 / 2 : ℝ)`.

## 3. Primes in Arithmetic Progressions (`T19`, `Mathlib.NumberTheory.LSeries.WeakPNT` & `PrimesInAP`)

- `Nat.infinite_setOfPred_prime_and_modEq {q a : ℕ} (hq : q ≠ 0) (h : a.Coprime q) : Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD q]}` (`PrimesInAP.lean:475`).
- `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q)` (`WeakPNT.lean:108`):
  `(∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD q], Real.log p) / x → (Nat.totient q : ℝ)⁻¹`.
- `Nat.tendsto_card_prime_modEq_mul_log_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q)` (`WeakPNT.lean:157`):
  `(#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} : ℝ) * Real.log x / x → (Nat.totient q : ℝ)⁻¹`.
- Connecting `#{p ∈ Finset.Ioc 0 m | P p}` to `Nat.count P (m + 1)`:
  Since `P 0` is false (`¬ Nat.Prime 0`), `Finset.filter P (Finset.Ioc 0 m) = Finset.filter P (Finset.range (m + 1))`, and `(Finset.filter P (Finset.range (m + 1))).card = Nat.count P (m + 1)` (`Nat.count_eq_card_filter_range`). At `m = Nat.nth P N`, `Nat.count P (Nat.nth P N + 1) = N + 1` (`Nat.count_nth_succ_of_infinite`).

## 4. Pierpont–Lucas Primality Certificates Above $2^{25}$ (`T21`, `Mathlib.NumberTheory.LucasPrimality`)

- `lucas_primality (p : ℕ) (a : ZMod p) (ha : a ^ (p - 1) = 1) (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) ≠ 1) : p.Prime`.
- For Pierpont numbers `p = 2 ^ a * 3 ^ b + 1` (`1 ≤ a`, `1 ≤ b`), `p - 1 = 2 ^ a * 3 ^ b`, so `hq.dvd_mul` + `hq.dvd_of_dvd_pow` reduces `q ∣ p - 1` (`q.Prime`) to `q = 2 ∨ q = 3`, requiring only 3 `norm_num1` modular-power checks in `ZMod p` even at $p > 10^{15}$!
