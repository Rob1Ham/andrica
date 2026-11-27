# 09 — Perron Contour Shift, `ψ ↔ θ` Explicit Bridges & Recursive Pratt Trees (`Wave 6`)

## 1. Anti-Duplication Reconnaissance Summary (Online + `external/grh-lean` + Mathlib v4.36)

- **Pratt Certificates (`Mathlib.NumberTheory.LucasPrimality`)**:
  - `LucasPrimality.lean` lines 21–23 explicitly list as open **TODOs**: *"Write a tactic that uses this theorem to generate Pratt primality certificates"* and *"Integrate Pratt primality certificates into the `norm_num` primality verifier"*.
  - External `leanprover/hex-ecpp-theory` implements ECPP (elliptic curve Hasse bounds), not Lucas–Pratt trees. Our `PrattTree` + `pratt_prime` tactic (`Andrica/PrattTree.lean`) solves this open Mathlib gap directly with zero external dependencies and zero `native_decide`.
- **Perron Contour & Explicit Bridges (`PrimeNumberTheoremAnd` & `external/grh-lean`)**:
  - `PrimeNumberTheoremAnd` (`MediumPNT`) develops Perron rectangles for unconditional PNT near `Re s = 1`; `external/grh-lean` (`PolarLandau.lean`, `PrimeError.lean`, `v4.35`) uses Mellin–Laplace `IsPolar` transforms rather than Perron contour shifts for `Chebyshev.theta`. Neither formalizes Schoenfeld `(1/(8π))`, Cramér `(22/25)`, or GRH Perron shift + `ψ → θ` bridges to Andrica.

## 2. Mathlib v4.36.0 Lemmas for Perron Contour Shift (`T22`)

- `Mathlib.Analysis.Complex.CauchyIntegral`:
  - `Complex.integral_boundary_rect_eq_zero_of_differentiableOn (f : ℂ → E) (z w : ℂ) (H : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : (∫ x in z.re..w.re, f (x + z.im * I)) - (∫ x in z.re..w.re, f (x + w.im * I)) + I • (∫ y in z.im..w.im, f (re w + y * I)) - I • (∫ y in z.im..w.im, f (re z + y * I)) = 0`
  - Note: for `σ₁ ≤ σ₂` and `-T ≤ T` (`0 ≤ T`), `Set.uIcc_of_le` simplifies `[[σ₁, σ₂]] = Set.Icc σ₁ σ₂` and `[[-T, T]] = Set.Icc (-T) T`. And `p ∈ S ×ℂ T ↔ p.re ∈ S ∧ p.im ∈ T` (`Complex.mem_reProdIm`).
- `Mathlib.NumberTheory.LSeries.Dirichlet` & `SumCoeff`:
  - `DirichletCharacter.LSeries_twist_vonMangoldt_eq {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) : LSeries (↗χ * ↗Λ) s = -deriv (LSeries ↗χ) s / LSeries ↗χ s`
  - `DirichletCharacter.LFunction_eq_LSeries χ hs` and `DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs`
  - `DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1`
  - `LSeries_eq_mul_integral_of_nonneg (f : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re) (hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) (hf : ∀ n, 0 ≤ f n)`
- Complex power differentiability (`Mathlib.Analysis.SpecialFunctions.Pow.Deriv`):
  - `DifferentiableAt.const_cpow` (for `(x : ℂ) ≠ 0`, `fun s : ℂ ↦ (x : ℂ) ^ s` is differentiable everywhere on `ℂ` via `differentiableAt_id.const_cpow (Or.inl hx_ne)`!).

## 3. Mathlib v4.36.0 Lemmas for `ψ ↔ θ` Explicit Bridges (`T23`)

- `Mathlib.NumberTheory.Chebyshev`:
  - `Chebyshev.theta_le_psi (x : ℝ) : Chebyshev.theta x ≤ Chebyshev.psi x`
  - `Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x : ℝ) : ψ x - θ x ≤ ψ (x ^ (2 : ℝ)⁻¹) + ψ (x ^ (3 : ℝ)⁻¹) + ψ (x ^ (5 : ℝ)⁻¹)`
  - `Chebyshev.psi_le_const_mul_self {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ (Real.log 4 + 4) * x`
  - `Chebyshev.theta_eq_zero_of_le_one` & `Chebyshev.psi_eq_zero_of_le_one` (for `x ≤ 1`).
  - Hence `0 ≤ ψ x - θ x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x` for **all** `x : ℝ`!
- Numerical log bounds (`Mathlib.Analysis.SpecialFunctions.Log.Basic`):
  - `Real.log_two_gt_d9 : 0.6931471803 < Real.log 2`
  - `Real.log_le_sub_one_of_pos` (`Real.log 2 ≤ 1`, so `Real.log 4 = 2 * Real.log 2 ≤ 2`, hence `3 * (Real.log 4 + 4) ≤ 18`).

## 4. Recursive Pratt Certificate Trees & `pratt_prime` Tactic (`T24`)

- Mutual inductive `PrattTree` / `PrattBranches` proves structural soundness `PrattTree.prime` via `lucas_primality`.
- Tactic combinators `prime_of_pratt_factors` + `allPrimeDivisorsChecked_mul_pow` + `allPrimeDivisorsChecked_one` allow `elab "pratt_prime" : tactic` to factor `p - 1` in `MetaM`, find primitive root `w`, and recursively discharge `Nat.Prime q_i` down to `q_i < 1000` (`norm_num1`), certifying arbitrary multi-billion primes with **zero `native_decide`**.
