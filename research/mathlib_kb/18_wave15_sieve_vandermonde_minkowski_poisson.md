# Mathlib v4.36.0 Survey for Wave 15 — Vandermonde, Resultant, Minkowski, Sieve, Kummer & Poisson

## 1. Vandermonde, Resultant, Wronskian, Polynomial Roots & Minkowski

### 1.1 Vandermonde & Superfactorial Denominators (`Mathlib.LinearAlgebra.Vandermonde`)
- `Matrix.vandermonde (v : Fin n → R)` / `Matrix.projVandermonde (v w : Fin n → R)`
- `Matrix.det_vandermonde (v : Fin n → R) : det (vandermonde v) = ∏ i : Fin n, ∏ j ∈ Ioi i, (v j - v i)`
- `Matrix.det_projVandermonde (v w : Fin n → R) : (projVandermonde v w).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j * w i - v i * w j)`
- `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`
- `Matrix.det_vandermonde_id_eq_superFactorial (n : ℕ) : (vandermonde fun i : Fin (n + 1) ↦ (i : R)).det = n.superFactorial`
- `Matrix.superFactorial_dvd_vandermonde_det {n : ℕ} (v : Fin (n + 1) → ℤ) : ↑n.superFactorial ∣ (vandermonde v).det`

### 1.2 Resultant, Bézout Elimination & Wronskian (`Mathlib.RingTheory.Polynomial.Resultant.Basic`, `Wronskian`)
- `Polynomial.resultant (f g : R[X]) (m : ℕ := f.natDegree) (n : ℕ := g.natDegree) : R`
- `Polynomial.exists_mul_add_mul_eq_C_resultant` (explicit degree-bounded polynomial Bézout / Padé elimination)
- `Polynomial.resultant_eq_prod_roots_sub`, `Polynomial.isUnit_resultant_iff_isCoprime`
- `Polynomial.wronskian`, `Polynomial.degree_wronskian_lt_add`, `IsCoprime.wronskian_eq_zero_iff`
- `Polynomial.pow_rootMultiplicity_dvd`, `Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative` (`Mathlib.Algebra.Polynomial.FieldDivision`)

### 1.3 Minkowski Convex Body Theorem & Pigeonhole
- `Mathlib.MeasureTheory.Group.GeometryOfNumbers`:
  - `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`
  - `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure`
- `Mathlib.Algebra.Module.ZLattice.Basic`: `ZSpan.isAddFundamentalDomain'`, `ZSpan.volume_fundamentalDomain`
- `Mathlib.Data.Finset.Card`: `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`
- `Mathlib.NumberTheory.DiophantineApproximation.Basic`: `Real.exists_int_int_abs_mul_sub_le`, `Real.exists_pi_nat_abs_mul_sub_lt`

## 2. Sieve, Multiplicative Functions & Kummer Valuations

- `Mathlib.NumberTheory.SelbergSieve`: `BoundingSieve.IsUpperMoebius`, `siftedSum_le_sum_of_upperMoebius`, `selbergTerms`, `mainSum_lambdaSquared_eq_sum_mul_sum_sq`
- `Mathlib.NumberTheory.ArithmeticFunction.Moebius` & `Misc`:
  - `IsMultiplicative.prodPrimeFactors_one_sub`, `sum_eq_iff_sum_mul_moebius_eq`, `sum_eq_iff_sum_mul_moebius_eq_on`
  - `cardFactors` (`Ω`), `cardDistinctFactors` (`ω`), `sum_Ioc_mul_eq_sum_sum`
- `Mathlib.NumberTheory.AbelSummation`: `sum_mul_eq_sub_integral_mul₀`, `sum_mul_eq_sub_integral_mul₁`
- **v4.36.0 Deprecation Gotcha**: `padicValNat_choose` is deprecated (`2026-10-28`)! Always use `Nat.factorization_choose` (`Mathlib.Data.Nat.Choose.Factorization`) or `multiplicity_choose` / `sub_one_mul_multiplicity_choose_eq_sub_sum_digits` (`Mathlib.NumberTheory.Padics.PadicVal.Basic`).

## 3. Poisson Summation, Stirling, Digamma, Gauss Sums & Quadratic Reciprocity

- `Mathlib.Analysis.Fourier.PoissonSummation`: `Real.tsum_eq_tsum_fourier`, `SchwartzMap.tsum_eq_tsum_fourier`
- `Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`: `Complex.tsum_exp_neg_quadratic`, `Real.tsum_exp_neg_mul_int_sq`
- `Mathlib.Analysis.SpecialFunctions.Stirling`: `Stirling.le_log_factorial_stirling`, `Stirling.log_stirlingSeq_sdiff_le`
- `Mathlib.Analysis.SpecialFunctions.Gamma.Digamma` & `Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv`: `Complex.digamma`, `logDeriv_riemannZeta_one_sub`
- `Mathlib.NumberTheory.DirichletCharacter.Bounds`: `DirichletCharacter.norm_le_one`, `DirichletCharacter.unit_norm_eq_one`
- `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity` & `JacobiSymbol`: `legendreSym.quadratic_reciprocity'`, `jacobiSym.quadratic_reciprocity`
