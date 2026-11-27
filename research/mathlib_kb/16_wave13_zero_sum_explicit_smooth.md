# Wave 13 Mathlib & Codebase Reference — Critical-Line Zero Sums, Explicit Cramér `10^{12}` Bound & `Ω ≥ 3` Smooth Anatomy

## 1. Exact Critical-Line Zero-Sum Formula & `PairCorrelationGapBridge` (`T50`)
- From `Andrica/SmoothedPerron.lean` (`psiOne_sub_half_sq_eq_smoothedPerron_vertical_two`) and `Andrica/SecondDiffKernel.lean` (`secondDiffPsiOne_mainTerm_eq`), for `x ≥ 1` and `h > 0`:
  `((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) * secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)`.
- Using `exists_quarterLine_zero_factorization_of_rh` (`Andrica/QuarterLineExplicit.lean`) at `T = x ^ (4 : ℕ)` (`x ≥ 100000`, so `T ≥ 2`) and `rect_shift_logDeriv_quarter_of_factorization` (`Andrica/QuarterLineResidue.lean`), split `ℝ` into `[-T', T']` (`T' ∈ [x^4, x^4 + 1]`) and `(Set.Icc (-T') T')ᶜ`:
  * Every `ρ ∈ L' := L.filter (fun ρ ↦ |ρ.im| < T')` satisfies `entireL (1 : DirichletCharacter ℂ 1) ρ = 0` (since `entireL 1 ρ = G ρ * (L.map (ρ - ·)).prod = 0` via `List.prod_eq_zero`!), `ρ.re = 1 / 2`, and `|ρ.im| < T' ≤ x ^ 4 + 1`.
  * On `Re s = 1 / 4`, follow `pieceB_char_quarter_line_bound` in `Andrica/CharSecondDiffBounds.lean` (`M = x / h`):
    - On `[-M, M]`: `‖secondDiffKernel x h (1/4 + y * I)‖ ≤ h ^ 2 * x ^ (-3 / 4 : ℝ)` (`norm_secondDiffKernel_le_min`) and `‖logDeriv (entireL 1) (1/4 + y * I)‖ ≤ C₁ * Real.log (5 + |y|) ≤ C₁ * 2 * Real.log x`, giving `O(h * x ^ (1 / 4 : ℝ) * Real.log x)`.
    - On `|y| > M`: `‖secondDiffKernel x h (1/4 + y * I)‖ ≤ 4 * (x + 2 * h) ^ (5 / 4 : ℝ) / y ^ 2 ≤ 16 * x ^ (5 / 4 : ℝ) / y ^ 2` and `Real.log (5 + |y|) ≤ 4 * |y| ^ (1 / 4 : ℝ)` (`|y| ≥ M = x / h ≥ 4`), so `∫_{|y| > M} |y| ^ (-7 / 4 : ℝ) dy = (8 / 3) * M ^ (-3 / 4 : ℝ) = (8 / 3) * (h / x) ^ (3 / 4 : ℝ)`, giving `O(h ^ (3 / 4 : ℝ) * Real.sqrt x)`!
  * Horizontal caps `±T'` and `Re s = 2` tail `|t| > T'` are `O(1) ≤ C * h * x ^ (1 / 4 : ℝ) * Real.log x` (just as in `pieceC_char_horiz_tail_bound` of `Andrica/CharSecondDiffBounds.lean`).

## 2. Explicit-Constant `O(log p_n)` Bound (`10 ^ 12`, Zero `∃ C`, `T51`)
- Concrete numerical bounds for `QuarterLineExplicit.lean` (`C₀`, `C₁`) using only `Real.log_le_sub_one_of_pos` and `Real.log_two_lt_d9` (zero `native_decide`):
  * `1 / 31 ≤ Real.log (31 / 30)` because `Real.log (30 / 31) ≤ 30 / 31 - 1 = -1 / 31` (`Real.log_le_sub_one_of_pos`) and `Real.log (30 / 31) = -Real.log (31 / 30)` (`Real.log_div`, `Real.log_inv`). Hence `5 / Real.log (31 / 30) ≤ 155`!
  * `Real.log 64 = 6 * Real.log 2 < 6 * 0.7 = 4.2` (`Real.log_two_lt_d9`).
  * `K_BC = 4 * (29/16 + 7/4) / (29/16 - 7/4)^2 = 3648`.
  * `C₁' ≤ 3648 * (5 + 155 * 4.2) = 2393088 ≤ 2400000`, and `C₁ = C₁' + 4 * C₀ + 4 * C₀^2 ≤ 2393088 + 620 + 96100 = 2489808 ≤ 2500000` (`2.5 × 10^6`).
- Adapting `Andrica/CharSecondDiffBounds.lean` (`B = 140 * C₀ + 20090 * C₁`) to `secondDiffPsiOne x h - h ^ 2` gives `B ≤ 140 * 155 + 20090 * 2500000 = 50225021700 ≤ 6 * (10 : ℝ) ^ (10 : ℕ)`.
- **Bertrand Direct Case Split (`le_or_gt h (p / 4)`)**:
  For `1000000 ≤ nthPrime n`, set `p = (nthPrime n : ℝ)` and `h = K * Real.sqrt p * Real.log p` where `K = 6 * (10 : ℝ) ^ (10 : ℕ) + 37`:
  * If `h ≤ p / 4`: unsmoothing `secondDiffPsiOne p h` (`secondDiffPsiOne_le_mul_psi_sub` + `psi_sub_theta_le_explicit` + `Chebyshev.exists_prime_of_theta_lt`) gives `(primeGap n : ℝ) ≤ 2 * h ≤ 4 * K * Real.sqrt p * Real.log p`.
  * If `p / 4 < h`: by Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`, `primeGap n ≤ nthPrime n`), `(primeGap n : ℝ) ≤ p < 4 * h = 4 * K * Real.sqrt p * Real.log p`!
  * Since `4 * K < 2.5 * 10 ^ 11 ≤ (10 : ℝ) ^ (12 : ℕ)`, `(primeGap n : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * Real.sqrt p * Real.log p` for **all** `nthPrime n ≥ 1,000,000`, and combining with `andricaAt_of_nthPrime_lt_1000000` (`Andrica/Verified.lean`) gives `andricaDiff n ≤ max 1 ((10 : ℝ) ^ (12 : ℕ) * Real.log (nthPrime n : ℝ))` for **all `n : ℕ`**!

## 3. Three-Prime-Factor (`3 ≤ m.primeFactorsList.length`) Smooth Anatomy & Cube-Root `minFac` (`T52`)
- Import `Mathlib.Data.Nat.Factors`.
- Key lemmas:
  * `Nat.prod_primeFactorsList (hm0 : m ≠ 0) : m.primeFactorsList.prod = m`.
  * `Nat.prime_of_mem_primeFactorsList : p ∈ m.primeFactorsList → p.Prime`.
  * For any `p ∈ m.primeFactorsList` (`m ≠ 0`), `p ∣ m` via `Nat.prod_primeFactorsList hm0 ▸ List.dvd_prod hp`.
  * For any `m ∈ andricaSmoothSet n` (`s := Nat.sqrt (nthPrime n)`, `s ^ 2 ≤ nthPrime n < m`, `m ≠ 0`):
    Every `q ∈ m.primeFactorsList` satisfies `q ≤ s + 1`!
    Case-split on `hL : m.primeFactorsList`:
    - `[]`: `m = 1`, contradicting `2 ≤ nthPrime n < m`.
    - `[q]`: `m = q ≤ s + 1 ≤ nthPrime n < m` (`sqrt_succ_le_nthPrime`), contradiction!
    - `[q₁, q₂]`: `m = q₁ * q₂` with `q₁, q₂ ≤ s + 1` and `s ^ 2 < q₁ * q₂`.
      * If `q₁ ≤ s - 1` or `q₂ ≤ s - 1`: `q₁ * q₂ ≤ (s - 1) * (s + 1) = s ^ 2 - 1 < s ^ 2 < m` (`1 ≤ s`), contradiction!
      * If `q₁ = s` and `q₂ = s`: `m = s ^ 2 ≤ nthPrime n < m`, contradiction!
      * Hence `{q₁, q₂} ⊆ {s, s + 1}` with at least one equal to `s + 1`, so `m = s * (s + 1)` or `m = (s + 1) ^ 2`!
  * Cube-root `minFac`: if `3 ≤ m.primeFactorsList.length`, write `m.primeFactorsList = q₁ :: q₂ :: q₃ :: rest`. Each `q_i` is prime (`2 ≤ q_i`) and divides `m`, so `m.minFac ≤ q_i` (`Nat.minFac_le_of_dvd q_i.two_le hdvd`), and `1 ≤ rest.prod` (`List.one_le_prod_of_one_le`), giving `m.minFac ^ 3 ≤ q₁ * q₂ * q₃ * rest.prod = m ≤ counterexampleUpper n`!
