# Wave 18 Mathlib & Vendor KB — Large Sieve, Brun–Titchmarsh, Digamma & Sharp Cramér

## 1. Apache-2.0 Vendored Primitives (`Andrica/Vendor/`, from `calr3/ternary-goldbach` commit `330a61c7`)

All 9 modules are adapted cleanly to Lean `v4.36.0` under `Andrica.Vendor` with zero `sorry`, zero `native_decide`, and full Apache-2.0 attribution in `Andrica/Vendor/NOTICE`:

- `Andrica.Vendor.ExpAdditive`:
  - `e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)`
  - `e_add`, `e_zero`, `norm_e`, `conj_e`
- `Andrica.Vendor.LargeSieveMV` (via `Shan`, `HilbertIdentity`, `HilbertReal`, `HilbertCsc`):
  - `Andrica.Vendor.LargeSieveMV.large_sieve_weighted` (Montgomery–Vaughan weighted large sieve `[MV73, (1.6)]`)
  - `Andrica.Vendor.LargeSieveMV.large_sieve_uniform` (`N + δ⁻¹` uniform large sieve on `Ioc M (M + N)`)
- `Andrica.Vendor.Montgomery`:
  - `Andrica.Vendor.ramanujan_coprime` (`∑_{a < q, (a,q)=1} e(an/q) = μ(q)`)
  - `Andrica.Vendor.montgomery_ineq` (`|S(α)|² ≤ φ(r) ∑_{b < r, (b,r)=1} |S(α + b/r)|²`)
- `Andrica.Vendor.SumMuSqPhi`:
  - `Andrica.Vendor.Prelim.log_le_sum_coprime` (`(φ(q)/q) log R ≤ ∑_{r ≤ R, sqfree, (r,q)=1} 1/φ(r)`)
- `Andrica.Vendor.Digamma`:
  - `Andrica.Vendor.Digamma.re_digamma_le` (`Re ψ(σ + it) ≤ log σ + ½ log(1 + t²/(σ - 1)²)`, `σ > 1`)
  - `Andrica.Vendor.Digamma.re_digamma_le'` (`Re ψ(x + iy) ≤ log(x + 1) + ½ log(1 + y²/x²)`, `x > 0`)

## 2. Short-Interval Brun–Titchmarsh (`Andrica/BrunTitchmarsh.lean`, `T76`)

- `Andrica.farey_separation`: `1 / Q^2 ≤ |(b₁/r₁ - b₂/r₂) - round (b₁/r₁ - b₂/r₂)|` for distinct reduced fractions with `r₁, r₂ ≤ Q`.
- `Andrica.card_primes_Ioc_gt_le_of_largeSieve`: `#{p ∈ (M, M + N] | p.Prime ∧ Q < p} ≤ (N + Q^2) / log Q` (`2 ≤ Q`).
- `Andrica.primeCounting_sub_le_brunTitchmarsh`: `π(M + N) - π(M) ≤ Q + (N + Q^2) / log Q`.
- `Andrica.primeCounting_sub_le_sqrt_add_two_div_log`: `π(M + N) - π(M) ≤ √N + 2N / log ⌊√N⌋` (`4 ≤ N`).
- `Andrica.theta_sub_le_brunTitchmarsh`: `θ(M + N) - θ(M) ≤ (Q + (N + Q^2) / log Q) * log (M + N)`.

## 3. Lorentzian–Digamma & Extended-Support CMS Core (`Andrica/SharpCramerCore.lean`, `T77`)

- `Andrica.sinc_sq_le_lorentzian`: `(Real.sin u / u)^2 ≤ 1 / (1 + u^2 / 3)` (`u ≠ 0`; optimal 1-Lorentzian Cramér constant `√3 ≈ 1.732 < 2`).
- `Andrica.min_le_two_div_one_add_sq`: `min A (B / t^2) ≤ 2 * A / (1 + t^2 / (B / A))`.
- `Andrica.re_digamma_half_le`: `Re ψ(σ/2 + (t/2)i) ≤ log(σ/2 + 1) + (1/2) log(1 + t^2 / σ^2)`.
- `Andrica.exists_prime_of_extended_fejer_and_outer_bound`: Extended-support CMS Fejér tent reduction subtracting outer-lobe prime sums (via Brun–Titchmarsh) to detect a prime in `(x, x + 2h]`.
- `Andrica.primeGap_le_nineteen_tenths_sqrt_mul_log`: Sub-`2` (`19/10 * √p_n * log p_n`) prime-gap bound from `(9/10) h^2` second-difference error bound.
