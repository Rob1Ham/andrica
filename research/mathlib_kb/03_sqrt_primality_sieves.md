# 03 — Real Square Roots, Primality Certificates, and Sieves

## 1. Real Square Roots (`Mathlib.Analysis.Real.Sqrt`)

> **Important**: `Mathlib.Data.Real.Sqrt` is deprecated since `2026-05-28`. Always `import Mathlib.Analysis.Real.Sqrt`.

Notation: `√x` (`Real.sqrt x`). Both `positivity` and `grind` (`grind_pattern sq_sqrt' => √x`) have built-in support for `√x`.

### Exact v4.36.0 Signatures
- `Real.sqrt_nonneg (x : ℝ) : 0 ≤ √x` (`@[simp]`)
- `Real.sqrt_pos {x : ℝ} : 0 < √x ↔ 0 < x` (`@[simp]`, `positivity` extension)
- `Real.sq_sqrt {x : ℝ} (h : 0 ≤ x) : √x ^ 2 = x` (`@[simp]`)
- `Real.sq_sqrt' {x : ℝ} : √x ^ 2 = max x 0` (`grind` pattern)
- `Real.sqrt_sq {x : ℝ} (h : 0 ≤ x) : √(x ^ 2) = x` (`@[simp]`)
- `Real.mul_self_sqrt {x : ℝ} (h : 0 ≤ x) : √x * √x = x` (`@[simp]`)
- `Real.sqrt_le_sqrt {x y : ℝ} (h : x ≤ y) : √x ≤ √y` (`@[bound]`)
- `Real.sqrt_lt_sqrt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : √x < √y` (`@[gcongr, bound]`)
- `Real.sqrt_le_sqrt_iff {x y : ℝ} (hy : 0 ≤ y) : √x ≤ √y ↔ x ≤ y` (`@[simp]`)
- `Real.sqrt_lt_sqrt_iff {x y : ℝ} (hx : 0 ≤ x) : √x < √y ↔ x < y` (`@[simp]`)
- `Real.sqrt_le_left {x y : ℝ} (hy : 0 ≤ y) : √x ≤ y ↔ x ≤ y ^ 2`
- `Real.sqrt_le_iff {x y : ℝ} : √x ≤ y ↔ 0 ≤ y ∧ x ≤ y ^ 2`
- `Real.sqrt_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √x < y ↔ x < y ^ 2`
- `Real.sqrt_lt' {x y : ℝ} (hy : 0 < y) : √x < y ↔ x < y ^ 2`
- `Real.le_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≤ √y ↔ x ^ 2 ≤ y`
- `Real.le_sqrt' {x y : ℝ} (hx : 0 < x) : x ≤ √y ↔ x ^ 2 ≤ y`
- `Real.tendsto_sqrt_atTop : Tendsto (√·) atTop atTop`

### Key Algebraic Bridge for Andrica
For primes $p < q$:
1. **Conjugate identity**:
   $$(\sqrt{q} - \sqrt{p})(\sqrt{q} + \sqrt{p}) = q - p \implies \sqrt{q} - \sqrt{p} = \frac{q - p}{\sqrt{q} + \sqrt{p}} < \frac{q - p}{2\sqrt{p}}.$$
2. **Exact `ℕ` polynomial equivalence** (zero irrational arithmetic needed for finite checks!):
   $$\sqrt{q} - \sqrt{p} < 1 \iff \sqrt{q} < \sqrt{p} + 1 \iff q < p + 2\sqrt{p} + 1 \iff (q - p - 1)^2 < 4p.$$

## 2. Primality Verification (`NormNum.Prime` vs `LucasPrimality`)

- **Below $2^{25} \approx 3.35 \times 10^7$**: `import Mathlib.Tactic.NormNum.Prime` discharges `Nat.Prime N` in the kernel via `by norm_num` (status `proved` in `Audit.lean`).
- **Above $2^{25}$**: `norm_num` creates deep `MinFacHelper` proof terms that risk kernel stack overflow. Use Pratt certificates built on `Mathlib.NumberTheory.LucasPrimality`:
  ```lean
  theorem lucas_primality (p : ℕ) (a : ZMod p) (ha : a ^ (p - 1) = 1)
      (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) ≠ 1) : p.Prime
  ```
- **Low-trust exploration**: `decide` / `native_decide` is strictly quarantined to `Andrica.LowTrust.*` by `research/Audit.lean`.

## 3. Sieves & Zeta Zeros (`SelbergSieve`, `ZetaZeros`)

- `Mathlib.NumberTheory.SelbergSieve` (exact v4.36 `BoundingSieve` names):
  - `BoundingSieve`, `SelbergSieve`
  - `BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius`
  - `BoundingSieve.upperMoebius_lambdaSquared`
  - `BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq`
  - Note: `SelbergSieve.lean` ends after diagonalizing the $\Lambda^2$ quadratic form; for explicit short-interval prime upper bounds, either instantiate `BoundingSieve` with concrete weights `w` or combine `Nat.primeCounting_add_le` (`π (k + n) ≤ π k + φ a * (n / a + 1)`) with primorial `a`.
- `Mathlib.NumberTheory.LSeries.ZetaZeros`:
  - `riemannZetaZeros : Set ℂ := riemannZeta ⁻¹' {0}`
  - `isClosed_riemannZetaZeros`, `isDiscrete_riemannZetaZeros`, `IsCompact.inter_riemannZetaZeros_finite`
  - Useful if formulating explicit RH / zero-free region hypotheses in Track D (`∀ ρ ∈ riemannZetaZeros, 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2`).
