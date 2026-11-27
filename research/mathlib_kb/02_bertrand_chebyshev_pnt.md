# 02 — Bertrand's Postulate, Chebyshev Functions, and Weak PNT

## 1. Bertrand's Postulate (`Mathlib.NumberTheory.Bertrand`)

- **`Nat.exists_prime_lt_and_le_two_mul`** (alias `Nat.bertrand`):
  ```lean
  theorem Nat.exists_prime_lt_and_le_two_mul (n : ℕ) (hn0 : n ≠ 0) :
      ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n
  ```
  *Immediate consequence for Andrica*: Applying this to `n = p_k` (with `p_k ≥ 2 ≠ 0`) and `Nat.nth_add_one_le_iff` gives $p_{k+1} < 2 p_k$ (strict since $2 p_k$ is composite for $p_k \ge 2$), hence $\sqrt{p_{k+1}} - \sqrt{p_k} < (\sqrt{2} - 1)\sqrt{p_k}$ unconditionally for all $k$.
- **`Nat.exists_prime_lt_and_le_two_mul_succ`** *(Tochiori Prime Ladder Induction Pattern)*:
  ```lean
  theorem Nat.exists_prime_lt_and_le_two_mul_succ {n} (q) {p : ℕ} (prime_p : Nat.Prime p)
      (covering : p ≤ 2 * q) (H : n < q → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n) (hn : n < p) :
      ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n
  ```
  *Architectural blueprint*: `Bertrand.lean` lines 235–241 uses `run_tac` over a descending list of primes `[317, 163, 83, 43, 23, 13, 7, 5, 3, 2]` to discharge all $n < 512$ without enumerating intermediate composites. An analogous **Andrica Sparse Prime Ladder** (`p_prev < p_next` with `(p_next - p_prev - 1)^2 < 4 * p_prev`) certifies Andrica for every prime in `[2, B)` using only $\sim \sqrt{B}$ primes!

## 2. Chebyshev Functions `ψ` and `θ` (`Mathlib.NumberTheory.Chebyshev`)

With `open scoped Chebyshev`:
- `Chebyshev.psi (x : ℝ) : ℝ` (`ψ x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n`)
- `Chebyshev.theta (x : ℝ) : ℝ` (`θ x = ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p`)

### Explicit Elementary Inequalities
- `Chebyshev.theta_le_log4_mul_x {x : ℝ} (hx : 0 ≤ x) : θ x ≤ log 4 * x`
- `Chebyshev.psi_sub_theta_le {x : ℝ} (hx : 1 ≤ x) : ψ x - θ x ≤ 2 * √x * log x`
- `Chebyshev.theta_ge (n : ℕ) : n * log 2 - log (n + 1) - 2 * √n * log n ≤ θ n`
- `Chebyshev.psi_sub_theta_le_mul_sqrt : ∃ C, ∀ x, ψ x - θ x ≤ C * x.sqrt`
- `Chebyshev.isBigO_psi_sub_theta_sqrt : IsBigO atTop (ψ - θ) Real.sqrt`
- `Chebyshev.pi_ge (n : ℕ) : (n * log 2 - log (n + 1)) / log n ≤ π n`
- `Chebyshev.pi_le_log4_mul_div {x : ℝ} (hx : 1 < x) : π ⌊x⌋₊ ≤ log 4 * x / log √x + √x`

### Short-Interval Prime Criterion (`Mathlib.NumberTheory.LSeries.WeakPNT`)
- **`Chebyshev.exists_prime_of_theta_lt`**:
  ```lean
  theorem Chebyshev.exists_prime_of_theta_lt {a b : ℝ} (hab : θ a < θ b) :
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc a b
  ```
  *Bridge to Conditional Andrica*: Any explicit bound $|\theta(y) - y| \le E(y)$ where $E(p_n) + E((\sqrt{p_n}+1)^2 - \delta) < \sqrt{p_n}$ immediately implies `θ p_n < θ (p_n + 2√p_n)` and hence Andrica at `n` via `exists_prime_of_theta_lt`!

## 3. Weak Prime Number Theorem & Asymptotic Prime Gaps (`Mathlib.NumberTheory.LSeries.WeakPNT`)

Mathlib v4.36.0 includes the full Wiener–Ikehara PNT and prime-gap corollaries!

- `Chebyshev.tendsto_psi_div_atTop : Tendsto (fun x ↦ ψ x / x) atTop (𝓝 1)`
- `Chebyshev.tendsto_theta_div_atTop : Tendsto (fun x ↦ θ x / x) atTop (𝓝 1)`
- **`Nat.isEquivalent_primeCounting`**:
  ```lean
  theorem Nat.isEquivalent_primeCounting :
      (fun x : ℝ ↦ (primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x ↦ x / Real.log x
  ```
- **`Nat.eventually_exists_prime_mem_Ioc`** *(Arbitrarily small relative prime gaps)*:
  ```lean
  theorem Nat.eventually_exists_prime_mem_Ioc {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc x ((1 + ε) * x)
  ```
- **`Nat.isEquivalent_nth_prime_succ`** *(Consecutive primes are asymptotic)*:
  ```lean
  theorem Nat.isEquivalent_nth_prime_succ :
      (fun n ↦ (Nat.nth Nat.Prime (n + 1) : ℝ)) ~[atTop] fun n ↦ (Nat.nth Nat.Prime n : ℝ)
  ```
  *High-value consequences for our Andrica tracks*:
  1. Relative root-gap tends to zero: $(\sqrt{p_{n+1}} - \sqrt{p_n}) / \sqrt{p_n} \to 0$.
  2. Telescoping sum + `Nat.isEquivalent_primeCounting` proves the **Cesàro / Average Andrica Theorem** ($\frac{1}{N}\sum_{k < N} (\sqrt{p_{k+1}} - \sqrt{p_k}) \to 0$) and **Natural Density 1 Andrica Theorem** (the proportion of $k < N$ satisfying $\sqrt{p_{k+1}} - \sqrt{p_k} < 1$ — indeed $< \varepsilon$ for any $\varepsilon > 0$ — converges to $1$ as $N \to \infty$, with at most $\sqrt{p_N}$ exceptions up to $N$).
