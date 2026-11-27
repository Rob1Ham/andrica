# 13 — Second-Difference Cesàro Kernel, RH-Only Zero Decomposition & Hyperbolic Binomial Identity (`Wave 10`)

Gate-0 verified across `17,985` primes in `research/scratch/wave10_endgame_explorer.py` (`0` errors).

## 1. Second-Difference Cesàro Kernel (`T39A`)

- **Definitions**:
  - `secondDiffPsiOne (x h : ℝ) : ℝ := psiOne (x + 2 * h) - 2 * psiOne (x + h) + psiOne x`
  - `secondDiffKernel (x h : ℝ) (s : ℂ) : ℂ := (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) / (s * (s + 1))`
- **3-Line Monotone Unsmoothing Proofs (`Andrica.SmoothedPerron`)**:
  - `secondDiffPsiOne_nonneg`: combine `psiOne_backward_diff_le_psi (x + h) hh` (`(psiOne (x + h) - psiOne x) / h ≤ Chebyshev.psi (x + h)`) and `psi_le_psiOne_forward_diff (x + h) hh` (`Chebyshev.psi (x + h) ≤ (psiOne (x + 2 * h) - psiOne (x + h)) / h`), clear `/ h` via `(le_div_iff₀ hh)` / `(div_le_iff₀ hh)`.
  - `secondDiffPsiOne_le_mul_psi_sub`: combine `psiOne_backward_diff_le_psi (x + 2 * h) hh` (`x + 2 * h - h = x + h`) and `psi_le_psiOne_forward_diff x hh`.
- **Iterated FTC Integral (`Andrica.ShortIntervalKernel`)**:
  - Apply `div_cpow_add_sub_cpow_eq_integral` (`s + 1 ≠ 0`) to write
    `(((x + 2 * h)^(s+1) - (x + h)^(s+1)) - ((x + h)^(s+1) - x^(s+1))) / (s * (s + 1))`
    as `(∫ u in (0 : ℝ)..h, (((x + u + h : ℝ) : ℂ) ^ s - ((x + u : ℝ) : ℂ) ^ s) / s)` via `intervalIntegral.integral_comp_add_left` / `intervalIntegral.integral_comp_add_right`, then apply `div_cpow_add_sub_cpow_eq_integral` (`s ≠ 0`) inside!
  - Since `0 ≤ s.re ≤ 1` (`s.re - 1 ≤ 0`) and `0 < x ≤ x + u + v` for `u, v ∈ Set.uIoc 0 h`, `‖((x + u + v : ℝ) : ℂ) ^ (s - 1)‖ = (x + u + v) ^ (s.re - 1) ≤ x ^ (s.re - 1)` (`Real.rpow_le_rpow_of_nonpos`). Two applications of `intervalIntegral.norm_integral_le_of_norm_le_const` yield `‖secondDiffKernel x h s‖ ≤ h ^ 2 * x ^ (s.re - 1)`.

## 2. `RiemannHypothesis`-Only `entireL 1` Specialization (`T39B`)

- On `{s : ℂ | 1 / 2 < s.re}`, `entireL (1 : DirichletCharacter ℂ 1) s ≠ 0` follows from `(hRH : RiemannHypothesis)` alone:
  - At `s = 1`, `DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1`.
  - At `s ≠ 1`, `entireL 1 s = (s - 1) * DirichletCharacter.LFunction 1 s = (s - 1) * riemannZeta s` (`Function.update_of_ne`, `DirichletCharacter.LFunction_modOne_eq`), and `riemannZeta_ne_zero_of_half_lt_re hRH hs hs1` (`Andrica.RH`) gives `riemannZeta s ≠ 0`.
- On `0 < w.re < 1`, if `DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) w = 0`, then `riemannZeta w = 0`, `w ≠ 1` (since `w.re < 1`), and `¬∃ n : ℕ, w = -2 * (n + 1)` (since `0 < w.re` whereas `(-2 * (n + 1 : ℂ)).re ≤ -2`), so `hRH w hz htriv hw1` gives `w.re = 1 / 2` directly!

## 3. Exact Hyperbolic Binomial–Chebyshev Equivalence (`T40`)

- **Floor-Sqrt Identity**: `⌊2 * Real.sqrt (m : ℝ)⌋₊ = Nat.sqrt (4 * m)` via `Nat.floor_eq_iff` + `Real.le_sqrt` / `Real.sqrt_lt'` + `Nat.sqrt_le'` / `Nat.lt_succ_sqrt'`.
- **Strict Inequality `andricaSpan n < nthPrime n` for `7 ≤ nthPrime n`**:
  - Since `(p - 2) ^ 2 > 4 * p` for `p ≥ 7` (`p^2 - 4p + 4 > 4p ↔ p^2 + 4 > 8p`, and for `p ≥ 8`, `p^2 ≥ 8p`; at `p = 7`, `49 + 4 = 53 > 49`? Wait: at `p = 7`, `Nat.sqrt 28 = 5`, so `1 + 5 = 6 < 7`! More directly: `(p - 1)^2 > 4 * p` for `p ≥ 7` since `7: 36 > 28`, and for `p ≥ 7`, `(p - 1)^2 - 4p = p^2 - 6p + 1 = p(p - 6) + 1 > 0`! Thus `Nat.sqrt (4 * p) < p - 1`, i.e., `1 + Nat.sqrt (4 * p) < p`!).
- **Bijection for Medium Prime Factors `q ∈ (H, p)` Dividing `andricaBinom n` (`7 ≤ p`, `H = andricaSpan n`, `N = p + H`)**:
  - Since `H < p`, `N = p + H < 2 * p`, so `p` cannot divide any `m ∈ Ioc p N`, hence `(andricaBinom n).factorization p = 0`.
  - For any prime `q` with `H < q < p`: `(andricaBinom n).factorization q ≤ 1` (since `N = p + H < (H + 1)^2 ≤ q^2`! Check: `4 * p < (H)^2` because `H - 1 = Nat.sqrt (4 * p)` so `4 * p < H^2`, and `p + H < H^2` for `p ≥ 7`? WAIT: check `p + H < H^2`! No: `H ≈ 2√p`, so `H^2 ≈ 4p > p + H`!! YES: `H = 1 + Nat.sqrt (4 * p)` implies `4 * p < H ^ 2` by `Nat.lt_succ_sqrt' (4 * p)`, and for `p ≥ 7`, `p + H < 2 * p < 4 * p < H ^ 2 < q ^ 2`! So `Nat.factorization_choose_le_one` gives `v_q ≤ 1` for EVERY `q > H`!!).
  - Moreover, for prime `q > H` with `q < p`: `q ∣ andricaBinom n ↔ ∃ d ∈ Finset.Icc 2 (N / (H + 1)), max H (p / d) < q ∧ q ≤ N / d`!
    - Forward: if `q ∣ andricaBinom n`, `dvd_andricaBinom_imp_exists_mem_counterexampleInterval` gives `m = d * q ∈ Ioc p N`. Since `q < p < m`, `d ≥ 2` (if `d = 1`, `m = q < p`, contradiction!). Since `H + 1 ≤ q`, `d * (H + 1) ≤ d * q = m ≤ N`, so `d ≤ N / (H + 1)`. And `p < d * q ≤ N` gives `p / d < q` and `q ≤ N / d` (`Nat.div_lt_of_lt_mul` / `Nat.le_div_iff_mul_le`)!
    - Converse: if `d ∈ Icc 2 (N / (H + 1))` and `max H (p / d) < q ≤ N / d` (`q` prime), then `H < q`, `q ≤ N / 2 < p` (since `N = p + H < 2 * p`!), and `p < d * q ≤ N` (`p = d * (p / d) + p % d < d * (p / d + 1) ≤ d * q`), so `m = d * q ∈ counterexampleInterval n`, and since `q > H`, `¬ q ∣ H!`, so `q ∣ andricaBinom n`!
  - Pairwise disjointness (`cofactorUpper_le_cofactorLower`): for `2 ≤ d₁ < d₂ ≤ N / (H + 1)`, either `N / d₂ ≤ H ≤ max H (p / d₁)`, or `H < N / d₂`, in which case `d₂ * (H + 1) ≤ N` and if `p / d₁ < N / d₂`, let `q_test := N / d₂` (`> H`, `> p / d₁`), then `d₁ * q_test > p` and `d₂ * q_test ≤ N`, so `(d₂ - d₁) * q_test < N - p = H < q_test`, contradicting `1 ≤ d₂ - d₁`! (Pure `omega` / `nlinarith`!)
