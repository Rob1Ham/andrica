# Wave 14 Knowledge Base — Fixed-`η` `O(log³ p_N)` Sparsity, `maxSmoothDiv`, & `2M` Pratt Ladder (`T53`–`T56`)

## 1. Fixed-`η = 1 / (4 * √X)` Elimination of Selberg's Dyadic Gap-Shell `log X` Loss (`T53` & `T54`)

In `SelbergBridgeDischarge.lean` (`T44`) and `ModularBridgeDischarge.lean` (`T48`), bounding `∑_{X ≤ p_k < 2X} g_k^2` summed over `M + 1 = O(log X)` dyadic gap shells `G_0 * 2^j ≤ g_k < 2 * G_0 * 2^j`, costing an extra `log X` factor (`O(log³ X)` per shell, `O(log⁴ p_N)` globally).

To count Andrica counterexamples `¬ AndricaAt k` directly in a dyadic shell `X ≤ p_k < 2 * X`:
- Every counterexample `¬ AndricaAt k` satisfies `2 * Real.sqrt (nthPrime k : ℝ) < (primeGap k : ℝ)` (from `andricaDiff_lt_primeGap_div_two_sqrt` in `Equivalences.lean`, or `andricaDiffModEq_lt_primeGapModEq_div_two_sqrt` in `PrimesInAP.lean`), hence `2 * Real.sqrt X < (primeGap k : ℝ)`.
- Split `2 ≤ X` at `X < X_cut` vs `X ≥ X_cut`, where:
  - For `T53` (`CubicLogSparsity`): `X_cut = (2 : ℝ) ^ (56 : ℕ)` (for `X < 2^56`, `p_k < 2^57`, so `k < 2^57` via `Nat.add_two_le_nth_prime`, giving `card ≤ 2^57 ≤ (2^57 / (Real.log 4)^2) * (Real.log (2 * X))^2`).
  - For `T54` (`ModularCubicSparsity`): `X_cut = max (max 100000 X_ap) (max ((2 : ℝ) ^ (56 : ℕ)) ((16384 * φ) ^ 4))` where `φ = (Nat.totient q : ℝ)` (for `X < X_cut`, `k ≤ p_k(q,a) < ⌊2 * X_cut⌋₊ + 1`, finite cardinality `M_fin`).
- For `X ≥ X_cut`, evaluate the sharp $L^2$ second-difference moment at **one single fixed scale**:
  `η := 1 / (4 * Real.sqrt X)`.
  - Check `1 / X ≤ η ≤ 1 / 8 ≤ 1 / 2`: since `X ≥ 2^56`, `Real.sqrt X ≥ 2^28 = 268435456`, so `4 * Real.sqrt X ≤ X` (`1 / X ≤ η`) and `η ≤ 1 / 8`.
  - Check `32 * φ * (Real.log (8 * X))^2 / X ≤ η` (with `φ = 1` for `T53`):
    Using `q8 := (8 * X) ^ (1 / 8 : ℝ)` (exact recipe in `SelbergBridgeDischarge.lean:274–306` and `ModularBridgeDischarge.lean:1836–1865`), `(Real.log (8 * X))^2 ≤ 128 * X ^ (1 / 4 : ℝ)`. Since `16384 * φ ≤ X ^ (1 / 4 : ℝ)` (`(2^14)^4 = 2^56`),
    `128 * φ * (Real.log (8 * X))^2 ≤ 16384 * φ * X ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = Real.sqrt X`,
    so `32 * φ * (Real.log (8 * X))^2 / X ≤ Real.sqrt X / (4 * X) = 1 / (4 * Real.sqrt X) = η`!
- Define pairwise disjoint subintervals `I k := Set.Icc ((p_k : ℝ) + 1) ((p_k : ℝ) + (1 / 2) * Real.sqrt X)`:
  - `MeasureTheory.volume.real (I k) = (1 / 2) * Real.sqrt X - 1 ≥ (1 / 4) * Real.sqrt X` (since `Real.sqrt X ≥ 2^28 ≥ 4`).
  - `I k ⊆ Set.Icc X (3 * X)` since `p_k ≥ X` and `p_k + (1/2) * √X < 2 * X + X = 3 * X`.
  - Pairwise disjointness: for `k₁ < k₂` in the counterexample shell, `p_{k₁} + (1/2) * √X < p_{k₁} + 2 * √X < p_{k₁+1} ≤ p_{k₂} < p_{k₂} + 1`.
  - Prime-freeness of `(u, u * (1 + η)^2]` on `u ∈ I k`:
    Since `η ≤ 1 / 4`, `2 * η + η^2 ≤ (9 / 4) * η = 9 / (16 * Real.sqrt X)`, and `u ≤ 2 * X + (1 / 2) * Real.sqrt X ≤ (9 / 4) * X`, so:
    `u * (1 + η)^2 = u + u * (2 * η + η^2) ≤ (p_k + (1 / 2) * Real.sqrt X) + (9 / 4) * X * (9 / (16 * Real.sqrt X)) = p_k + (113 / 64) * Real.sqrt X < p_k + 2 * Real.sqrt X < p_{k+1}`!
  - Lower bound on each `I k`: `((1 / 4) * Real.sqrt X) * ((1 / 4) * η^4 * X^4) = (1 / 64) * (X^4 * η^3)`.
  - Comparing `(sh.card : ℝ) * (1 / 64) * (X^4 * η^3) ≤ K * X^4 * η^3 * (Real.log X)^2` cancels `X^4 * η^3 > 0`, giving:
    `(sh.card : ℝ) ≤ 64 * K * (Real.log X)^2 ≤ 64 * K * (Real.log (2 * X))^2`!
- Summing over `j ∈ Finset.range (L + 1)` with `L = Nat.log 2 (p_N / 2)` (`X_j = 2 * 2^j`, exactly as in `PrimesInAP.lean:517–580`) multiplies `O((log (2 * p_N))^2)` by `L + 1 ≤ Real.log (2 * p_N) / Real.log 2`, yielding **`O((log (2 * p_N))^3)`** globally!

## 2. `Mathlib.NumberTheory.Divisors` Anchors for `maxSmoothDiv` (`T55`)

Import `Mathlib.NumberTheory.Divisors`:
- `Nat.mem_divisors {n m : ℕ} : n ∈ m.divisors ↔ n ∣ m ∧ m ≠ 0`
- `Nat.one_mem_divisors {m : ℕ} : 1 ∈ m.divisors ↔ m ≠ 0`
- `Nat.dvd_of_mem_divisors {n m : ℕ} : n ∈ m.divisors → n ∣ m`
- `Nat.pos_of_mem_divisors {n m : ℕ} : n ∈ m.divisors → 0 < n`
- `Finset.max'_mem`, `Finset.le_max'`
- Key lemmas from `ExactBuchstabEquiv.lean`:
  - `counterexampleUpper_lt_sqrt_add_two_sq (n : ℕ) : counterexampleUpper n < (Nat.sqrt (nthPrime n) + 2) ^ 2`
  - `andricaAt_iff_smooth_add_cofactor_lt_andricaSpan (n : ℕ)`
  - If `m ∈ counterexampleInterval n` and `¬ m.Prime`, since `m ≥ nthPrime n + 1 ≥ 3`, `m.minFac ^ 2 ≤ m` (`Nat.minFac_sq_le_self` or `(Nat.minFac_sq_le_self hm_pos hm_not_prime)` — check exact signature via `kb_search.py "minFac_sq"` or prove directly from `d := m / m.minFac ≥ m.minFac` via `Nat.minFac_le_of_dvd`). Since `m < (s + 2)^2`, `m.minFac < s + 2`, i.e., `m.minFac ≤ s + 1`!

## 3. Fast `pratt_prime` `run_tac` Ladder Pattern (`T56`)

Import `Andrica.Verified` and `Andrica.PrattTree`:
```lean
revert hn
open Lean Elab Tactic in
run_tac do
  for i in [...] do
    let i : Term := quote i
    evalTactic <| ←
      `(tactic| refine andricaAt_below_step (q := $i) (by pratt_prime) (by norm_num1) ?_)
exact andricaAt_of_nthPrime_lt_1001003
```
Using `(by pratt_prime)` for the first subgoal (`Nat.Prime r`) runs `provePrattPrimeTac` in $O(\log r)$ modular squarings (`< 1ms` per 7-digit prime) with zero `native_decide`.
