# 05 — Finset Telescoping, Markov Bounds, Asymptotics & Effective Chebyshev Bounds

Verified directly against `.lake/packages/mathlib/Mathlib` (v4.36.0) by `neon-mathlib-scout`.

## 1. Telescoping Sums & Finset Markov Inequalities

- **`Finset.sum_range_sub`** (`import Mathlib.Algebra.BigOperators.Group.Finset.Basic`):
  ```lean
  lemma Finset.sum_range_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ) :
      (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0
  ```
- **`Finset.sum_le_sum_of_subset_of_nonneg`** (`import Mathlib.Algebra.Order.BigOperators.Group.Finset`):
  ```lean
  theorem Finset.sum_le_sum_of_subset_of_nonneg
      {ι N : Type*} [AddCommMonoid N] [Preorder N] [AddLeftMono N]
      {f : ι → N} {s t : Finset ι} (h : s ⊆ t) (hf : ∀ i ∈ t, i ∉ s → 0 ≤ f i) :
      ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i
  ```
- **`Finset.card_nsmul_le_sum`** (`import Mathlib.Algebra.Order.BigOperators.Group.Finset`):
  ```lean
  theorem Finset.card_nsmul_le_sum
      {ι N : Type*} [AddCommMonoid N] [Preorder N] [AddLeftMono N]
      (s : Finset ι) (f : ι → N) (n : N) (h : ∀ x ∈ s, n ≤ f x) :
      #s • n ≤ s.sum f
  ```

## 2. Asymptotics & `log x = o(x^r)`

- **`Asymptotics.isEquivalent_iff_tendsto_one`** (`import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`):
  ```lean
  theorem Asymptotics.isEquivalent_iff_tendsto_one {α β : Type*} [NormedField β]
      {u v : α → β} {l : Filter α} (hz : ∀ᶠ x in l, v x ≠ 0) :
      u ~[l] v ↔ Tendsto (u / v) l (𝓝 1)
  ```
- **`Asymptotics.IsEquivalent.comp_tendsto`** (`import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`):
  ```lean
  theorem Asymptotics.IsEquivalent.comp_tendsto {α β α₂ : Type*} [NormedAddCommGroup β]
      {f g : α₂ → β} {l : Filter α} {l' : Filter α₂}
      (hfg : f ~[l'] g) {k : α → α₂} (hk : Filter.Tendsto k l l') :
      (f ∘ k) ~[l] (g ∘ k)
  ```
- **`isLittleO_log_rpow_atTop`** (`import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`, root namespace!):
  ```lean
  theorem isLittleO_log_rpow_atTop {r : ℝ} (hr : 0 < r) :
      Real.log =o[Filter.atTop] fun x => x ^ r
  ```
  Combined with `IsLittleO.tendsto_div_nhds_zero` and `Real.sqrt_eq_rpow`, this proves `Real.log x / √x → 0` as `x → ∞`.

## 3. Effective Chebyshev Lower/Upper Bounds (`Mathlib.NumberTheory.Chebyshev`)

- **`Chebyshev.pi_ge_of_four_le`**:
  ```lean
  theorem Chebyshev.pi_ge_of_four_le {n : ℕ} (hn : 4 ≤ n) :
      (n : ℝ) * Real.log 2 / Real.log n ≤ Nat.primeCounting n
  ```
  *Strategic breakthrough*: For $N \ge 2$, $p_N \ge 5 \ge 4$ and `Nat.primeCounting p_N = N + 1` (`count_nth_succ_of_infinite`). Thus $(N + 1) \ge \frac{p_N \log 2}{\log p_N}$, giving an **explicit non-asymptotic upper bound** on the exception fraction:
  $$\frac{\#\{k < N \mid \varepsilon \le \text{andricaDiff } k\}}{N + 1} \le \frac{\log p_N}{\varepsilon \log 2 \cdot \sqrt{p_N}},$$
  which simultaneously establishes a quantitative Track E inequality AND immediately yields `T07` (Natural Density 1) via `isLittleO_log_rpow_atTop`!
- **`Chebyshev.theta_ge'`** (`1 ≤ x`): `(x - 1) * log 2 - log (x + 2) - 2 * √x * log x ≤ θ x`.
- **`Chebyshev.pi_le_log4_mul_div`** (`1 < x`): `(π ⌊x⌋₊ : ℝ) ≤ log 4 * x / log √x + √x`.
- **`Chebyshev.primeCounting_sub_theta_div_log_isBigO`**: `(fun x ↦ (π ⌊x⌋₊ : ℝ) - θ x / log x) =O[atTop] (fun x ↦ x / log x ^ 2)`.
