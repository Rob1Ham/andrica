import Andrica.BernoulliSawtoothExactIdentity
import Andrica.KusminLandauAndWeylDiff
import Andrica.EulerMascheroniDivisorMainTerm

/-!
# Task `T96` — Weyl Differencing Inequality & Concrete All-`n` `16 * p_n^{7/16}` Short-Interval Divisor Theorem

Isolated Neon proof task (`Andrica/Tasks/T96_ExplicitDivisorSevenSixteenths.lean`).
Read `Andrica/BernoulliSawtoothExactIdentity.lean` (`T95`: `bernoulliTwoFract`,
`abs_fract_sub_half_sub_bernoulliTwo_diff_eq`, `hasSum_cos_div_sq_bernoulliTwoFract`),
`Andrica/KusminLandauAndWeylDiff.lean` (`T90.3`: `norm_sum_e_le_kusmin_landau`), and
`Andrica/EulerMascheroniDivisorMainTerm.lean` (`T89`: `andricaDivisorFracSum`,
`abs_sum_card_divisors_sub_mainTerm_le_abs_frac`) first!

Establishes the concrete, existential-free (`zero` `∃ C`, `zero` `N₀` cutoff!) unconditional power-saving
short-interval divisor bounds verified across all `664,579` primes `< 10^7` in
`research/scratch/wave20_grhfree_gateway3p_and_spectral.py` (`max |F_div| / p^{7/16} = 0.498887`):
1. `weyl_diff_norm_sq_le`: Elementary 1-step Weyl–van der Corput `A`-process inequality for ALL `L, Q ≥ 1`
   (including `Q = 1` and `Q > L`!).
2. `abs_andricaDivisorFracSum_le_sixteen_rpow_seven_sixteenths`: For **every `n : ℕ`** (`∀ n`, zero cutoff!),
   `|andricaDivisorFracSum n| ≤ 16 * (nthPrime n : ℝ) ^ (7 / 16 : ℝ)`!
3. `abs_sum_card_divisors_sub_mainTerm_le_fifty_two_rpow_seven_sixteenths`: For **every `n : ℕ`** with `7 ≤ nthPrime n`,
   `|(∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) - H * (log p_n + 2γ)| ≤ 52 * p_n ^ (7 / 16)`!

Proof Guide for `T96.1` (`weyl_diff_norm_sq_le` — Zero `ℕ`-Subtraction Underflow!):
- Let `u (j : ℕ) : ℂ := Andrica.Vendor.e (g (A + j))` (`‖u j‖ = 1`). Note `Finset.Ico A (A + L)` bijects with
  `Finset.range L` via `j ↦ A + j`.
- Write `(Q : ℂ) * (∑ j ∈ range L, u j) = ∑ p ∈ range L ×ˢ range Q, u p.1`.
- Fiber `P := range L ×ˢ range Q` over `s = p.1 + p.2 ∈ Finset.range (L + Q - 1)` (`since L ≥ 1, Q ≥ 1 → p.1 + p.2 < L + Q - 1`):
  define `W (s : ℕ) : ℂ := ∑ p ∈ P.filter (fun p ↦ p.1 + p.2 = s), u p.1`, so `Q * S = ∑ s ∈ range (L + Q - 1), W s`.
- Cauchy–Schwarz (`‖∑ s, W s‖^2 ≤ (∑ s, ‖W s‖)^2 ≤ (L + Q - 1) * ∑ s, ‖W s‖^2` via `norm_sum_le` + `sq_sum_le_card_mul_sum_sq`)!
- Expand `∑ s ∈ range (L + Q - 1), ‖W s‖^2 = ∑ s, (W s * star (W s)).re` = sum over
  `((j₁, r₁), (j₂, r₂)) ∈ P ×ˢ P` with `j₁ + r₁ = j₂ + r₂` of `(u j₁ * star (u j₂)).re`:
  * Diagonal `r₁ = r₂`: forces `j₁ = j₂`, giving `Q * L` terms of `(u j * star (u j)).re = ‖u j‖^2 = 1`!
  * Off-diagonal `r₁ < r₂`: bijects with `q = r₂ - r₁ ∈ Ico 1 Q`, `r₁ ∈ range (Q - q)`, `j₂ ∈ range (L - q)` (`j₁ = j₂ + q`),
    giving `∑ q ∈ Ico 1 Q, (Q - q : ℝ) * (∑ j ∈ range (L - q), u (j + q) * star (u j)).re`!
  * Off-diagonal `r₂ < r₁`: identical by symmetry `(j₁, r₁) ↔ (j₂, r₂)` (`(z * star w).re = (w * star z).re`)!
- Bound `(Q - q : ℝ) * (...).re ≤ (Q : ℝ) * ‖∑ j ∈ range (L - q), e (g (A + j + q) - g (A + j))‖`, and divide by `Q ^ 2`!

Proof Guide for `T96.2` (`abs_andricaDivisorFracSum_le_sixteen_rpow_seven_sixteenths`):
- **Case 1 (`nthPrime n ≤ 16 ^ 16`)**: ZERO analytic work!
  `andricaDivisorFracSum n` is a sum over `Finset.Icc 2 (s + 1)` (`card = s = Nat.sqrt p`).
  Each summand is `((U % d : ℝ) - (p % d : ℝ)) / d ∈ (-1, 1)`, so `|summand| ≤ 1`!
  Thus `|andricaDivisorFracSum n| ≤ (s : ℝ) ≤ Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (1 / 16 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) ≤ 16 * (p : ℝ) ^ (7 / 16 : ℝ)`!
- **Case 2 (`16 ^ 16 < nthPrime n`)**:
  Follow `Explorer W20-2`'s single-piece Weyl + `T90.3` Kusmin–Landau bound on `X ∈ {U_n, p_n}` (`16^{16} < p_n ≤ X ≤ 2 * p_n`):
  * Rewrite `andricaDivisorFracSum n = S_saw U_n - S_saw p_n` where `S_saw X := ∑ d ∈ Icc 2 (s + 1), (Int.fract ((X : ℝ) / d) - 1 / 2)`.
    Show `|S_saw X| ≤ 5 * (X : ℝ) ^ (7 / 16 : ℝ)` for any `X : ℕ` with `16 ^ 16 < X` and `s + 1 ≤ 2 * Nat.sqrt X` (since `(2 : ℝ)^{7/16} ≤ 3/2`,
    `5 * p^{7/16} + 5 * (2 * p)^{7/16} ≤ 12.5 * p^{7/16} ≤ 16 * p^{7/16}`! Even simpler: keep `d ≤ N₀ := Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))`
    together for `U_n - p_n` so `∑_{d=2}^{N₀} |fract(U/d) - fract(p/d)| ≤ N₀ ≤ p^{7/16}`, leaving `15 * p^{7/16}` for the `≤ 4` dyadic blocks!).
  * Notice for `N₀ = ⌊X^{7/16}⌋` and `s + 1 ≤ √X + 1 < 2 * X^{1/2}` (`with X > 16^{16}, X^{1/16} > 16`), how many dyadic blocks
    `[2^k * N₀, min(s + 2, 2^{k+1} * N₀))` can be nonempty?!
    Wait: `s + 1 ≤ X^{1/2} + 1 < 2 * X^{1/2}`, while `N₀ > X^{7/16} - 1 ≥ (1/2) X^{7/16}`... wait: `X^{1/2} / X^{7/16} = X^{1/16}` CAN grow with `X`!
    Instead of bounding the *number* of blocks by a constant, observe that on EACH dyadic block `[N, B)` (`N = 2^k * N₀`, `N₀ ≤ N ≤ 2 * √X`, `L = B - N ≤ N`),
    setting `ε := (X : ℝ) ^ (3 / 8 : ℝ) / (N : ℝ)` (`since N ≥ N₀ > (1/2) X^{7/16}` and `X^{1/16} > 16`, `0 < ε < 1 / 8 ≤ 1 / 2`!):
    1. Constant error from `T95.1`: `(ε / 2) * L ≤ (ε / 2) * N = (1 / 2) * X^{3/8}`? Wait: summed over `O(log X)` blocks, `(1/2) X^{3/8} log_2 X`
       is `≪ X^{7/16}` (since `log_2 X ≤ 32 * X^{1/32}` and `X^{1/32} > 4` for `X > 16^{16}`)!
       EVEN BETTER (`0` `log X` geometric series!): set **`ε_N := ((N : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-1 / 16 : ℝ)`** — or keep
       `ε := (X : ℝ) ^ (3 / 8 : ℝ) / (N : ℝ)`: how many blocks have `2^k * N₀ ≤ 2 * √X`? `2^k ≤ 4 * X^{1/16}`, so `k ≤ Nat.log 2 ⌈4 * X^{1/16}⌉ ≤ 4 + 16 * log_2(X^{1/16})`,
       and `X^{3/8} * K ≤ X^{3/8} * (4 * X^{1/32}) = 4 * X^{13/32} ≤ X^{7/16}` (since `13/32 < 14/32 = 7/16` and `X^{1/32} > 4` for `X > 16^{16}`)!
    2. Use `T95.1` + `T95.2` (`hasSum_cos_div_sq_bernoulliTwoFract`) with `M₂ := Nat.floor ((N : ℝ) ^ 3 / (12 * (X : ℝ)))`:
       since `N ≥ N₀ ≥ (1/2) X^{7/16}`, `N^3 / (12 X) ≥ X^{5/16} / 96 ≥ 16^5 / 96 > 10000 ≥ 1`!
       - Tail `m > M₂` (`n ≥ M₂` in `HasSum`): both `B̃₂` difference Fourier weights have absolute value `≤ 1 / (Real.pi ^ 2 * ε * (m : ℝ) ^ 2)`
         (`since |cos(A) - cos(B)| ≤ 2` and `|cos(A) - 2 cos(C) + cos(B)| ≤ 4`, divided by `4 * ε * π^2 * m^2` is `≤ 1 / (π^2 * ε * m^2)`!).
         Summing `L / (π^2 * ε * m^2)` over `m > M₂` gives `≤ N / (π^2 * ε * M₂) ≤ 2 * N^2 / (X^{3/8} * (N^3 / (24 * X))) = 48 * X^{5/8} / N ≤ 96 * X^{3/16} ≪ X^{3/8}`!
       - Finite modes `1 ≤ m ≤ M₂`: apply `T96.1` (`weyl_diff_norm_sq_le`) with `Q_m := min L (Nat.floor ((N : ℝ) ^ 3 / (12 * (m : ℝ) * (X : ℝ)))) ≥ 1`!
         For each `1 ≤ q < Q_m`, the differenced phase `g_q(d) := (m : ℝ) * X / (d + q) - (m : ℝ) * X / d = -(m : ℝ) * q * X / (d * (d + q))`
         has `f(d) := (d : ℝ) - g_q(d)` (`e (f d) = e (-g_q d) = star (e (g_q d))`)? Careful: check monotonicity!
         Let `h_q(d) := (m : ℝ) * q * X / ((d : ℝ) * (d + q : ℝ)) > 0`. As `d` increases on `Ico N (N + L - q)`, `h_q(d)` decreases, AND
         `φ(d) := h_q(d) - h_q(d + 1) = m * q * X * (2 * d + q + 1) / (d * (d + 1) * (d + q) * (d + q + 1))` ALSO **DECREASES**!
         Therefore `f(d) := (d : ℝ) + h_q(d)` satisfies `e (f d) = e (h_q d) = star (e (g_q d))` AND **`f(d + 1) - f(d) = 1 - φ(d)` IS STRICTLY INCREASING**!
         Check bounds on `φ(d)` for `N ≤ d < 2 * N` and `1 ≤ q < Q_m ≤ N`:
         * Upper bound: `φ(d) ≤ m * Q_m * X * (4 * N) / N ^ 4 ≤ (N^3 / 12) * (4 * N) / N^4 = 1 / 3 ≤ 1 / 2`!
         * Lower bound: `φ(d) ≥ m * q * X * (2 * N) / (3 * N) ^ 4 ≥ m * q * X / (41 * N ^ 3) =: δ_{m,q}`!
         Thus `1 - φ(d) ∈ [2 / 3, 1 - δ_{m,q}] ⊆ [δ_{m,q}, 1 - δ_{m,q}]` across the **ENTIRE** interval `Ico N (N + L - q)` in ONE SINGLE PIECE!
         `T90.3` (`norm_sum_e_le_kusmin_landau`) immediately gives `‖∑ d, e (g_q d)‖ ≤ 2 / δ_{m,q} = 82 * N ^ 3 / (m * q * X)`!!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T96.1 (Weyl–van der Corput `A`-Process Differencing Inequality)**:
For any start `A : ℕ`, length `L ≥ 1`, shift `Q ≥ 1`, and real phase `g : ℕ → ℝ`,
`‖∑_{n ∈ Ico A (A + L)} e (g n)‖^2 ≤ ((L + Q - 1) / Q) * (L + 2 * ∑_{q ∈ Ico 1 Q} ‖∑_{n ∈ Ico A (A + L - q)} e (g (n + q) - g n)‖)`. -/
theorem weyl_diff_norm_sq_le (A L Q : ℕ) (hL : 1 ≤ L) (hQ : 1 ≤ Q) (g : ℕ → ℝ) :
    ‖∑ n ∈ Finset.Ico A (A + L), Andrica.Vendor.e (g n)‖ ^ 2 ≤
      (((L + Q - 1 : ℕ) : ℝ) / (Q : ℝ)) *
        ((L : ℝ) +
          2 * ∑ q ∈ Finset.Ico 1 Q,
            ‖∑ n ∈ Finset.Ico A (A + L - q), Andrica.Vendor.e (g (n + q) - g n)‖) := by
  let u : ℕ → ℂ := fun j ↦ Andrica.Vendor.e (g (A + j))
  have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦ Andrica.Vendor.norm_e _
  have hS_eq :
      ∑ n ∈ Finset.Ico A (A + L), Andrica.Vendor.e (g n) = ∑ j ∈ Finset.range L, u j := by
    symm
    refine Finset.sum_bij (fun j _ ↦ A + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      exact ⟨n - A, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rfl
  have hS_diff_eq : ∀ q : ℕ,
      ∑ n ∈ Finset.Ico A (A + L - q), Andrica.Vendor.e (g (n + q) - g n) =
        ∑ j ∈ Finset.range (L - q), u (j + q) * starRingEnd ℂ (u j) := by
    intro q
    symm
    refine Finset.sum_bij (fun j _ ↦ A + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro n hn
      rw [Finset.mem_Ico] at hn
      exact ⟨n - A, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      dsimp [u]
      rw [add_assoc, Andrica.Vendor.conj_e, ← Andrica.Vendor.e_add, sub_eq_add_neg]
  rw [hS_eq]
  simp_rw [hS_diff_eq]
  set S : ℂ := ∑ j ∈ Finset.range L, u j
  set P : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.range Q
  have hQS : (Q : ℂ) * S = ∑ p ∈ P, u p.1 := by
    dsimp [P, S]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  let W : ℕ → ℂ := fun s ↦ ∑ p ∈ P.filter (fun p ↦ p.1 + p.2 = s), u p.1
  have hP_sum : ∑ p ∈ P, u p.1 = ∑ s ∈ Finset.range (L + Q - 1), W s := by
    dsimp [W]
    symm
    refine Finset.sum_fiberwise_of_maps_to (s := P) (t := Finset.range (L + Q - 1))
      (g := fun p ↦ p.1 + p.2) (fun p hp ↦ ?_) (fun p ↦ u p.1)
    dsimp [P] at hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_sq_norm : (Q : ℝ) ^ 2 * ‖S‖ ^ 2 = ‖∑ s ∈ Finset.range (L + Q - 1), W s‖ ^ 2 := by
    rw [← hP_sum, ← hQS, norm_mul, mul_pow]
    simp
  have hCS :
      ‖∑ s ∈ Finset.range (L + Q - 1), W s‖ ^ 2 ≤
        ((L + Q - 1 : ℕ) : ℝ) * ∑ s ∈ Finset.range (L + Q - 1), ‖W s‖ ^ 2 := by
    have h1 : ‖∑ s ∈ Finset.range (L + Q - 1), W s‖ ^ 2 ≤
        (∑ s ∈ Finset.range (L + Q - 1), ‖W s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (L + Q - 1)) (f := fun s ↦ ‖W s‖)
    rw [Finset.card_range] at h2
    exact h1.trans h2
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    intro z
    have hre := congrArg Complex.re (Complex.mul_conj' z)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre.symm
  let F : ℕ → ℕ → ℝ := fun r₁ r₂ ↦
    ∑ j₁ ∈ Finset.range L, ∑ j₂ ∈ Finset.range L,
      if j₁ + r₁ = j₂ + r₂ then (u j₁ * starRingEnd ℂ (u j₂)).re else 0
  have hW_expand :
      ∑ s ∈ Finset.range (L + Q - 1), ‖W s‖ ^ 2 =
        ∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, F r₁ r₂ := by
    have hstep1 :
        ∑ s ∈ Finset.range (L + Q - 1), ‖W s‖ ^ 2 =
          ∑ s ∈ Finset.range (L + Q - 1),
            ∑ p₁ ∈ P, ∑ p₂ ∈ P,
              if p₁.1 + p₁.2 = s ∧ p₂.1 + p₂.2 = s then
                (u p₁.1 * starRingEnd ℂ (u p₂.1)).re
              else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hnorm_re (W s)]
      dsimp [W]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      by_cases h1 : p₁.1 + p₁.2 = s
      · simp only [h1, ↓reduceIte, true_and]
        rw [Finset.sum_filter]
      · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
    rw [hstep1, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range (L + Q - 1)) (t := P)]
    have hinner :
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ s ∈ Finset.range (L + Q - 1),
            (if p₁.1 + p₁.2 = s ∧ p₂.1 + p₂.2 = s then
              (u p₁.1 * starRingEnd ℂ (u p₂.1)).re else 0) =
          ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            if p₁.1 + p₁.2 = p₂.1 + p₂.2 then
              (u p₁.1 * starRingEnd ℂ (u p₂.1)).re else 0 := by
      refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hp₁_mem : p₁.1 + p₁.2 ∈ Finset.range (L + Q - 1) := Finset.mem_range.mpr (by omega)
      by_cases heq : p₁.1 + p₁.2 = p₂.1 + p₂.2
      · simp only [heq, ↓reduceIte]
        rw [Finset.sum_eq_single (p₁.1 + p₁.2)]
        · simp [heq]
        · intro s _ hs
          split_ifs with hs'
          · exfalso; exact hs (heq.trans hs'.1).symm
          · rfl
        · intro hnot
          exact absurd hp₁_mem hnot
      · simp only [heq, ↓reduceIte]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hs
        · exfalso; exact heq (hs.1.trans hs.2.symm)
        · rfl
    rw [hinner]
    dsimp [P]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    simp_rw [Finset.sum_product]
    simp_rw [Finset.sum_comm (s := Finset.range L) (t := Finset.range Q)]
    rw [Finset.sum_comm]
  have hF_diag : ∀ r, F r r = (L : ℝ) := by
    intro r
    dsimp [F]
    calc
      ∑ j₁ ∈ Finset.range L, ∑ j₂ ∈ Finset.range L,
          (if j₁ + r = j₂ + r then (u j₁ * starRingEnd ℂ (u j₂)).re else 0)
          = ∑ j₁ ∈ Finset.range L, ∑ j₂ ∈ Finset.range L,
              (if j₁ = j₂ then (u j₁ * starRingEnd ℂ (u j₂)).re else 0) := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
            simp
      _ = ∑ j₁ ∈ Finset.range L, (u j₁ * starRingEnd ℂ (u j₁)).re := by
            refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
            rw [Finset.sum_eq_single j₁]
            · simp
            · intro j₂ _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd hj₁ hnot
      _ = ∑ j₁ ∈ Finset.range L, 1 := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [← hnorm_re, hu_norm, one_pow]
      _ = (L : ℝ) := by simp
  have hF_symm : ∀ r₁ r₂, F r₂ r₁ = F r₁ r₂ := by
    intro r₁ r₂
    dsimp [F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    split_ifs with h1 h2 h2
    · have hconj : starRingEnd ℂ (u j₂ * starRingEnd ℂ (u j₁)) = u j₁ * starRingEnd ℂ (u j₂) := by
        simp [mul_comm]
      rw [← hconj, Complex.conj_re]
    · exfalso; omega
    · exfalso; omega
    · rfl
  let G : ℕ → ℂ := fun q ↦ ∑ j ∈ Finset.range (L - q), u (j + q) * starRingEnd ℂ (u j)
  have hF_lt_le : ∀ r₁ r₂, r₁ < r₂ → F r₁ r₂ ≤ ‖G (r₂ - r₁)‖ := by
    intro r₁ r₂ hr
    set q := r₂ - r₁
    have hF_eq : F r₁ r₂ = (G q).re := by
      dsimp [F, G]
      rw [Complex.re_sum, Finset.sum_comm]
      have hsplit :
          ∑ j₂ ∈ Finset.range L, ∑ j₁ ∈ Finset.range L,
              (if j₁ + r₁ = j₂ + r₂ then (u j₁ * starRingEnd ℂ (u j₂)).re else 0) =
            ∑ j₂ ∈ Finset.range (L - q), (u (j₂ + q) * starRingEnd ℂ (u j₂)).re := by
        have hsub : L - q ≤ L := Nat.sub_le L q
        rw [← Finset.sum_range_add_sum_Ico _ hsub]
        have hzero :
            ∑ j₂ ∈ Finset.Ico (L - q) L, ∑ j₁ ∈ Finset.range L,
                (if j₁ + r₁ = j₂ + r₂ then (u j₁ * starRingEnd ℂ (u j₂)).re else 0) = 0 := by
          refine Finset.sum_eq_zero fun j₂ hj₂ ↦ Finset.sum_eq_zero fun j₁ hj₁ ↦ ?_
          rw [Finset.mem_Ico] at hj₂
          rw [Finset.mem_range] at hj₁
          have hne : j₁ + r₁ ≠ j₂ + r₂ := by omega
          simp only [hne, ↓reduceIte]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
        rw [Finset.mem_range] at hj₂
        have hjq_mem : j₂ + q ∈ Finset.range L := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (j₂ + q)]
        · have heq : j₂ + q + r₁ = j₂ + r₂ := by omega
          simp only [heq, ↓reduceIte]
        · intro j₁ _ hne
          have hne' : j₁ + r₁ ≠ j₂ + r₂ := by omega
          simp only [hne', ↓reduceIte]
        · intro hnot
          exact absurd hjq_mem hnot
      exact hsplit
    rw [hF_eq]
    exact Complex.re_le_norm (G q)
  have hF_split :
      ∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, F r₁ r₂ =
        (∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, if r₁ = r₂ then F r₁ r₂ else 0) +
          (∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, if r₁ < r₂ then F r₁ r₂ else 0) +
          (∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, if r₂ < r₁ then F r₁ r₂ else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · simp [hlt.ne, hlt, hlt.not_gt]
    · simp
    · simp [hgt.ne', hgt, hgt.not_gt]
  have hdiag_sum :
      (∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, if r₁ = r₂ then F r₁ r₂ else 0) =
        (Q : ℝ) * (L : ℝ) := by
    have h1 : ∀ r₁ ∈ Finset.range Q,
        (∑ r₂ ∈ Finset.range Q, if r₁ = r₂ then F r₁ r₂ else 0) = (L : ℝ) := by
      intro r₁ hr₁
      rw [Finset.sum_eq_single r₁]
      · simp [hF_diag]
      · intro r₂ _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hr₁ hnot
    rw [Finset.sum_congr rfl h1]
    simp [mul_comm]
  have hoff_eq :
      (∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, if r₂ < r₁ then F r₁ r₂ else 0) =
        ∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, if r₁ < r₂ then F r₁ r₂ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [hF_symm r₁ r₂]
  have hoff_le :
      (∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, if r₁ < r₂ then F r₁ r₂ else 0) ≤
        (Q : ℝ) * ∑ q ∈ Finset.Ico 1 Q, ‖G q‖ := by
    have hpt : ∀ r₁ ∈ Finset.range Q, ∀ r₂ ∈ Finset.range Q,
        (if r₁ < r₂ then F r₁ r₂ else 0) ≤
          ∑ q ∈ Finset.Ico 1 Q, if r₂ = r₁ + q then ‖G q‖ else 0 := by
      intro r₁ hr₁ r₂ hr₂
      rw [Finset.mem_range] at hr₁ hr₂
      by_cases hlt : r₁ < r₂
      · simp only [hlt, ↓reduceIte]
        have hq_mem : r₂ - r₁ ∈ Finset.Ico 1 Q := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (r₂ - r₁)]
        · split_ifs with h
          · exact hF_lt_le r₁ r₂ hlt
          · exfalso; omega
        · intro q _ hne
          split_ifs with h
          · exfalso; omega
          · rfl
        · intro hnot
          exact absurd hq_mem hnot
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_nonneg fun q hq ↦ ?_
        rw [Finset.mem_Ico] at hq
        split_ifs with h
        · exfalso; omega
        · rfl
    calc
      ∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q, (if r₁ < r₂ then F r₁ r₂ else 0)
          ≤ ∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q,
              ∑ q ∈ Finset.Ico 1 Q, if r₂ = r₁ + q then ‖G q‖ else 0 := by
            refine Finset.sum_le_sum fun r₁ hr₁ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦ hpt r₁ hr₁ r₂ hr₂
      _ = ∑ q ∈ Finset.Ico 1 Q, ∑ r₁ ∈ Finset.range Q, ∑ r₂ ∈ Finset.range Q,
            if r₂ = r₁ + q then ‖G q‖ else 0 := by
            simp_rw [Finset.sum_comm (s := Finset.range Q) (t := Finset.Ico 1 Q)]
      _ ≤ ∑ q ∈ Finset.Ico 1 Q, ∑ _r₁ ∈ Finset.range Q, ‖G q‖ := by
            refine Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r₁ _ ↦ ?_
            by_cases hmem : r₁ + q ∈ Finset.range Q
            · rw [Finset.sum_eq_single (r₁ + q)]
              · simp
              · intro r₂ _ hne; simp [hne]
              · intro hnot; exact absurd hmem hnot
            · rw [Finset.sum_eq_zero]
              · exact norm_nonneg _
              · intro r₂ hr₂
                have hne : r₂ ≠ r₁ + q := fun h ↦ hmem (h ▸ hr₂)
                simp [hne]
      _ = (Q : ℝ) * ∑ q ∈ Finset.Ico 1 Q, ‖G q‖ := by
            simp [Finset.mul_sum]
  have hW_le :
      ∑ s ∈ Finset.range (L + Q - 1), ‖W s‖ ^ 2 ≤
        (Q : ℝ) * ((L : ℝ) + 2 * ∑ q ∈ Finset.Ico 1 Q, ‖G q‖) := by
    rw [hW_expand, hF_split, hdiag_sum, hoff_eq]
    linarith
  have hmain :
      (Q : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
        ((L + Q - 1 : ℕ) : ℝ) * ((Q : ℝ) * ((L : ℝ) + 2 * ∑ q ∈ Finset.Ico 1 Q, ‖G q‖)) := by
    rw [hQ_sq_norm]
    exact hCS.trans (mul_le_mul_of_nonneg_left hW_le (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hQ_pos]
  nlinarith [hmain]

private lemma sum_inv_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      push_cast
      have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hle
      have hdiv : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']; ring
      linarith
    linarith

private lemma sum_inv_sqrt_le_two_sqrt (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hdiff_mul :
        (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
      have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt hk1_pos.le]; push_cast; ring
      have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_nonneg
      linarith [show (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) =
          Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 by ring]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nonneg : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := sub_nonneg.mpr hsk_le
      have hmul_le : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) ≤
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le hdiff_nonneg
      rw [hdiff_mul] at hmul_le
      rw [div_le_iff₀ hsk1_pos]
      linarith
    linarith

private lemma sum_inv_mul_sqrt_le_three (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hstrong :
      ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        3 - 2 / Real.sqrt (M : ℝ) := by
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
      have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hdiff_mul :
          (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt hk1_pos.le]; push_cast; ring
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
        linarith [show (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) =
            Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 by ring]
      have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hden_eq :
            2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) =
              2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) /
                (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
          field_simp [hsk_pos.ne', hsk1_pos.ne']
        have hprod_le :
            Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) ≤
              2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          have h1 : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
              Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hsk_le hsk1_pos.le
          have h2 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
              ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hk1_pos.le
          have h3 : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
              2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
          calc
            Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
                (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))
                ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
                  rw [h2] at h1
                  exact mul_le_mul h1 h3 (by positivity) hk1_pos.le
            _ = 2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring
        rw [hden_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff_nonneg : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) :=
          sub_nonneg.mpr hsk_le
        calc
          1 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
              = (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) *
                  (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
                rw [hdiff_mul, one_mul]
          _ = (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
                  (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by ring
          _ ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_le hdiff_nonneg
          _ = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
                (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by ring
      linarith
  have hnonneg : 0 ≤ 2 / Real.sqrt (M : ℝ) := by positivity
  linarith

private lemma summable_inv_sq_shift (M : ℕ) (hM : 1 ≤ M) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2) := by
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2
  let g : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ)
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hle : ∀ k, f k ≤ g k := by
    intro k
    dsimp [f, g]
    have ha_pos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
    have hb_pos : (0 : ℝ) < ((k + M + 1 : ℕ) : ℝ) := by positivity
    have hdiff : (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) =
        1 / (((k + M : ℕ) : ℝ) * ((k + M + 1 : ℕ) : ℝ)) := by
      have hcast : ((k + M + 1 : ℕ) : ℝ) = ((k + M : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [ha_pos.ne']
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : ((k + M : ℕ) : ℝ) ≤ ((k + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 hb_pos.le
  have hg_hasSum : HasSum g (1 / (M : ℝ)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (hf_nonneg k).trans (hle k)) _).mpr ?_
    have hpart : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, g k) = 1 / (M : ℝ) - 1 / ((n + M : ℕ) : ℝ) := by
      intro n
      have heq :
          ∑ k ∈ Finset.range n, g k =
            ∑ k ∈ Finset.range n,
              ((1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / (((k + 1) + M : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [g]
        have h1 : ((k + M + 1 : ℕ) : ℝ) = (((k + 1) + M : ℕ) : ℝ) := by push_cast; ring
        rw [h1]
      rw [heq, Finset.sum_range_sub' (fun k ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ)) n]
      simp
    simp_rw [hpart]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (M : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlim' : Filter.Tendsto (fun n : ℕ ↦ 1 / (M : ℝ) - 1 / ((n + M : ℕ) : ℝ))
        Filter.atTop (nhds (1 / (M : ℝ) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      simpa [Nat.cast_add] using hlim
    simpa using hlim'
  exact Summable.of_nonneg_of_le hf_nonneg hle hg_hasSum.summable

private lemma tsum_inv_sq_shift_le (M : ℕ) (hM : 1 ≤ M) :
    ∑' k : ℕ, (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) ^ 2
  let g : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ)
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hle : ∀ k, f k ≤ g k := by
    intro k
    dsimp [f, g]
    have ha_pos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
    have hb_pos : (0 : ℝ) < ((k + M + 1 : ℕ) : ℝ) := by positivity
    have hdiff : (1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / ((k + M + 1 : ℕ) : ℝ) =
        1 / (((k + M : ℕ) : ℝ) * ((k + M + 1 : ℕ) : ℝ)) := by
      have hcast : ((k + M + 1 : ℕ) : ℝ) = ((k + M : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [ha_pos.ne']
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : ((k + M : ℕ) : ℝ) ≤ ((k + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 hb_pos.le
  have hg_hasSum : HasSum g (1 / (M : ℝ)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (hf_nonneg k).trans (hle k)) _).mpr ?_
    have hpart : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, g k) = 1 / (M : ℝ) - 1 / ((n + M : ℕ) : ℝ) := by
      intro n
      have heq :
          ∑ k ∈ Finset.range n, g k =
            ∑ k ∈ Finset.range n,
              ((1 : ℝ) / ((k + M : ℕ) : ℝ) - (1 : ℝ) / (((k + 1) + M : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcast : ((k + M + 1 : ℕ) : ℝ) = (((k + 1) + M : ℕ) : ℝ) := by push_cast; ring
        dsimp [g]
        rw [hcast]
      rw [heq, Finset.sum_range_sub' (fun k ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ)) n]
      simp
    simp_rw [hpart]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (M : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlim' : Filter.Tendsto (fun n : ℕ ↦ 1 / (M : ℝ) - 1 / ((n + M : ℕ) : ℝ))
        Filter.atTop (nhds (1 / (M : ℝ) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      simpa [Nat.cast_add] using hlim
    simpa using hlim'
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nonneg hle hg_hasSum.summable
  exact (hf_sum.tsum_le_tsum hle hg_hasSum.summable).trans_eq hg_hasSum.tsum_eq

private lemma sqrt_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  have hna := Real.sqrt_nonneg a
  have hnb := Real.sqrt_nonneg b
  have hnc := Real.sqrt_nonneg c
  nlinarith

private lemma norm_sum_e_div_le
    (X N L m : ℕ) (hX : 1 ≤ X) (hN : 1 ≤ N) (hL : 1 ≤ L) (hLN : L ≤ N)
    (hm1 : 1 ≤ m) (hmX : 8 * m * X ≤ N ^ 3) :
    ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e ((m : ℝ) * (X : ℝ) / (d : ℝ))‖ ≤
      Real.sqrt (32 * (m : ℝ) * (X : ℝ) / (N : ℝ) +
        (64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) + 1026 * (N : ℝ)) * (1 + Real.log (N : ℝ))) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hN1_le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_le
  set Q0 : ℕ := Nat.floor ((N : ℝ) ^ 3 / (8 * (m : ℝ) * (X : ℝ)))
  have hQ0_ge1 : 1 ≤ Q0 := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (by positivity)]
    exact_mod_cast hmX
  set Q : ℕ := min L Q0
  have hQ_ge1 : 1 ≤ Q := le_min hL hQ0_ge1
  have hQL : Q ≤ L := min_le_left L Q0
  have hQQ0 : Q ≤ Q0 := min_le_right L Q0
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_le_bound : (Q : ℝ) ≤ (N : ℝ) ^ 3 / (8 * (m : ℝ) * (X : ℝ)) := by
    have h1 : (Q : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQQ0
    exact h1.trans (Nat.floor_le (by positivity))
  have hweyl := weyl_diff_norm_sq_le N L Q hL hQ_ge1 (fun d ↦ (m : ℝ) * (X : ℝ) / (d : ℝ))
  have hdiff_bound : ∀ q ∈ Finset.Ico 1 Q,
      ‖∑ d ∈ Finset.Ico N (N + L - q),
          Andrica.Vendor.e ((m : ℝ) * (X : ℝ) / ((d + q : ℕ) : ℝ) -
            (m : ℝ) * (X : ℝ) / (d : ℝ))‖ ≤
        16 * (N : ℝ) ^ 3 / ((m : ℝ) * (q : ℝ) * (X : ℝ)) := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq1 : 1 ≤ q := hq.1
    have hqQ : q < Q := hq.2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    let hfun : ℕ → ℝ := fun d ↦
      (m : ℝ) * (q : ℝ) * (X : ℝ) / ((d : ℝ) * ((d + q : ℕ) : ℝ))
    let ffun : ℕ → ℝ := fun d ↦ (d : ℝ) + hfun d
    have hsum_eq :
        ‖∑ d ∈ Finset.Ico N (N + L - q),
            Andrica.Vendor.e ((m : ℝ) * (X : ℝ) / ((d + q : ℕ) : ℝ) -
              (m : ℝ) * (X : ℝ) / (d : ℝ))‖ =
          ‖∑ d ∈ Finset.Ico N (N + L - q), Andrica.Vendor.e (ffun d)‖ := by
      have hcongr :
          ∑ d ∈ Finset.Ico N (N + L - q),
              Andrica.Vendor.e ((m : ℝ) * (X : ℝ) / ((d + q : ℕ) : ℝ) -
                (m : ℝ) * (X : ℝ) / (d : ℝ)) =
            starRingEnd ℂ (∑ d ∈ Finset.Ico N (N + L - q), Andrica.Vendor.e (ffun d)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_Ico] at hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hdq_pos : (0 : ℝ) < ((d + q : ℕ) : ℝ) := by positivity
        have he_f : Andrica.Vendor.e (ffun d) = Andrica.Vendor.e (hfun d) := by
          dsimp [ffun]
          rw [Andrica.Vendor.e_add]
          have hdz : Andrica.Vendor.e ((d : ℕ) : ℝ) = 1 := by
            have := Andrica.Vendor.Prelim.LS.e_int (d : ℤ)
            simpa using this
          rw [hdz, one_mul]
        rw [he_f, Andrica.Vendor.conj_e]
        congr 1
        dsimp [hfun]
        push_cast
        field_simp [hd_pos.ne', hdq_pos.ne']
        ring
      rw [hcongr, Complex.norm_conj]
    rw [hsum_eq]
    set δ : ℝ := (m : ℝ) * (q : ℝ) * (X : ℝ) / (8 * (N : ℝ) ^ 3)
    have hδ_pos : 0 < δ := by positivity
    have hmqX_le : (m : ℝ) * (q : ℝ) * (X : ℝ) ≤ (N : ℝ) ^ 3 / 8 := by
      have h1 : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ.le
      have h2 := h1.trans hQ_le_bound
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    have hδ_le_half : δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos hN_pos 3]
    have hφ_eq : ∀ d : ℕ, 1 ≤ d →
        ffun (d + 1) - ffun d =
          1 - (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * (d : ℝ) + (q : ℝ) + 1) /
            ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) := by
      intro d hd
      dsimp [ffun, hfun]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      push_cast
      field_simp [hd_pos.ne']
      ring
    have hφ_split : ∀ d : ℕ, 1 ≤ d →
        (2 * (d : ℝ) + (q : ℝ) + 1) /
            ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) =
          1 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ))) +
            1 / (((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) := by
      intro d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      field_simp [hd_pos.ne']
      ring
    have hKL := norm_sum_e_le_kusmin_landau N (N + L - q) ffun hδ_pos hδ_le_half
      (fun d hd ↦ ?_) (fun d hd ↦ ?_)
    · refine hKL.trans (le_of_eq ?_)
      dsimp [δ]
      field_simp [hm_pos.ne', hq_pos.ne', hX_pos.ne', hN_pos.ne']
      ring
    · rw [Finset.mem_Ico] at hd
      have hd1 : 1 ≤ d := by omega
      rw [hφ_eq d hd1]
      have hd_ge_N : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
      have hdq_lt_2N : d + q < 2 * N := by omega
      have hdq1_le_2N : ((d : ℝ) + (q : ℝ) + 1) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (by omega : d + q + 1 ≤ 2 * N)
      have hd_le_2N : (d : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * N)
      have hd1_le_2N : ((d : ℝ) + 1) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (by omega : d + 1 ≤ 2 * N)
      have hdq_le_2N : ((d : ℝ) + (q : ℝ)) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (by omega : d + q ≤ 2 * N)
      have hden_ge : (N : ℝ) ^ 4 ≤
          (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1) := by
        have h1 : (N : ℝ) ≤ (d : ℝ) := hd_ge_N
        have h2 : (N : ℝ) ≤ (d : ℝ) + 1 := by linarith
        have h3 : (N : ℝ) ≤ (d : ℝ) + (q : ℝ) := by linarith
        have h4 : (N : ℝ) ≤ (d : ℝ) + (q : ℝ) + 1 := by linarith
        have h12 : (N : ℝ) * (N : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) :=
          mul_le_mul h1 h2 hN_pos.le (by linarith)
        have h34 : (N : ℝ) * (N : ℝ) ≤ ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1) :=
          mul_le_mul h3 h4 hN_pos.le (by linarith)
        have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
        linarith [show (N : ℝ) ^ 4 = (N : ℝ) * (N : ℝ) * ((N : ℝ) * (N : ℝ)) by ring]
      have hden_le :
          (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1) ≤
            16 * (N : ℝ) ^ 4 := by
        have h12 : (d : ℝ) * ((d : ℝ) + 1) ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) :=
          mul_le_mul hd_le_2N hd1_le_2N (by positivity) (by positivity)
        have h34 : ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1) ≤
            (2 * (N : ℝ)) * (2 * (N : ℝ)) :=
          mul_le_mul hdq_le_2N hdq1_le_2N (by positivity) (by positivity)
        have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
        linarith [show 16 * (N : ℝ) ^ 4 =
            2 * (N : ℝ) * (2 * (N : ℝ)) * (2 * (N : ℝ) * (2 * (N : ℝ))) by ring]
      have hnum_le : 2 * (d : ℝ) + (q : ℝ) + 1 ≤ 4 * (N : ℝ) := by linarith
      have hnum_ge : 2 * (N : ℝ) ≤ 2 * (d : ℝ) + (q : ℝ) + 1 := by linarith
      have hφ_le : (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * (d : ℝ) + (q : ℝ) + 1) /
          ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hprod_le : (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * (d : ℝ) + (q : ℝ) + 1) ≤
            ((N : ℝ) ^ 3 / 8) * (4 * (N : ℝ)) :=
          mul_le_mul hmqX_le hnum_le (by positivity) (by positivity)
        linarith [show ((N : ℝ) ^ 3 / 8) * (4 * (N : ℝ)) = 1 / 2 * (N : ℝ) ^ 4 by ring]
      have hφ_ge : δ ≤ (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * (d : ℝ) + (q : ℝ) + 1) /
          ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) := by
        dsimp [δ]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (m : ℝ) * (q : ℝ) * (X : ℝ) *
            ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) ≤
            (m : ℝ) * (q : ℝ) * (X : ℝ) * (16 * (N : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        have h2 : (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * (N : ℝ)) * (8 * (N : ℝ) ^ 3) ≤
            (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * (d : ℝ) + (q : ℝ) + 1) * (8 * (N : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hnum_ge (by positivity)
        linarith
      constructor <;> linarith
    · rw [Finset.mem_Ico] at hd
      have hd1 : 1 ≤ d := by omega
      have hd2 : 1 ≤ d + 1 := by omega
      rw [hφ_eq d hd1, hφ_eq (d + 1) hd2]
      have h1 : (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * ((d + 1 : ℕ) : ℝ) + (q : ℝ) + 1) /
            (((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) *
              (((d + 1 : ℕ) : ℝ) + (q : ℝ)) * (((d + 1 : ℕ) : ℝ) + (q : ℝ) + 1)) ≤
          (m : ℝ) * (q : ℝ) * (X : ℝ) * (2 * (d : ℝ) + (q : ℝ) + 1) /
            ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) := by
        rw [mul_div_assoc, mul_div_assoc, hφ_split d hd1, hφ_split (d + 1) hd2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast
        have hpos_d : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have ha : 1 / (((d : ℝ) + 1) * ((d : ℝ) + 1 + 1) * ((d : ℝ) + 1 + (q : ℝ))) ≤
            1 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ))) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have p1 : (d : ℝ) * ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1 + 1) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          exact mul_le_mul p1 (by linarith) (by positivity) (by positivity)
        have hb : 1 / (((d : ℝ) + 1 + 1) * ((d : ℝ) + 1 + (q : ℝ)) * ((d : ℝ) + 1 + (q : ℝ) + 1)) ≤
            1 / (((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) * ((d : ℝ) + (q : ℝ) + 1)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have p1 : ((d : ℝ) + 1) * ((d : ℝ) + (q : ℝ)) ≤
              ((d : ℝ) + 1 + 1) * ((d : ℝ) + 1 + (q : ℝ)) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          exact mul_le_mul p1 (by linarith) (by positivity) (by positivity)
        linarith
      linarith
  have hsum_q_le :
      (∑ q ∈ Finset.Ico 1 Q,
          ‖∑ d ∈ Finset.Ico N (N + L - q),
            Andrica.Vendor.e ((m : ℝ) * (X : ℝ) / ((d + q : ℕ) : ℝ) -
              (m : ℝ) * (X : ℝ) / (d : ℝ))‖) ≤
        16 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) := by
    calc
      ∑ q ∈ Finset.Ico 1 Q, _
          ≤ ∑ q ∈ Finset.Ico 1 Q, 16 * (N : ℝ) ^ 3 / ((m : ℝ) * (q : ℝ) * (X : ℝ)) :=
            Finset.sum_le_sum hdiff_bound
      _ = 16 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) *
            ∑ q ∈ Finset.Ico 1 Q, (1 : ℝ) / (q : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
      _ ≤ 16 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) *
            ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro q hq
          rw [Finset.mem_Ico] at hq
          rw [Finset.mem_Icc]
          omega
      _ ≤ 16 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log N hN) (by positivity)
  have hfac_le : ((L + Q - 1 : ℕ) : ℝ) / (Q : ℝ) ≤ 2 * (L : ℝ) / (Q : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hQ_pos.le
    exact_mod_cast (by omega : L + Q - 1 ≤ 2 * L)
  have hsq_le :
      ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e ((m : ℝ) * (X : ℝ) / (d : ℝ))‖ ^ 2 ≤
        32 * (m : ℝ) * (X : ℝ) / (N : ℝ) +
          (64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) + 1026 * (N : ℝ)) * (1 + Real.log (N : ℝ)) := by
    have h1 :
        ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e ((m : ℝ) * (X : ℝ) / (d : ℝ))‖ ^ 2 ≤
          (2 * (L : ℝ) / (Q : ℝ)) *
            ((L : ℝ) + 32 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ))) := by
      refine hweyl.trans ?_
      refine mul_le_mul hfac_le ?_ (by positivity) (by positivity)
      have h2q : 2 * (16 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ))) =
          32 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) := by ring
      linarith [hsum_q_le]
    refine h1.trans ?_
    rcases eq_or_lt_of_le hQL with hQL_eq | hQL_lt
    · have hQ_eq : (Q : ℝ) = (L : ℝ) := by exact_mod_cast hQL_eq
      rw [hQ_eq]
      have h2LL : 2 * (L : ℝ) / (L : ℝ) = 2 := by field_simp [hL_pos.ne']
      rw [h2LL]
      have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
      have h2N : 2 * (N : ℝ) ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
        nlinarith
      have h64 : 2 * (32 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ))) =
          64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) := by ring
      have h_expand :
          (64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) + 1026 * (N : ℝ)) * (1 + Real.log (N : ℝ)) =
            64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) +
              1026 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
      nlinarith [show 0 ≤ 32 * (m : ℝ) * (X : ℝ) / (N : ℝ) by positivity,
        show 0 ≤ 1024 * (N : ℝ) * (1 + Real.log (N : ℝ)) by positivity]
    · have hQ_eq : Q = Q0 := by
        dsimp [Q] at hQL_lt ⊢
        omega
      have hy_ge1 : 1 ≤ (N : ℝ) ^ 3 / (8 * (m : ℝ) * (X : ℝ)) := by
        rw [one_le_div (by positivity)]
        exact_mod_cast hmX
      have hy_lt : (N : ℝ) ^ 3 / (8 * (m : ℝ) * (X : ℝ)) < (Q : ℝ) + 1 := by
        rw [hQ_eq]
        exact Nat.lt_floor_add_one _
      have hQ1_R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
      have hQ_lb : (N : ℝ) ^ 3 / (16 * (m : ℝ) * (X : ℝ)) ≤ (Q : ℝ) := by
        have : (N : ℝ) ^ 3 / (8 * (m : ℝ) * (X : ℝ)) < 2 * (Q : ℝ) := by linarith
        linarith [show (N : ℝ) ^ 3 / (16 * (m : ℝ) * (X : ℝ)) =
            ((N : ℝ) ^ 3 / (8 * (m : ℝ) * (X : ℝ))) / 2 by ring]
      have hLQ_le : (L : ℝ) / (Q : ℝ) ≤ 16 * (m : ℝ) * (X : ℝ) / (N : ℝ) ^ 2 := by
        have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
        rw [div_le_iff₀ hQ_pos]
        calc
          (L : ℝ) ≤ (N : ℝ) := hL_le_N
          _ = 16 * (m : ℝ) * (X : ℝ) / (N : ℝ) ^ 2 * ((N : ℝ) ^ 3 / (16 * (m : ℝ) * (X : ℝ))) := by
              field_simp [hN_pos.ne', hm_pos.ne', hX_pos.ne']
          _ ≤ 16 * (m : ℝ) * (X : ℝ) / (N : ℝ) ^ 2 * (Q : ℝ) :=
              mul_le_mul_of_nonneg_left hQ_lb (by positivity)
      have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
      have h2LQ_eq : 2 * (L : ℝ) / (Q : ℝ) = 2 * ((L : ℝ) / (Q : ℝ)) := by ring
      rw [h2LQ_eq]
      calc
        2 * ((L : ℝ) / (Q : ℝ)) *
            ((L : ℝ) + 32 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)))
            ≤ 2 * (16 * (m : ℝ) * (X : ℝ) / (N : ℝ) ^ 2) *
                ((N : ℝ) + 32 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hLQ_le (by norm_num))
                (by linarith) (by positivity) (by positivity)
        _ = 32 * (m : ℝ) * (X : ℝ) / (N : ℝ) + 1024 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
              field_simp [hN_pos.ne', hm_pos.ne', hX_pos.ne']
              ring
        _ ≤ 32 * (m : ℝ) * (X : ℝ) / (N : ℝ) +
              (64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) + 1026 * (N : ℝ)) * (1 + Real.log (N : ℝ)) := by
              have hA : 0 ≤ 64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) := by
                positivity
              have hB : 0 ≤ 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by positivity
              linarith
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_le

private lemma abs_sum_fract_sub_half_block_aux
    (X N L M : ℕ) (hX1 : 1 ≤ X) (hN1 : 1 ≤ N) (hL1 : 1 ≤ L) (hLN : L ≤ N)
    (hM_ge4 : 4 ≤ M) (h8MX : 8 * M * X ≤ N ^ 3)
    (hM_le : (M : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)))
    (hM_lb : (N : ℝ) ^ (3 / 2 : ℝ) / (32 * (X : ℝ) ^ (1 / 2 : ℝ)) ≤ (M : ℝ)) :
    |∑ d ∈ Finset.Ico N (N + L), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      6 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
        16 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) +
        22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) *
          (1 + Real.log (M : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  set ε : ℝ := 1 / Real.sqrt (M : ℝ)
  have hsqrtM_ge2 : 2 ≤ Real.sqrt (M : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
    linarith
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 2 := by
    dsimp [ε]
    exact one_div_le_one_div_of_le (by norm_num) hsqrtM_ge2
  let D1 : ℝ → ℝ := fun u ↦ (bernoulliTwoFract (u + ε) - bernoulliTwoFract (u - ε)) / (4 * ε)
  let D2 : ℝ → ℝ := fun u ↦
    (bernoulliTwoFract (u + ε) - 2 * bernoulliTwoFract u + bernoulliTwoFract (u - ε)) / (4 * ε)
  let F1 : ℕ → ℝ := fun n ↦
    ∑ d ∈ Finset.Ico N (N + L),
      (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)) -
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))) /
        (4 * ε * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)
  let F2 : ℕ → ℝ := fun n ↦
    ∑ d ∈ Finset.Ico N (N + L),
      (Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)) -
        2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ))) +
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))) /
        (4 * ε * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  have hHasSum1 : HasSum F1 (∑ d ∈ Finset.Ico N (N + L), D1 ((X : ℝ) / (d : ℝ))) := by
    refine hasSum_sum fun d _ ↦ ?_
    set u : ℝ := (X : ℝ) / (d : ℝ)
    have hp := hasSum_cos_div_sq_bernoulliTwoFract (u + ε)
    have hm := hasSum_cos_div_sq_bernoulliTwoFract (u - ε)
    have hsub := (hp.sub hm).div_const (4 * ε * Real.pi ^ 2)
    have hval : (Real.pi ^ 2 * bernoulliTwoFract (u + ε) -
        Real.pi ^ 2 * bernoulliTwoFract (u - ε)) / (4 * ε * Real.pi ^ 2) = D1 u := by
      dsimp [D1]
      field_simp [hpi_ne, hε_ne]
    rw [hval] at hsub
    refine hsub.congr_fun fun n ↦ ?_
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne, hpi_ne, hε_ne]
  have hHasSum2 : HasSum F2 (∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ))) := by
    refine hasSum_sum fun d _ ↦ ?_
    set u : ℝ := (X : ℝ) / (d : ℝ)
    have hp := hasSum_cos_div_sq_bernoulliTwoFract (u + ε)
    have h0 := hasSum_cos_div_sq_bernoulliTwoFract u
    have hm := hasSum_cos_div_sq_bernoulliTwoFract (u - ε)
    have hcomb := ((hp.sub (h0.mul_left 2)).add hm).div_const (4 * ε * Real.pi ^ 2)
    have hval : (Real.pi ^ 2 * bernoulliTwoFract (u + ε) -
        2 * (Real.pi ^ 2 * bernoulliTwoFract u) +
        Real.pi ^ 2 * bernoulliTwoFract (u - ε)) / (4 * ε * Real.pi ^ 2) = D2 u := by
      dsimp [D2]
      field_simp [hpi_ne, hε_ne]
    rw [hval] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne, hpi_ne, hε_ne]
  have hsplit_err :
      |∑ d ∈ Finset.Ico N (N + L), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        (L : ℝ) * (ε / 2) +
          |∑ d ∈ Finset.Ico N (N + L), D1 ((X : ℝ) / (d : ℝ))| +
          |∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ))| := by
    have hcard : ((Finset.Ico N (N + L)).card : ℝ) = (L : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : N + L - N = L)
    have hdiff_sum :
        |∑ d ∈ Finset.Ico N (N + L),
            ((Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) - D1 ((X : ℝ) / (d : ℝ)))| ≤
          (L : ℝ) * (ε / 2) + |∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ))| := by
      calc
        |∑ d ∈ Finset.Ico N (N + L),
            ((Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) - D1 ((X : ℝ) / (d : ℝ)))|
            ≤ ∑ d ∈ Finset.Ico N (N + L),
                |(Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) - D1 ((X : ℝ) / (d : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ d ∈ Finset.Ico N (N + L), (ε / 2 - D2 ((X : ℝ) / (d : ℝ))) := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              exact abs_fract_sub_half_sub_bernoulliTwo_diff_eq _ hε_pos hε_le
        _ = (L : ℝ) * (ε / 2) - ∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ (L : ℝ) * (ε / 2) + |∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ))| := by
              linarith [neg_le_abs (∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ)))]
    have hid :
        (∑ d ∈ Finset.Ico N (N + L), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)) =
          (∑ d ∈ Finset.Ico N (N + L),
              ((Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) - D1 ((X : ℝ) / (d : ℝ)))) +
            (∑ d ∈ Finset.Ico N (N + L), D1 ((X : ℝ) / (d : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)
  have hS1_tail :
      |∑ d ∈ Finset.Ico N (N + L), D1 ((X : ℝ) / (d : ℝ))| ≤
        (∑ n ∈ Finset.range M, |F1 n|) +
          (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) := by
    have ht := (hasSum_nat_add_iff' M).mpr hHasSum1
    have hS_eq :
        (∑ d ∈ Finset.Ico N (N + L), D1 ((X : ℝ) / (d : ℝ))) =
          (∑ n ∈ Finset.range M, F1 n) + ∑' k : ℕ, F1 (k + M) := by
      linarith [ht.tsum_eq]
    rw [hS_eq]
    have hhead : |∑ n ∈ Finset.range M, F1 n| ≤ ∑ n ∈ Finset.range M, |F1 n| :=
      Finset.abs_sum_le_sum_abs _ _
    have hF1_pt : ∀ k : ℕ, |F1 (k + M)| ≤
        (L : ℝ) / (2 * ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2) := by
      intro k
      dsimp [F1]
      calc
        |∑ d ∈ Finset.Ico N (N + L), _|
            ≤ ∑ d ∈ Finset.Ico N (N + L),
                |(Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)) -
                  Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))) /
                  (4 * ε * Real.pi ^ 2 * ((k + M + 1 : ℕ) : ℝ) ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Ico N (N + L),
              (1 / (2 * ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            have hden_pos : 0 < 4 * ε * Real.pi ^ 2 * ((k + M + 1 : ℕ) : ℝ) ^ 2 :=
              mul_pos (mul_pos (mul_pos (by norm_num) hε_pos) (pow_pos Real.pi_pos 2))
                (by positivity)
            rw [abs_div, abs_of_pos hden_pos]
            have hnum :
                |Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)) -
                  Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))| ≤ 2 := by
              have h1 := abs_sub
                (Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)))
                (Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε)))
              linarith [Real.abs_cos_le_one
                (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)),
                Real.abs_cos_le_one
                (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))]
            have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
            refine hdiv.trans_eq ?_
            have hkm : ((k + M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hε_ne, hpi_ne, hkm]
            ring
        _ = (L : ℝ) / (2 * ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Ico,
              show N + L - N = L by omega, nsmul_eq_mul]
            ring
    have hsum_maj : Summable (fun k : ℕ ↦
        (L : ℝ) / (2 * ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2)) :=
      Summable.mul_left _ (summable_inv_sq_shift M hM_ge1)
    have htail_abs : |∑' k : ℕ, F1 (k + M)| ≤ (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) := by
      have hnorm := norm_tsum_le_tsum_norm (f := fun k ↦ F1 (k + M))
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hF1_pt k) hsum_maj)
      simp only [Real.norm_eq_abs] at hnorm
      have htsum_le : ∑' k : ℕ, |F1 (k + M)| ≤
          ∑' k : ℕ, (L : ℝ) / (2 * ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hF1_pt
          (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hF1_pt hsum_maj) hsum_maj
      rw [tsum_mul_left] at htsum_le
      have htail_shift := mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le M hM_ge1)
        (show (0 : ℝ) ≤ (L : ℝ) / (2 * ε * Real.pi ^ 2) by positivity)
      have hEq : (L : ℝ) / (2 * ε * Real.pi ^ 2) * (1 / (M : ℝ)) =
          (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) := by ring
      linarith
    exact (abs_add_le _ _).trans (add_le_add hhead htail_abs)
  have hS2_tail :
      |∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ))| ≤
        (∑ n ∈ Finset.range M, |F2 n|) +
          (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ)) := by
    have ht := (hasSum_nat_add_iff' M).mpr hHasSum2
    have hS_eq :
        (∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ))) =
          (∑ n ∈ Finset.range M, F2 n) + ∑' k : ℕ, F2 (k + M) := by
      linarith [ht.tsum_eq]
    rw [hS_eq]
    have hhead : |∑ n ∈ Finset.range M, F2 n| ≤ ∑ n ∈ Finset.range M, |F2 n| :=
      Finset.abs_sum_le_sum_abs _ _
    have hF2_pt : ∀ k : ℕ, |F2 (k + M)| ≤
        (L : ℝ) / (ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2) := by
      intro k
      dsimp [F2]
      calc
        |∑ d ∈ Finset.Ico N (N + L), _|
            ≤ ∑ d ∈ Finset.Ico N (N + L),
                |(Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)) -
                  2 * Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ))) +
                  Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))) /
                  (4 * ε * Real.pi ^ 2 * ((k + M + 1 : ℕ) : ℝ) ^ 2)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Ico N (N + L),
              (1 / (ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            have hden_pos : 0 < 4 * ε * Real.pi ^ 2 * ((k + M + 1 : ℕ) : ℝ) ^ 2 :=
              mul_pos (mul_pos (mul_pos (by norm_num) hε_pos) (pow_pos Real.pi_pos 2))
                (by positivity)
            rw [abs_div, abs_of_pos hden_pos]
            have hnum :
                |Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)) -
                  2 * Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ))) +
                  Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))| ≤ 4 := by
              have h1 := abs_add_le
                (Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)) -
                  2 * Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ))))
                (Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε)))
              have h2 := abs_sub
                (Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)))
                (2 * Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ))))
              have h3 : |2 * Real.cos (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ)))| ≤ 2 := by
                rw [abs_mul, abs_of_nonneg (by norm_num)]
                linarith [Real.abs_cos_le_one
                  (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ)))]
              linarith [Real.abs_cos_le_one
                (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) + ε)),
                Real.abs_cos_le_one
                (2 * Real.pi * ((k + M + 1 : ℕ) : ℝ) * ((X : ℝ) / (d : ℝ) - ε))]
            have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
            refine hdiv.trans_eq ?_
            have hkm : ((k + M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hε_ne, hpi_ne, hkm]
        _ = (L : ℝ) / (ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Ico,
              show N + L - N = L by omega, nsmul_eq_mul]
            ring
    have hsum_maj : Summable (fun k : ℕ ↦
        (L : ℝ) / (ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2)) :=
      Summable.mul_left _ (summable_inv_sq_shift M hM_ge1)
    have htail_abs : |∑' k : ℕ, F2 (k + M)| ≤ (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ)) := by
      have hnorm := norm_tsum_le_tsum_norm (f := fun k ↦ F2 (k + M))
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hF2_pt k) hsum_maj)
      simp only [Real.norm_eq_abs] at hnorm
      have htsum_le : ∑' k : ℕ, |F2 (k + M)| ≤
          ∑' k : ℕ, (L : ℝ) / (ε * Real.pi ^ 2) * (1 / ((k + M + 1 : ℕ) : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hF2_pt
          (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hF2_pt hsum_maj) hsum_maj
      rw [tsum_mul_left] at htsum_le
      have htail_shift := mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le M hM_ge1)
        (show (0 : ℝ) ≤ (L : ℝ) / (ε * Real.pi ^ 2) by positivity)
      have hEq : (L : ℝ) / (ε * Real.pi ^ 2) * (1 / (M : ℝ)) =
          (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ)) := by ring
      linarith
    exact (abs_add_le _ _).trans (add_le_add hhead htail_abs)
  have he_re : ∀ t : ℝ, (Andrica.Vendor.e t).re = Real.cos (2 * Real.pi * t) := by
    intro t
    unfold Andrica.Vendor.e
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have he_im : ∀ t : ℝ, (Andrica.Vendor.e t).im = Real.sin (2 * Real.pi * t) := by
    intro t
    unfold Andrica.Vendor.e
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hF1_mode : ∀ n : ℕ, |F1 n| ≤
      (1 / (Real.pi * ((n + 1 : ℕ) : ℝ))) *
        ‖∑ d ∈ Finset.Ico N (N + L),
          Andrica.Vendor.e (((n + 1 : ℕ) : ℝ) * (X : ℝ) / (d : ℝ))‖ := by
    intro n
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have htrig : ∀ d : ℕ,
        (Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) + ε)) -
          Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) - ε))) /
            (4 * ε * Real.pi ^ 2 * m ^ 2) =
          (-Real.sin (2 * Real.pi * m * ε) / (2 * ε * Real.pi ^ 2 * m ^ 2)) *
            Real.sin (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) := by
      intro d
      have hid : Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) + ε)) -
          Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) - ε)) =
          -2 * Real.sin (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) *
            Real.sin (2 * Real.pi * m * ε) := by
        rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
        ring
      rw [hid]
      field_simp [hε_ne, hpi_ne, hm_pos.ne']
      ring
    have hF1_eq : F1 n = (-Real.sin (2 * Real.pi * m * ε) / (2 * ε * Real.pi ^ 2 * m ^ 2)) *
        ∑ d ∈ Finset.Ico N (N + L), Real.sin (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) := by
      dsimp [F1]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ htrig d
    rw [hF1_eq, abs_mul]
    have hcoeff : |-Real.sin (2 * Real.pi * m * ε) / (2 * ε * Real.pi ^ 2 * m ^ 2)| ≤
        1 / (Real.pi * m) := by
      have hden_pos : 0 < 2 * ε * Real.pi ^ 2 * m ^ 2 :=
        mul_pos (mul_pos (mul_pos (by norm_num) hε_pos) (pow_pos Real.pi_pos 2)) (by positivity)
      have harg_pos : 0 < 2 * Real.pi * m * ε :=
        mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hε_pos
      rw [abs_div, abs_neg, abs_of_pos hden_pos]
      have hsin : |Real.sin (2 * Real.pi * m * ε)| ≤ 2 * Real.pi * m * ε := by
        simpa [abs_of_pos harg_pos] using Real.abs_sin_le_abs (x := 2 * Real.pi * m * ε)
      have hdiv := div_le_div_of_nonneg_right hsin hden_pos.le
      refine hdiv.trans_eq ?_
      field_simp [hε_ne, hpi_ne, hm_pos.ne']
    have hsum_im :
        |∑ d ∈ Finset.Ico N (N + L), Real.sin (2 * Real.pi * m * ((X : ℝ) / (d : ℝ)))| ≤
          ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e (m * (X : ℝ) / (d : ℝ))‖ := by
      have him : ∑ d ∈ Finset.Ico N (N + L), Real.sin (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) =
          (∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e (m * (X : ℝ) / (d : ℝ))).im := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [he_im, mul_div_assoc, ← mul_assoc (2 * Real.pi) m]
      rw [him]
      exact Complex.abs_im_le_norm _
    exact mul_le_mul hcoeff hsum_im (abs_nonneg _) (by positivity)
  have hF2_mode : ∀ n : ℕ, |F2 n| ≤
      (1 / (Real.pi * ((n + 1 : ℕ) : ℝ))) *
        ‖∑ d ∈ Finset.Ico N (N + L),
          Andrica.Vendor.e (((n + 1 : ℕ) : ℝ) * (X : ℝ) / (d : ℝ))‖ := by
    intro n
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have htrig : ∀ d : ℕ,
        (Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) + ε)) -
          2 * Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) +
          Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) - ε))) /
            (4 * ε * Real.pi ^ 2 * m ^ 2) =
          ((Real.cos (2 * Real.pi * m * ε) - 1) / (2 * ε * Real.pi ^ 2 * m ^ 2)) *
            Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) := by
      intro d
      have hid : Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) + ε)) -
          2 * Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) +
          Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ) - ε)) =
          2 * (Real.cos (2 * Real.pi * m * ε) - 1) *
            Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) := by
        rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
        ring
      rw [hid]
      field_simp [hε_ne, hpi_ne, hm_pos.ne']
      ring
    have hF2_eq : F2 n = ((Real.cos (2 * Real.pi * m * ε) - 1) / (2 * ε * Real.pi ^ 2 * m ^ 2)) *
        ∑ d ∈ Finset.Ico N (N + L), Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) := by
      dsimp [F2]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ htrig d
    rw [hF2_eq, abs_mul]
    have hcoeff : |(Real.cos (2 * Real.pi * m * ε) - 1) / (2 * ε * Real.pi ^ 2 * m ^ 2)| ≤
        1 / (Real.pi * m) := by
      have hden_pos : 0 < 2 * ε * Real.pi ^ 2 * m ^ 2 :=
        mul_pos (mul_pos (mul_pos (by norm_num) hε_pos) (pow_pos Real.pi_pos 2)) (by positivity)
      have harg_pos : 0 < 2 * Real.pi * m * ε :=
        mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos) hε_pos
      rw [abs_div, abs_of_pos hden_pos]
      have hcos : |Real.cos (2 * Real.pi * m * ε) - 1| ≤ 2 * Real.pi * m * ε := by
        simpa [Real.cos_zero, sub_zero, abs_of_pos harg_pos] using
          Real.abs_cos_sub_cos_le (2 * Real.pi * m * ε) 0
      have hdiv := div_le_div_of_nonneg_right hcos hden_pos.le
      refine hdiv.trans_eq ?_
      field_simp [hε_ne, hpi_ne, hm_pos.ne']
    have hsum_re :
        |∑ d ∈ Finset.Ico N (N + L), Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ)))| ≤
          ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e (m * (X : ℝ) / (d : ℝ))‖ := by
      have hre : ∑ d ∈ Finset.Ico N (N + L), Real.cos (2 * Real.pi * m * ((X : ℝ) / (d : ℝ))) =
          (∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e (m * (X : ℝ) / (d : ℝ))).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [he_re, mul_div_assoc, ← mul_assoc (2 * Real.pi) m]
      rw [hre]
      exact Complex.abs_re_le_norm _
    exact mul_le_mul hcoeff hsum_re (abs_nonneg _) (by positivity)
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hN1_le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_le
  have hmodes_le :
      (∑ n ∈ Finset.range M, |F1 n|) + (∑ n ∈ Finset.range M, |F2 n|) ≤
        (Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          16 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) +
          22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) *
            (1 + Real.log (M : ℝ)) := by
    have hsum_reidx : ∀ g : ℕ → ℝ,
        ∑ n ∈ Finset.range M, g (n + 1) = ∑ m ∈ Finset.Icc 1 M, g m := by
      intro g
      refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
      · intro n₁ _ n₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _; rfl
    let E : ℕ → ℝ := fun m ↦
      Real.sqrt (32 * (m : ℝ) * (X : ℝ) / (N : ℝ)) +
        Real.sqrt (64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ))) +
        Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ)))
    have hpt_mode : ∀ n ∈ Finset.range M,
        |F1 n| + |F2 n| ≤ (2 / (3 * ((n + 1 : ℕ) : ℝ))) * E (n + 1) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hm1 : 1 ≤ n + 1 := by omega
      have hmM : n + 1 ≤ M := by omega
      have hmX : 8 * (n + 1) * X ≤ N ^ 3 :=
        (Nat.mul_le_mul_right X (Nat.mul_le_mul_left 8 hmM)).trans h8MX
      have hKL := norm_sum_e_div_le X N L (n + 1) hX1 hN1 hL1 hLN hm1 hmX
      have hKL' : ‖∑ d ∈ Finset.Ico N (N + L),
          Andrica.Vendor.e (((n + 1 : ℕ) : ℝ) * (X : ℝ) / (d : ℝ))‖ ≤ E (n + 1) := by
        refine hKL.trans ?_
        have heq :
            32 * ((n + 1 : ℕ) : ℝ) * (X : ℝ) / (N : ℝ) +
              (64 * (N : ℝ) ^ 3 / (((n + 1 : ℕ) : ℝ) * (X : ℝ)) + 1026 * (N : ℝ)) *
                (1 + Real.log (N : ℝ)) =
              32 * ((n + 1 : ℕ) : ℝ) * (X : ℝ) / (N : ℝ) +
                64 * (N : ℝ) ^ 3 / (((n + 1 : ℕ) : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) +
                1026 * (N : ℝ) * (1 + Real.log (N : ℝ)) := by ring
        rw [heq]
        exact sqrt_add_three_le (by positivity) (by positivity) (by positivity)
      have h2pi : 2 / (Real.pi * ((n + 1 : ℕ) : ℝ)) ≤ 2 / (3 * ((n + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      calc
        |F1 n| + |F2 n|
            ≤ (1 / (Real.pi * ((n + 1 : ℕ) : ℝ))) *
                ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e (((n + 1 : ℕ) : ℝ) * (X : ℝ) / (d : ℝ))‖ +
              (1 / (Real.pi * ((n + 1 : ℕ) : ℝ))) *
                ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e (((n + 1 : ℕ) : ℝ) * (X : ℝ) / (d : ℝ))‖ :=
              add_le_add (hF1_mode n) (hF2_mode n)
        _ = (2 / (Real.pi * ((n + 1 : ℕ) : ℝ))) *
              ‖∑ d ∈ Finset.Ico N (N + L), Andrica.Vendor.e (((n + 1 : ℕ) : ℝ) * (X : ℝ) / (d : ℝ))‖ := by
              ring
        _ ≤ (2 / (3 * ((n + 1 : ℕ) : ℝ))) * E (n + 1) :=
              mul_le_mul h2pi hKL' (norm_nonneg _) (by positivity)
    have hsplit_sum :
        (∑ n ∈ Finset.range M, |F1 n|) + (∑ n ∈ Finset.range M, |F2 n|) ≤
          ∑ m ∈ Finset.Icc 1 M, (2 / (3 * (m : ℝ))) * E m := by
      rw [← Finset.sum_add_distrib, ← hsum_reidx (fun m ↦ (2 / (3 * (m : ℝ))) * E m)]
      exact Finset.sum_le_sum hpt_mode
    have hE_expand :
        ∑ m ∈ Finset.Icc 1 M, (2 / (3 * (m : ℝ))) * E m =
          ((2 / 3 : ℝ) * Real.sqrt (32 * (X : ℝ) / (N : ℝ))) *
              (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ)) +
            ((2 / 3 : ℝ) * Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ)))) *
              (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))) +
            ((2 / 3 : ℝ) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ)))) *
              (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) := by
      simp_rw [Finset.mul_sum, E]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have h1 : Real.sqrt (32 * (m : ℝ) * (X : ℝ) / (N : ℝ)) =
          Real.sqrt (32 * (X : ℝ) / (N : ℝ)) * Real.sqrt (m : ℝ) := by
        rw [show 32 * (m : ℝ) * (X : ℝ) / (N : ℝ) = (32 * (X : ℝ) / (N : ℝ)) * (m : ℝ) by ring,
          Real.sqrt_mul (by positivity)]
      have h2 : Real.sqrt (64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ))) =
          Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) / Real.sqrt (m : ℝ) := by
        rw [show 64 * (N : ℝ) ^ 3 / ((m : ℝ) * (X : ℝ)) * (1 + Real.log (N : ℝ)) =
            (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) / (m : ℝ) by ring,
          Real.sqrt_div (by positivity)]
      rw [h1, h2]
      have hA : (2 / (3 * (m : ℝ))) * (Real.sqrt (32 * (X : ℝ) / (N : ℝ)) * Real.sqrt (m : ℝ)) =
          (2 / 3 : ℝ) * Real.sqrt (32 * (X : ℝ) / (N : ℝ)) * ((1 : ℝ) / Real.sqrt (m : ℝ)) := by
        field_simp [hm_pos.ne', hsm_pos.ne']
        exact Real.sq_sqrt hm_pos.le
      have hB : (2 / (3 * (m : ℝ))) *
            (Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) / Real.sqrt (m : ℝ)) =
          (2 / 3 : ℝ) * Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) *
            ((1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
        field_simp [hm_pos.ne', hsm_pos.ne']
      have hC : (2 / (3 * (m : ℝ))) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ))) =
          (2 / 3 : ℝ) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ))) * ((1 : ℝ) / (m : ℝ)) := by
        ring
      calc
        2 / (3 * (m : ℝ)) *
            (Real.sqrt (32 * (X : ℝ) / (N : ℝ)) * Real.sqrt (m : ℝ) +
              Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) / Real.sqrt (m : ℝ) +
              Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ))))
            = (2 / (3 * (m : ℝ))) * (Real.sqrt (32 * (X : ℝ) / (N : ℝ)) * Real.sqrt (m : ℝ)) +
                (2 / (3 * (m : ℝ))) *
                  (Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) /
                    Real.sqrt (m : ℝ)) +
                (2 / (3 * (m : ℝ))) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ))) := by
              ring
        _ = _ := by rw [hA, hB, hC]
    have hT1 :
        ((2 / 3 : ℝ) * Real.sqrt (32 * (X : ℝ) / (N : ℝ))) *
            (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ)) ≤
          (Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt M)
        (show (0 : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt (32 * (X : ℝ) / (N : ℝ)) by positivity)
      have hsqrt32 : Real.sqrt (32 * (X : ℝ) / (N : ℝ)) =
          Real.sqrt 32 * ((X : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        ring
      have hsqrtM_ub : Real.sqrt (M : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) / (4 * (X : ℝ) ^ (1 / 4 : ℝ)) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc
          (M : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) := hM_le
          _ = ((N : ℝ) ^ (3 / 4 : ℝ) / (4 * (X : ℝ) ^ (1 / 4 : ℝ))) ^ 2 := by
              rw [div_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)) 2,
                ← Real.rpow_natCast ((X : ℝ) ^ (1 / 4 : ℝ)) 2,
                ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hX_pos.le]
              norm_num
      have hcomb :
          ((2 / 3 : ℝ) * Real.sqrt (32 * (X : ℝ) / (N : ℝ))) * (2 * Real.sqrt (M : ℝ)) ≤
            (Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hsqrt32]
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrtM_ub (by norm_num : (0 : ℝ) ≤ 2))
          (show (0 : ℝ) ≤ (2 / 3 : ℝ) * (Real.sqrt 32 * ((X : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) by positivity)
        refine hmul.trans_eq ?_
        have hN_pow : (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_sub hN_pos]; norm_num
        have hX_pow : (X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_sub hX_pos]; norm_num
        calc
          (2 / 3 : ℝ) * (Real.sqrt 32 * ((X : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) *
              (2 * ((N : ℝ) ^ (3 / 4 : ℝ) / (4 * (X : ℝ) ^ (1 / 4 : ℝ))))
              = (Real.sqrt 32 / 3) *
                  ((N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ)) *
                  ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = (Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
              rw [hN_pow, hX_pow]
      exact h1.trans hcomb
    have hT2 :
        ((2 / 3 : ℝ) * Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ)))) *
            (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))) ≤
          16 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three M)
        (show (0 : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) by positivity)
      refine h1.trans_eq ?_
      have hsq : Real.sqrt (64 * (N : ℝ) ^ 3 / (X : ℝ) * (1 + Real.log (N : ℝ))) =
          8 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_mul (by norm_num),
          show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_eq_rpow,
          show (N : ℝ) ^ 3 = ((N : ℝ) ^ (3 / 2 : ℝ)) ^ 2 by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le,
              show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          Real.sqrt_sq (by positivity)]
        ring
      rw [hsq]
      ring
    have hT3 :
        ((2 / 3 : ℝ) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ)))) *
            (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) ≤
          22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) * (1 + Real.log (M : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log M hM_ge1)
        (show (0 : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ))) by positivity)
      have hsq1026 : Real.sqrt 1026 ≤ 33 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsq : Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ))) =
          Real.sqrt 1026 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have hlogM_nonneg : 0 ≤ 1 + Real.log (M : ℝ) := by
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
        linarith [Real.log_nonneg this]
      have h2 : (2 / 3 : ℝ) * (Real.sqrt 1026 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ))) *
            (1 + Real.log (M : ℝ)) ≤
          (2 / 3 : ℝ) * (33 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ))) *
            (1 + Real.log (M : ℝ)) := by
        gcongr
      calc
        ((2 / 3 : ℝ) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ)))) *
            (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ))
            ≤ ((2 / 3 : ℝ) * Real.sqrt (1026 * (N : ℝ) * (1 + Real.log (N : ℝ)))) *
                (1 + Real.log (M : ℝ)) := h1
        _ = (2 / 3 : ℝ) * (Real.sqrt 1026 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ))) *
              (1 + Real.log (M : ℝ)) := by rw [hsq]
        _ ≤ (2 / 3 : ℝ) * (33 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ))) *
              (1 + Real.log (M : ℝ)) := h2
        _ = 22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) * (1 + Real.log (M : ℝ)) := by
              ring
    rw [hE_expand] at hsplit_sum
    exact hsplit_sum.trans (add_le_add (add_le_add hT1 hT2) hT3)
  have hpi_sq_ge9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
  have hsqrtM_lb : (N : ℝ) ^ (3 / 4 : ℝ) / (Real.sqrt 32 * (X : ℝ) ^ (1 / 4 : ℝ)) ≤
      Real.sqrt (M : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc
      ((N : ℝ) ^ (3 / 4 : ℝ) / (Real.sqrt 32 * (X : ℝ) ^ (1 / 4 : ℝ))) ^ 2
          = (N : ℝ) ^ (3 / 2 : ℝ) / (32 * (X : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num),
              ← Real.rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)) 2,
              ← Real.rpow_natCast ((X : ℝ) ^ (1 / 4 : ℝ)) 2,
              ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hX_pos.le]
            norm_num
      _ ≤ (M : ℝ) := hM_lb
  have htail_and_eps :
      (L : ℝ) * (ε / 2) + (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) +
          (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ)) ≤
        (2 / 3 : ℝ) * Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (L : ℝ) * (ε / 2) ≤ (N : ℝ) / (2 * Real.sqrt (M : ℝ)) := by
      dsimp [ε]
      rw [show (L : ℝ) * (1 / Real.sqrt (M : ℝ) / 2) = (L : ℝ) / (2 * Real.sqrt (M : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hL_le_N (by positivity)
    have hεM : ε * (M : ℝ) = Real.sqrt (M : ℝ) := by
      dsimp [ε]
      calc
        1 / Real.sqrt (M : ℝ) * (M : ℝ)
            = (1 / Real.sqrt (M : ℝ)) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by
              rw [Real.mul_self_sqrt hM_pos.le]
        _ = Real.sqrt (M : ℝ) := by field_simp [hsqrtM_pos.ne']
    have h2 : (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) +
          (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ)) ≤
        (N : ℝ) / (6 * Real.sqrt (M : ℝ)) := by
      have hsum_eq : (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) +
            (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ)) =
          (3 * (L : ℝ)) / (2 * Real.pi ^ 2 * (ε * (M : ℝ))) := by
        field_simp [hε_ne, hpi_ne, hM_pos.ne']
        ring
      rw [hsum_eq, hεM]
      have h3 : (3 * (L : ℝ)) / (2 * Real.pi ^ 2 * Real.sqrt (M : ℝ)) ≤
          (3 * (N : ℝ)) / (2 * 9 * Real.sqrt (M : ℝ)) := by
        refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_sq_ge9 (by norm_num))
          hsqrtM_pos.le
      refine h3.trans_eq ?_
      ring
    have hsum_N : (N : ℝ) / (2 * Real.sqrt (M : ℝ)) + (N : ℝ) / (6 * Real.sqrt (M : ℝ)) =
        (2 / 3 : ℝ) * ((N : ℝ) / Real.sqrt (M : ℝ)) := by ring
    have hdiv_ub : (N : ℝ) / Real.sqrt (M : ℝ) ≤
        Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have hinv := one_div_le_one_div_of_le (by positivity) hsqrtM_lb
      have hmul := mul_le_mul_of_nonneg_left hinv hN_pos.le
      rw [div_eq_mul_inv, ← one_div]
      refine hmul.trans_eq ?_
      have hN_pow : (N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]
        norm_num
      calc
        (N : ℝ) * (1 / ((N : ℝ) ^ (3 / 4 : ℝ) / (Real.sqrt 32 * (X : ℝ) ^ (1 / 4 : ℝ))))
            = Real.sqrt 32 * ((N : ℝ) / (N : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) := by
              rw [one_div_div]; ring
        _ = Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by rw [hN_pow]
    calc
      (L : ℝ) * (ε / 2) + (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) +
          (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ))
          = (L : ℝ) * (ε / 2) + ((L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) +
              (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ))) := by ring
      _ ≤ (N : ℝ) / (2 * Real.sqrt (M : ℝ)) + (N : ℝ) / (6 * Real.sqrt (M : ℝ)) :=
          add_le_add h1 h2
      _ = (2 / 3 : ℝ) * ((N : ℝ) / Real.sqrt (M : ℝ)) := hsum_N
      _ ≤ (2 / 3 : ℝ) * (Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_ub (by norm_num)
      _ = (2 / 3 : ℝ) * Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hsqrt32_le6 : Real.sqrt 32 ≤ 6 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcomb32 :
      (2 / 3 : ℝ) * Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          (Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) ≤
        6 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h_eq : (2 / 3 : ℝ) * Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          (Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) =
        Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by ring
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt32_le6 (by positivity))
      (by positivity)
  calc
    |∑ d ∈ Finset.Ico N (N + L), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
        ≤ (L : ℝ) * (ε / 2) +
            |∑ d ∈ Finset.Ico N (N + L), D1 ((X : ℝ) / (d : ℝ))| +
            |∑ d ∈ Finset.Ico N (N + L), D2 ((X : ℝ) / (d : ℝ))| := hsplit_err
    _ ≤ (L : ℝ) * (ε / 2) +
          ((∑ n ∈ Finset.range M, |F1 n|) + (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ))) +
          ((∑ n ∈ Finset.range M, |F2 n|) + (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ))) :=
        add_le_add (add_le_add le_rfl hS1_tail) hS2_tail
    _ = ((L : ℝ) * (ε / 2) + (L : ℝ) / (2 * ε * Real.pi ^ 2 * (M : ℝ)) +
            (L : ℝ) / (ε * Real.pi ^ 2 * (M : ℝ))) +
          ((∑ n ∈ Finset.range M, |F1 n|) + (∑ n ∈ Finset.range M, |F2 n|)) := by ring
    _ ≤ (2 / 3 : ℝ) * Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          ((Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
            16 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) +
            22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) *
              (1 + Real.log (M : ℝ))) := add_le_add htail_and_eps hmodes_le
    _ = ((2 / 3 : ℝ) * Real.sqrt 32 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
            (Real.sqrt 32 / 3) * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) +
          16 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) +
          22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) * (1 + Real.log (M : ℝ)) := by ring
    _ ≤ 6 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          16 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) +
          22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) * (1 + Real.log (M : ℝ)) :=
        add_le_add (add_le_add hcomb32 le_rfl) le_rfl

private lemma abs_sum_fract_sub_half_block_le
    (X N L : ℕ) (hX16 : 16 ^ 16 < X)
    (hN_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) ≤ (N : ℝ))
    (hL1 : 1 ≤ L) (hLN : L ≤ N) :
    |∑ d ∈ Finset.Ico N (N + L), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      6 * (N : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
        16 * ((N : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) +
        22 * Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) *
          (1 + Real.log ((Nat.floor ((N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ))) : ℕ) : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) := by positivity
    linarith
  have hN1 : 1 ≤ N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_pos
    exact lt_irrefl 0 hN_pos
  have hX1 : 1 ≤ X := by omega
  have hX_ge_pow : (2 : ℝ) ^ 64 ≤ (X : ℝ) := by
    have h1 : (16 : ℕ) ^ 16 = 2 ^ 64 := by norm_num
    rw [h1] at hX16
    exact_mod_cast hX16.le
  have hX_5_32 : (1024 : ℝ) ≤ (X : ℝ) ^ (5 / 32 : ℝ) := by
    have hpow : ((2 : ℝ) ^ 64) ^ (5 / 32 : ℝ) = 1024 := by
      rw [← Real.rpow_natCast (2 : ℝ) 64, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) hX_ge_pow (by norm_num)
  have hN_32_lb : 64 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ)) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hN_lo (by norm_num)
    have h2 : ((1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ)) ^ (3 / 2 : ℝ) =
        (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (21 / 32 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX_pos.le]
      norm_num
    have h3 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h4 : (X : ℝ) ^ (21 / 32 : ℝ) = (X : ℝ) ^ (5 / 32 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have h5 : (1 / 4 : ℝ) * (1024 * (X : ℝ) ^ (1 / 2 : ℝ)) ≤
        (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * ((X : ℝ) ^ (5 / 32 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by
      refine mul_le_mul h3 ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hX_5_32 (by positivity)
    rw [← h4, ← h2] at h5
    have h6 : (1 / 4 : ℝ) * (1024 * (X : ℝ) ^ (1 / 2 : ℝ)) = 256 * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
    linarith [show (0 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) by positivity]
  set M : ℕ := Nat.floor ((N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)))
  have hM_ge4_real : (4 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hM_ge4 : 4 ≤ M := Nat.le_floor hM_ge4_real
  have hM_ge1 : 1 ≤ M := by omega
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
    Nat.floor_le (by positivity)
  have hM_lb : (N : ℝ) ^ (3 / 2 : ℝ) / (32 * (X : ℝ) ^ (1 / 2 : ℝ)) ≤ (M : ℝ) := by
    have hlt : (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) < (M : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
    have h2M : (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) < 2 * (M : ℝ) := by linarith
    linarith [show (N : ℝ) ^ (3 / 2 : ℝ) / (32 * (X : ℝ) ^ (1 / 2 : ℝ)) =
        ((N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ))) / 2 by ring]
  have h8MX : 8 * M * X ≤ N ^ 3 := by
    have hR : (8 * M * X : ℝ) ≤ (N : ℝ) ^ 3 := by
      have h1 : ((M : ℝ) * (X : ℝ)) ≤
          ((N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ))) * (X : ℝ) :=
        mul_le_mul_of_nonneg_right hM_le hX_pos.le
      have h2 : ((N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ))) * (X : ℝ) =
          (1 / 16 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
        calc
          (N : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ)
              = (N : ℝ) ^ (3 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by
                rw [hsq]
          _ = 1 / 16 * (N : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
                (16 * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
      have h3 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / 64 := by linarith
      have h4 : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_add hN_pos,
          show (3 / 2 : ℝ) + (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h5 : (1 / 16 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) ≤
          (1 / 16 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (3 / 2 : ℝ) / 64) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h6 : (1 / 16 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (3 / 2 : ℝ) / 64) =
          (N : ℝ) ^ (3 : ℕ) / 1024 := by
        calc
          (1 / 16 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (3 / 2 : ℝ) / 64)
              = ((N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) / 1024 := by ring
          _ = (N : ℝ) ^ (3 : ℕ) / 1024 := by rw [h4]
      have h7 : (8 : ℝ) * (M : ℝ) * (X : ℝ) = 8 * ((M : ℝ) * (X : ℝ)) := by ring
      have hN3_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) := by positivity
      linarith
    exact_mod_cast hR
  exact abs_sum_fract_sub_half_block_aux X N L M hX1 hN1 hL1 hLN hM_ge4 h8MX hM_le hM_lb

private lemma sum_Ico_dyadic_split (f : ℕ → ℝ) (A : ℕ) :
    ∀ m B : ℕ, B ≤ A * 2 ^ m →
      ∑ d ∈ Finset.Ico A B, f d =
        ∑ j ∈ Finset.range m,
          ∑ d ∈ Finset.Ico (min B (A * 2 ^ j)) (min B (A * 2 ^ (j + 1))), f d := by
  intro m
  induction m with
  | zero =>
    intro B hm
    simp only [pow_zero, mul_one] at hm
    simp [Finset.Ico_eq_empty_of_le hm]
  | succ m ih =>
    intro B hm
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ d ∈ Finset.Ico A B, f d =
          ∑ d ∈ Finset.Ico A (min B (A * 2 ^ m)), f d +
            ∑ d ∈ Finset.Ico (min B (A * 2 ^ m)) B, f d := by
      rcases le_or_gt B (A * 2 ^ m) with hle | hgt
      · simp [min_eq_left hle]
      · have h1 : A ≤ A * 2 ^ m := Nat.le_mul_of_pos_right A (by positivity)
        have h2 : A ≤ min B (A * 2 ^ m) := le_min (le_trans h1 hgt.le) h1
        have h3 : min B (A * 2 ^ m) ≤ B := min_le_left _ _
        exact (Finset.sum_Ico_consecutive f h2 h3).symm
    have hfirst :
        ∑ d ∈ Finset.Ico A (min B (A * 2 ^ m)), f d =
          ∑ j ∈ Finset.range m,
            ∑ d ∈ Finset.Ico (min B (A * 2 ^ j)) (min B (A * 2 ^ (j + 1))), f d := by
      have hm' : min B (A * 2 ^ m) ≤ A * 2 ^ m := min_le_right _ _
      rw [ih (min B (A * 2 ^ m)) hm']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj1 : A * 2 ^ j ≤ A * 2 ^ m :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) hj.le)
      have hj2 : A * 2 ^ (j + 1) ≤ A * 2 ^ m :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) hj)
      have hm1 : min (min B (A * 2 ^ m)) (A * 2 ^ j) = min B (A * 2 ^ j) := by omega
      have hm2 : min (min B (A * 2 ^ m)) (A * 2 ^ (j + 1)) = min B (A * 2 ^ (j + 1)) := by omega
      rw [hm1, hm2]
    have hlast : min B (A * 2 ^ (m + 1)) = B := min_eq_left hm
    rw [hsplit, hfirst, hlast]

private lemma sum_geom_reflect_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), r ^ (k - j) ≤ 1 / (1 - r) := by
  have hrefl : ∑ j ∈ Finset.range (k + 1), r ^ (k - j) =
      ∑ i ∈ Finset.range (k + 1), r ^ i := by
    have h := Finset.sum_range_reflect (fun i ↦ r ^ i) (k + 1)
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    simp only [Nat.add_sub_cancel]
  rw [hrefl, geom_sum_eq hr1.ne (k + 1)]
  have hsub_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hnum_le : 1 - r ^ (k + 1) ≤ 1 := by
    have : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
    linarith
  have h_eq : (r ^ (k + 1) - 1) / (r - 1) = (1 - r ^ (k + 1)) / (1 - r) := by
    field_simp [sub_ne_zero.mpr hr1.ne, hsub_pos.ne']
    ring
  rw [h_eq]
  exact div_le_div_of_nonneg_right hnum_le hsub_pos.le

private lemma abs_sum_fract_sub_half_Ico_le
    (X A B : ℕ) (hX16 : 16 ^ 16 < X)
    (hA_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) ≤ (A : ℝ))
    (hB_hi : (B : ℝ) ≤ (101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :
    |∑ d ∈ Finset.Ico A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      5 * (X : ℝ) ^ (7 / 16 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  rcases le_or_gt B A with hBA | hAB
  · rw [Finset.Ico_eq_empty_of_le hBA, Finset.sum_empty, abs_zero]
    positivity
  have hA_pos_R : (0 : ℝ) < (A : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) := by positivity
    linarith
  have hA1 : 1 ≤ A := by
    by_contra h
    have hA0 : A = 0 := by omega
    rw [hA0, Nat.cast_zero] at hA_pos_R
    exact lt_irrefl 0 hA_pos_R
  have hX_ge_pow : (2 : ℝ) ^ 64 ≤ (X : ℝ) := by
    have h1 : (16 : ℕ) ^ 16 = 2 ^ 64 := by norm_num
    rw [h1] at hX16
    exact_mod_cast hX16.le
  set y : ℝ := (X : ℝ) ^ (1 / 128 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hX_pos _
  have hy_sq_ge2 : Real.sqrt 2 ≤ y := by
    have hpow : ((2 : ℝ) ^ 64) ^ (1 / 128 : ℝ) = Real.sqrt 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 64, ← Real.rpow_mul (by norm_num),
        Real.sqrt_eq_rpow]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) hX_ge_pow (by norm_num)
  have hy_ge_75 : (7 / 5 : ℝ) ≤ y := by
    have h1 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      refine Real.le_sqrt_of_sq_le ?_
      norm_num
    exact h1.trans hy_sq_ge2
  have hpoly_y : 32 * y - 31 ≤ 4 * y ^ 4 := by
    set t : ℝ := y - 7 / 5
    have ht : 0 ≤ t := sub_nonneg.mpr hy_ge_75
    have hy_eq : y = t + 7 / 5 := by dsimp [t]; ring
    rw [hy_eq]
    have h_expand : 4 * (t + 7 / 5) ^ 4 - (32 * (t + 7 / 5) - 31) =
        4 * t ^ 4 + 112 / 5 * t ^ 3 + 1176 / 25 * t ^ 2 + 1488 / 125 * t + 979 / 625 := by
      ring
    have hnn : 0 ≤ 4 * (t + 7 / 5) ^ 4 - (32 * (t + 7 / 5) - 31) := by
      rw [h_expand]; positivity
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ 128 * (y - 1) := by
    have h1 : Real.log (X : ℝ) = 128 * Real.log y := by
      have hx_eq : (X : ℝ) = y ^ (128 : ℝ) := by
        dsimp [y]
        rw [← Real.rpow_mul hX_pos.le]
        norm_num
      conv_lhs => rw [hx_eq, Real.log_rpow hy_pos]
    have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    linarith
  have hlogN_le : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (B : ℝ) →
      1 + Real.log (N : ℝ) ≤ 8 * y ^ 4 := by
    intro N hN1 hNB
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hN_ub : (N : ℝ) ≤ (101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := hNB.trans hB_hi
    have h1 : Real.log (N : ℝ) ≤ Real.log ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.log_le_log hN_pos hN_ub
    have h2 : Real.log ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) =
        Real.log (101 / 100 : ℝ) + (1 / 2 : ℝ) * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
        Real.log_rpow hX_pos]
    have h3 : Real.log (101 / 100 : ℝ) ≤ 1 := by
      have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 100 by norm_num)
      linarith
    calc
      1 + Real.log (N : ℝ)
          ≤ 1 + (Real.log (101 / 100 : ℝ) + (1 / 2 : ℝ) * Real.log (X : ℝ)) := by
            linarith [h1, h2]
      _ ≤ 1 + (1 + (1 / 2 : ℝ) * (128 * (y - 1))) := by linarith [h3, hlogX_le]
      _ = 2 * (32 * y - 31) := by ring
      _ ≤ 2 * (4 * y ^ 4) := by linarith [hpoly_y]
      _ = 8 * y ^ 4 := by ring
  have hlogM_le : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (B : ℝ) →
      1 + Real.log ((Nat.floor ((N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ))) : ℕ) : ℝ) ≤
        4 * y ^ 4 := by
    intro N hN1 hNB
    set M : ℕ := Nat.floor ((N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)))
    rcases Nat.eq_zero_or_pos M with hM0 | hM1
    · rw [hM0, Nat.cast_zero, Real.log_zero, add_zero]
      have hy1 : 1 ≤ y := by linarith
      have hy4 : 1 ≤ y ^ 4 := one_le_pow₀ hy1
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM_le_X14 : (M : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have hfl : (M : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        Nat.floor_le (by positivity)
      have hN_ub : (N : ℝ) ≤ (101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := hNB.trans hB_hi
      have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) ≤ ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hN_ub (by norm_num)
      have hpow_eq : ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
          (101 / 100 : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX_pos.le]
        norm_num
      have hc : (101 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ 16 := by
        have h1 : (101 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ (101 / 100 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (101 / 100 : ℝ) ^ (2 : ℝ) ≤ 16 := by norm_num
        exact h1.trans h2
      have hX_div : (X : ℝ) ^ (3 / 4 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_sub hX_pos]; norm_num
      calc
        (M : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) := hfl
        _ ≤ (101 / 100 : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) /
              (16 * (X : ℝ) ^ (1 / 2 : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [← hpow_eq]; exact hN32
        _ ≤ 16 * (X : ℝ) ^ (3 / 4 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (X : ℝ) ^ (3 / 4 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ) := by
            have hx12 : (X : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
            field_simp [hx12]
        _ = (X : ℝ) ^ (1 / 4 : ℝ) := hX_div
    have h1 : Real.log (M : ℝ) ≤ Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) :=
      Real.log_le_log hM_pos hM_le_X14
    rw [Real.log_rpow hX_pos] at h1
    linarith
  set k : ℕ := Nat.log 2 ((B - 1) / A)
  have hdiv_pos : 0 < (B - 1) / A := Nat.div_pos (by omega) hA1
  have hpow_le : 2 ^ k ≤ (B - 1) / A := Nat.pow_log_le_self 2 hdiv_pos.ne'
  have hlt_pow : (B - 1) / A < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hAk_lt_B : A * 2 ^ k < B := by
    have h1 : A * 2 ^ k ≤ A * ((B - 1) / A) := Nat.mul_le_mul_left A hpow_le
    have h2 : A * ((B - 1) / A) ≤ B - 1 := Nat.mul_div_le (B - 1) A
    omega
  have hB_le_Ak1 : B ≤ A * 2 ^ (k + 1) := by
    have h1 : B - 1 < A * 2 ^ (k + 1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hA1).mp hlt_pow
    omega
  have hpart := sum_Ico_dyadic_split (fun d ↦ Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)
    A (k + 1) B hB_le_Ak1
  have hblk_bound : ∀ j ∈ Finset.range (k + 1),
      |∑ d ∈ Finset.Ico (min B (A * 2 ^ j)) (min B (A * 2 ^ (j + 1))),
          (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        6 * ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          16 * (((A * 2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) *
            Real.sqrt (8 * y ^ 4) +
          22 * Real.sqrt ((A * 2 ^ j : ℕ) : ℝ) * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set Nj : ℕ := A * 2 ^ j
    have hNj_lt_B : Nj < B := by
      have hpow_j : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left A hpow_j) hAk_lt_B
    have hmin1 : min B Nj = Nj := min_eq_right hNj_lt_B.le
    set Lj : ℕ := min B (A * 2 ^ (j + 1)) - Nj
    have hmin2 : min B (A * 2 ^ (j + 1)) = Nj + Lj := by
      have hle : Nj ≤ min B (A * 2 ^ (j + 1)) := by
        refine le_min hNj_lt_B.le ?_
        exact Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    rw [hmin1, hmin2]
    have hLj1 : 1 ≤ Lj := by
      have hlt : Nj < min B (A * 2 ^ (j + 1)) := by
        refine lt_min hNj_lt_B ?_
        have hpow_lt : 2 ^ j < 2 ^ (j + 1) := by
          rw [pow_succ]
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          omega
        exact Nat.mul_lt_mul_of_pos_left hpow_lt hA1
      omega
    have hLjNj : Lj ≤ Nj := by
      have : min B (A * 2 ^ (j + 1)) ≤ 2 * Nj := by
        calc
          min B (A * 2 ^ (j + 1)) ≤ A * 2 ^ (j + 1) := min_le_right _ _
          _ = 2 * Nj := by dsimp [Nj]; rw [pow_succ]; ring
      omega
    have hNj_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) ≤ (Nj : ℝ) := by
      have hAN : A ≤ Nj := Nat.le_mul_of_pos_right A (by positivity)
      exact hA_lo.trans (by exact_mod_cast hAN)
    have hNj1 : 1 ≤ Nj := by
      have hAN : A ≤ Nj := Nat.le_mul_of_pos_right A (by positivity)
      omega
    have hNj_le_B : (Nj : ℝ) ≤ (B : ℝ) := by exact_mod_cast hNj_lt_B.le
    have hblk := abs_sum_fract_sub_half_block_le X Nj Lj hX16 hNj_lo hLj1 hLjNj
    have hlnN := hlogN_le Nj hNj1 hNj_le_B
    have hlnM := hlogM_le Nj hNj1 hNj_le_B
    have hsq_lnN : Real.sqrt (1 + Real.log (Nj : ℝ)) ≤ Real.sqrt (8 * y ^ 4) :=
      Real.sqrt_le_sqrt hlnN
    have hT2_le :
        16 * ((Nj : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (Nj : ℝ)) ≤
          16 * ((Nj : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (8 * y ^ 4) :=
      mul_le_mul_of_nonneg_left hsq_lnN (by positivity)
    have hT3_le :
        22 * Real.sqrt (Nj : ℝ) * Real.sqrt (1 + Real.log (Nj : ℝ)) *
            (1 + Real.log ((Nat.floor ((Nj : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ))) : ℕ) : ℝ)) ≤
          22 * Real.sqrt (Nj : ℝ) * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hsq_lnN (by positivity)) hlnM ?_ (by positivity)
      linarith [Real.log_natCast_nonneg (Nat.floor ((Nj : ℝ) ^ (3 / 2 : ℝ) / (16 * (X : ℝ) ^ (1 / 2 : ℝ))))]
    exact hblk.trans (add_le_add (add_le_add le_rfl hT2_le) hT3_le)
  have hNj_geom : ∀ α : ℝ, 0 < α →
      ∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ α ≤
        (B : ℝ) ^ α * ∑ j ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ α) ^ (k - j) := by
    intro α hα
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ k := by omega
    have hNj_le : ((A * 2 ^ j : ℕ) : ℝ) ≤ (B : ℝ) * (1 / 2 : ℝ) ^ (k - j) := by
      have h1 : (A * 2 ^ j) * 2 ^ (k - j) = A * 2 ^ k := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj_le]
      have h2 : ((A * 2 ^ j : ℕ) : ℝ) * (2 : ℝ) ^ (k - j) ≤ (B : ℝ) := by
        exact_mod_cast (h1.symm ▸ hAk_lt_B.le : (A * 2 ^ j) * 2 ^ (k - j) ≤ B)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - j) := by positivity
      calc
        ((A * 2 ^ j : ℕ) : ℝ) ≤ (B : ℝ) / (2 : ℝ) ^ (k - j) := (le_div_iff₀ hpow_pos).mpr h2
        _ = (B : ℝ) * (1 / 2 : ℝ) ^ (k - j) := by rw [one_div, inv_pow, div_eq_mul_inv]
    have hpow_le_rpow : ((A * 2 ^ j : ℕ) : ℝ) ^ α ≤ ((B : ℝ) * (1 / 2 : ℝ) ^ (k - j)) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hNj_le hα.le
    refine hpow_le_rpow.trans_eq ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.rpow_natCast (1 / 2 : ℝ) (k - j), ← Real.rpow_mul (by positivity),
      mul_comm ((k - j : ℕ) : ℝ) α, Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hr14_lt : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num)
  have hr14_ge : 1 / 7 ≤ 1 - (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 / 7 := by
      have h1 : (1 / 2 : ℝ) ≤ (6 / 7 : ℝ) ^ (4 : ℕ) := by norm_num
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h3 : ((6 / 7 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 6 / 7 := by
        rw [← Real.rpow_natCast (6 / 7 : ℝ) 4, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    linarith
  have hr32_lt : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num)
  have hr32_ge : 1 / 2 ≤ 1 - (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
    have hpow : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 / 2 := by
      conv_rhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hr12_lt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num)
  have hr12_ge : 1 / 4 ≤ 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 4 := by
      have h1 : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by norm_num
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h3 : ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 3 / 4 := by
        rw [← Real.rpow_natCast (3 / 4 : ℝ) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    linarith
  have hS_tri :
      |∑ d ∈ Finset.Ico A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        (6 * (X : ℝ) ^ (1 / 4 : ℝ)) *
            (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
          (16 / (X : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (8 * y ^ 4)) *
            (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) +
          (22 * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4)) *
            (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hpart]
    calc
      |∑ j ∈ Finset.range (k + 1), _|
          ≤ ∑ j ∈ Finset.range (k + 1),
              |∑ d ∈ Finset.Ico (min B (A * 2 ^ j)) (min B (A * 2 ^ (j + 1))),
                (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            (6 * ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              16 * (((A * 2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) *
                Real.sqrt (8 * y ^ 4) +
              22 * Real.sqrt ((A * 2 ^ j : ℕ) : ℝ) * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4)) :=
          Finset.sum_le_sum hblk_bound
      _ = (6 * (X : ℝ) ^ (1 / 4 : ℝ)) *
              (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
            (16 / (X : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (8 * y ^ 4)) *
              (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) +
            (22 * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4)) *
              (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum, Real.sqrt_eq_rpow]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hB14 : (B : ℝ) ^ (1 / 4 : ℝ) ≤ (101 / 100 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hB_hi (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) =
        (101 / 100 : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX_pos.le]; norm_num
    have h3 : (101 / 100 : ℝ) ^ (1 / 4 : ℝ) ≤ 101 / 100 := by
      conv_rhs => rw [← Real.rpow_one (101 / 100 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hB32 : (B : ℝ) ^ (3 / 2 : ℝ) ≤ (105 / 100 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hB_hi (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h2 : ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        (101 / 100 : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX_pos.le]; norm_num
    have h3 : (101 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ 105 / 100 := by
      have ha : (101 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ (101 / 100 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hb : (101 / 100 : ℝ) ^ (2 : ℝ) ≤ 105 / 100 := by norm_num
      exact ha.trans hb
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hB12 : (B : ℝ) ^ (1 / 2 : ℝ) ≤ (101 / 100 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hB_hi (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
        (101 / 100 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX_pos.le]; norm_num
    have h3 : (101 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 101 / 100 := by
      conv_rhs => rw [← Real.rpow_one (101 / 100 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hsqrt8y4 : Real.sqrt (8 * y ^ 4) ≤ 3 * y ^ 2 := by
    have h1 : Real.sqrt (8 * y ^ 4) = Real.sqrt 8 * y ^ 2 := by
      rw [Real.sqrt_mul (by norm_num),
        show y ^ (4 : ℕ) = (y ^ (2 : ℕ)) ^ (2 : ℕ) by ring, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hy2_ge2 : (2 : ℝ) ≤ y ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : Real.sqrt 2 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hy_sq_ge2 2
    linarith
  have hy8_ge16 : (16 : ℝ) ≤ y ^ 8 := by
    calc
      (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (y ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) hy2_ge2 4
      _ = y ^ 8 := by ring
  have hy_X_eq : ∀ a : ℕ, y ^ a = (X : ℝ) ^ ((a : ℝ) / 128 : ℝ) := by
    intro a
    dsimp [y]
    rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 128 : ℝ)) a, ← Real.rpow_mul hX_pos.le]
    ring_nf
  have hT1_final :
      (6 * (X : ℝ) ^ (1 / 4 : ℝ)) *
          (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤
        (43 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) := by
    have hg := (hNj_geom (1 / 4) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left
        ((sum_geom_reflect_le (by positivity) hr14_lt k).trans
          (one_div_le_one_div_of_le (by norm_num) hr14_ge))
        (by positivity))
    have hX38 : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX716 : (X : ℝ) ^ (3 / 8 : ℝ) * (16 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ) := by
      have h1 : (X : ℝ) ^ (3 / 8 : ℝ) * 16 ≤ (X : ℝ) ^ (3 / 8 : ℝ) * y ^ 8 :=
        mul_le_mul_of_nonneg_left hy8_ge16 (by positivity)
      refine h1.trans_eq ?_
      rw [hy_X_eq 8, ← Real.rpow_add hX_pos]
      norm_num
    have h17 : (1 : ℝ) / (1 / 7 : ℝ) = 7 := by norm_num
    calc
      (6 * (X : ℝ) ^ (1 / 4 : ℝ)) *
          (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 4 : ℝ))
          ≤ (6 * (X : ℝ) ^ (1 / 4 : ℝ)) * ((B : ℝ) ^ (1 / 4 : ℝ) * (1 / (1 / 7))) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (6 * (X : ℝ) ^ (1 / 4 : ℝ)) * ((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) * 7) := by
            rw [h17]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB14 (by norm_num))
              (by positivity)
      _ = (4242 / 100 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ (43 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
            rw [hX38]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (43 / 16 : ℝ) * ((X : ℝ) ^ (3 / 8 : ℝ) * 16) := by ring
      _ ≤ (43 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hX716 (by norm_num)
  have hT2_final :
      (16 / (X : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (8 * y ^ 4)) *
          (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
        (1 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) := by
    have hg := (hNj_geom (3 / 2) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left
        ((sum_geom_reflect_le (by positivity) hr32_lt k).trans
          (one_div_le_one_div_of_le (by norm_num) hr32_ge))
        (by positivity))
    have hX14 : (X : ℝ) ^ (3 / 4 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_sub hX_pos]; norm_num
    have hy22_ge : (2048 : ℝ) ≤ y ^ 22 := by
      have h1 : (2 : ℝ) ^ 11 ≤ (y ^ 2) ^ 11 := pow_le_pow_left₀ (by norm_num) hy2_ge2 11
      linarith [show (2 : ℝ) ^ 11 = 2048 by norm_num, show (y ^ 2) ^ 11 = y ^ 22 by ring]
    have hX716 : (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 2 * 2048 ≤ (X : ℝ) ^ (7 / 16 : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 2 * 2048 ≤ (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 2 * y ^ 22 :=
        mul_le_mul_of_nonneg_left hy22_ge (by positivity)
      refine h1.trans_eq ?_
      rw [show (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 2 * y ^ 22 = (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 24 by ring,
        hy_X_eq 24, ← Real.rpow_add hX_pos]
      norm_num
    have h3 : (16 / (X : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (8 * y ^ 4)) *
          ((B : ℝ) ^ (3 / 2 : ℝ) * (1 / (1 / 2 : ℝ))) ≤
        (16 / (X : ℝ) ^ (1 / 2 : ℝ) * (3 * y ^ 2)) *
          (((105 / 100 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) * 2) := by
      have h12 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
      rw [h12]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt8y4 (by positivity))
        (mul_le_mul_of_nonneg_right hB32 (by norm_num)) (by positivity) (by positivity)
    have h4 : (16 / (X : ℝ) ^ (1 / 2 : ℝ) * (3 * y ^ 2)) *
          (((105 / 100 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) * 2) =
        (10080 / 100 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * y ^ 2 := by ring
    calc
      (16 / (X : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (8 * y ^ 4)) *
          (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (3 / 2 : ℝ))
          ≤ (16 / (X : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (8 * y ^ 4)) *
              ((B : ℝ) ^ (3 / 2 : ℝ) * (1 / (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (10080 / 100 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) * y ^ 2 :=
            h3.trans_eq h4
      _ ≤ 128 * ((X : ℝ) ^ (1 / 4 : ℝ) * y ^ 2) := by
            rw [hX14]
            exact mul_le_mul_of_nonneg_right (by norm_num : (10080 / 100 : ℝ) ≤ 128) (by positivity)
              |>.trans_eq' (by ring)
      _ = (1 / 16 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) * y ^ 2 * 2048) := by ring
      _ ≤ (1 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hX716 (by norm_num)
  have hT3_final :
      (22 * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4)) *
          (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ≤
        (34 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) := by
    have hg := (hNj_geom (1 / 2) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left
        ((sum_geom_reflect_le (by positivity) hr12_lt k).trans
          (one_div_le_one_div_of_le (by norm_num) hr12_ge))
        (by positivity))
    have hy18_ge : (512 : ℝ) ≤ y ^ 18 := by
      calc
        (512 : ℝ) = 2 ^ 9 := by norm_num
        _ ≤ (y ^ 2) ^ 9 := pow_le_pow_left₀ (by norm_num) hy2_ge2 9
        _ = y ^ 18 := by ring
    have hX716 : (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6 * 512 ≤ (X : ℝ) ^ (7 / 16 : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6 * 512 ≤ (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6 * y ^ 18 :=
        mul_le_mul_of_nonneg_left hy18_ge (by positivity)
      refine h1.trans_eq ?_
      rw [show (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6 * y ^ 18 = (X : ℝ) ^ (1 / 4 : ℝ) * y ^ 24 by ring,
        hy_X_eq 24, ← Real.rpow_add hX_pos]
      norm_num
    have h3 : (22 * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4)) *
          ((B : ℝ) ^ (1 / 2 : ℝ) * (1 / (1 / 4 : ℝ))) ≤
        (22 * (3 * y ^ 2) * (4 * y ^ 4)) * (((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) * 4) := by
      have h14 : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
      rw [h14]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt8y4 (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right hB12 (by norm_num)) (by positivity) (by positivity)
    have h4 : (22 * (3 * y ^ 2) * (4 * y ^ 4)) * (((101 / 100 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) * 4) =
        (106656 / 100 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6) := by ring
    calc
      (22 * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4)) *
          (∑ j ∈ Finset.range (k + 1), ((A * 2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ))
          ≤ (22 * Real.sqrt (8 * y ^ 4) * (4 * y ^ 4)) *
              ((B : ℝ) ^ (1 / 2 : ℝ) * (1 / (1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (106656 / 100 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6) := h3.trans_eq h4
      _ ≤ 1088 * ((X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6) :=
            mul_le_mul_of_nonneg_right (by norm_num : (106656 / 100 : ℝ) ≤ 1088) (by positivity)
      _ = (34 / 16 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) * y ^ 6 * 512) := by ring
      _ ≤ (34 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_left hX716 (by norm_num)
  calc
    |∑ d ∈ Finset.Ico A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
        ≤ (43 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) + (1 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) +
            (34 / 16 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) :=
          hS_tri.trans (add_le_add (add_le_add hT1_final hT2_final) hT3_final)
    _ ≤ 5 * (X : ℝ) ^ (7 / 16 : ℝ) := by
          linarith [show (0 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ) by positivity]

/-- **T96.2 (Explicit All-`n` Unconditional `16 * p_n^{7/16}` Bound on `andricaDivisorFracSum`)**:
For every `n : ℕ` (with zero cutoff and zero existential constant!),
`|andricaDivisorFracSum n| ≤ 16 * (nthPrime n : ℝ) ^ (7 / 16 : ℝ)`. -/
theorem abs_andricaDivisorFracSum_le_sixteen_rpow_seven_sixteenths (n : ℕ) :
    |andricaDivisorFracSum n| ≤ 16 * (nthPrime n : ℝ) ^ (7 / 16 : ℝ) := by
  set p : ℕ := nthPrime n
  set U : ℕ := counterexampleUpper n
  set s : ℕ := Nat.sqrt p
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hterm_le_one : ∀ d : ℕ, 1 ≤ d →
      |(((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)| ≤ 1 := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hU_mod : ((U % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt U hd
    have hp_mod : ((p % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt p hd
    have hnum : |((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)| ≤ (d : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (U % d), Nat.cast_nonneg (α := ℝ) (p % d)]
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    exact hnum
  rcases le_or_gt p (16 ^ 16) with hp_le | hp_gt
  · have hsum_le_s : |andricaDivisorFracSum n| ≤ (s : ℝ) := by
      unfold andricaDivisorFracSum
      calc
        |∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1), _|
            ≤ ∑ d ∈ Finset.Icc 2 (s + 1),
                |(((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Icc 2 (s + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun d hd ↦
                hterm_le_one d (by rw [Finset.mem_Icc] at hd; omega)
        _ = ((Finset.Icc 2 (s + 1)).card : ℝ) := by simp
        _ = (s : ℝ) := by
              rw [Nat.card_Icc]
              exact_mod_cast (by omega : s + 1 + 1 - 2 = s)
    have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (p : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast Nat.sqrt_le' p
    have hp116 : (p : ℝ) ^ (1 / 16 : ℝ) ≤ 16 := by
      have h1 : (p : ℝ) ≤ (16 : ℝ) ^ (16 : ℕ) := by exact_mod_cast hp_le
      have h2 := Real.rpow_le_rpow hp_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
      refine h2.trans_eq ?_
      rw [← Real.rpow_natCast (16 : ℝ) 16, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc
      |andricaDivisorFracSum n| ≤ (s : ℝ) := hsum_le_s
      _ ≤ Real.sqrt (p : ℝ) := hs_le_sqrt
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (p : ℝ) ^ (1 / 16 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) := by
            rw [← Real.rpow_add hp_pos]; norm_num
      _ ≤ 16 * (p : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hp116 (by positivity)
  · set N0 : ℕ := Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))
    have hp_ge_pow : (2 : ℝ) ^ 64 ≤ (p : ℝ) := by
      have h1 : (16 : ℕ) ^ 16 = 2 ^ 64 := by norm_num
      rw [h1] at hp_gt
      exact_mod_cast hp_gt.le
    have hp716_ge : (2 : ℝ) ^ 28 ≤ (p : ℝ) ^ (7 / 16 : ℝ) := by
      have hpow : ((2 : ℝ) ^ 64) ^ (7 / 16 : ℝ) = (2 : ℝ) ^ 28 := by
        rw [← Real.rpow_natCast (2 : ℝ) 64, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← hpow]
      exact Real.rpow_le_rpow (by positivity) hp_ge_pow (by norm_num)
    have hN0_ge2 : 2 ≤ N0 := Nat.le_floor (by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num])
    have hN0_le_s : N0 ≤ s := by
      have h1 : (N0 : ℝ) ≤ (p : ℝ) ^ (7 / 16 : ℝ) := Nat.floor_le (by positivity)
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have h2 : (p : ℝ) ^ (7 / 16 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      have h3 : Real.sqrt (p : ℝ) < (s : ℝ) + 1 := by
        refine (Real.sqrt_lt' (by positivity)).mpr ?_
        have hlt : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
        exact_mod_cast hlt
      rw [← Real.sqrt_eq_rpow] at h2
      have hlt_R : (N0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hlt_N : N0 < s + 1 := by exact_mod_cast hlt_R
      omega
    have hIcc_eq : Finset.Icc 2 (s + 1) = Finset.Ico 2 (s + 2) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hsplit :
        andricaDivisorFracSum n =
          (∑ d ∈ Finset.Ico 2 (N0 + 1),
              (((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)) +
            (∑ d ∈ Finset.Ico (N0 + 1) (s + 2),
              (((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)) := by
      unfold andricaDivisorFracSum
      change ∑ d ∈ Finset.Icc 2 (s + 1), _ = _
      rw [hIcc_eq]
      exact (Finset.sum_Ico_consecutive _ (by omega : 2 ≤ N0 + 1) (by omega : N0 + 1 ≤ s + 2)).symm
    have hhead_le :
        |∑ d ∈ Finset.Ico 2 (N0 + 1),
            (((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)| ≤
          (p : ℝ) ^ (7 / 16 : ℝ) := by
      calc
        |∑ d ∈ Finset.Ico 2 (N0 + 1), _|
            ≤ ∑ d ∈ Finset.Ico 2 (N0 + 1),
                |(((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Ico 2 (N0 + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun d hd ↦
                hterm_le_one d (by rw [Finset.mem_Ico] at hd; omega)
        _ = ((N0 + 1 - 2 : ℕ) : ℝ) := by simp [Nat.card_Ico]
        _ ≤ (N0 : ℝ) := by exact_mod_cast (by omega : N0 + 1 - 2 ≤ N0)
        _ ≤ (p : ℝ) ^ (7 / 16 : ℝ) := Nat.floor_le (by positivity)
    have hmod_fract : ∀ (X d : ℕ), 1 ≤ d →
        ((X % d : ℕ) : ℝ) / (d : ℝ) = Int.fract ((X : ℝ) / (d : ℝ)) := by
      intro X d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      symm
      refine Int.fract_eq_iff.mpr ⟨by positivity, ?_, (X / d : ℕ), ?_⟩
      · rw [div_lt_one hd_pos]
        exact_mod_cast Nat.mod_lt X hd
      · have hdm : d * (X / d) + X % d = X := Nat.div_add_mod X d
        have hdmR : (d : ℝ) * ((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) = (X : ℝ) := by
          exact_mod_cast hdm
        rw [Int.cast_natCast]
        field_simp [hd_pos.ne']
        linarith
    have htail_eq :
        (∑ d ∈ Finset.Ico (N0 + 1) (s + 2),
            (((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)) =
          (∑ d ∈ Finset.Ico (N0 + 1) (s + 2), (Int.fract ((U : ℝ) / (d : ℝ)) - 1 / 2)) -
            (∑ d ∈ Finset.Ico (N0 + 1) (s + 2), (Int.fract ((p : ℝ) / (d : ℝ)) - 1 / 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Ico] at hd
      have hd1 : 1 ≤ d := by omega
      rw [sub_div, hmod_fract U d hd1, hmod_fract p d hd1]
      ring
    have hp_sqrt_ge : (2 : ℝ) ^ 32 ≤ Real.sqrt (p : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith [show ((2 : ℝ) ^ 32) ^ 2 = (2 : ℝ) ^ 64 by norm_num]
    have hp_le_U : p ≤ U := by
      dsimp [U]; rw [counterexampleUpper_eq]; omega
    have hU_le_2p : U ≤ 2 * p := by
      have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
      have hU_R : (U : ℝ) ≤ 2 * (p : ℝ) := by
        have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
          Nat.floor_le (by positivity)
        have hsqrt_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt hp_pos.le
        have hsqrt_ge4 : 4 ≤ Real.sqrt (p : ℝ) := by
          linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
        have h2sqrt : 1 + 2 * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          calc
            1 + 2 * Real.sqrt (p : ℝ)
                ≤ Real.sqrt (p : ℝ) + 2 * Real.sqrt (p : ℝ) := by linarith
            _ = 3 * Real.sqrt (p : ℝ) := by ring
            _ ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
            _ = (p : ℝ) := hsqrt_sq
        have hcast : (U : ℝ) = (p : ℝ) + 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast hU_eq
        linarith
      exact_mod_cast hU_R
    have hs2_le : ((s + 2 : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have hs_le : (s : ℝ) ≤ Real.sqrt (p : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        exact_mod_cast Nat.sqrt_le' p
      have h2_le : (2 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt (p : ℝ) := by
        linarith [show (200 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
      rw [← Real.sqrt_eq_rpow]
      push_cast
      linarith
    have hN0_lo_p : (1 / 2 : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (7 / 16 : ℝ))
      push_cast
      linarith [show (0 : ℝ) ≤ (p : ℝ) ^ (7 / 16 : ℝ) by positivity]
    have hp_tail := abs_sum_fract_sub_half_Ico_le p (N0 + 1) (s + 2) hp_gt hN0_lo_p hs2_le
    have hU_gt : 16 ^ 16 < U := lt_of_lt_of_le hp_gt hp_le_U
    have hU716_le : (U : ℝ) ^ (7 / 16 : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 16 : ℝ) := by
      have h1 : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 7 / 16)
      rw [Real.mul_rpow (by norm_num) hp_pos.le] at h2
      have h2_716 : (2 : ℝ) ^ (7 / 16 : ℝ) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h2.trans (mul_le_mul_of_nonneg_right h2_716 (by positivity))
    have hN0_lo_U : (1 / 2 : ℝ) * (U : ℝ) ^ (7 / 16 : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (7 / 16 : ℝ))
      push_cast
      linarith
    have hs2_le_U : ((s + 2 : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (U : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp_le_U) (by norm_num)
      linarith
    have hU_tail := abs_sum_fract_sub_half_Ico_le U (N0 + 1) (s + 2) hU_gt hN0_lo_U hs2_le_U
    have htail_abs :
        |∑ d ∈ Finset.Ico (N0 + 1) (s + 2),
            (((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)| ≤
          15 * (p : ℝ) ^ (7 / 16 : ℝ) := by
      rw [htail_eq]
      calc
        |(∑ d ∈ Finset.Ico (N0 + 1) (s + 2), (Int.fract ((U : ℝ) / (d : ℝ)) - 1 / 2)) -
            (∑ d ∈ Finset.Ico (N0 + 1) (s + 2), (Int.fract ((p : ℝ) / (d : ℝ)) - 1 / 2))|
            ≤ |∑ d ∈ Finset.Ico (N0 + 1) (s + 2), (Int.fract ((U : ℝ) / (d : ℝ)) - 1 / 2)| +
                |∑ d ∈ Finset.Ico (N0 + 1) (s + 2), (Int.fract ((p : ℝ) / (d : ℝ)) - 1 / 2)| :=
              abs_sub _ _
        _ ≤ 5 * (U : ℝ) ^ (7 / 16 : ℝ) + 5 * (p : ℝ) ^ (7 / 16 : ℝ) := add_le_add hU_tail hp_tail
        _ ≤ 5 * (2 * (p : ℝ) ^ (7 / 16 : ℝ)) + 5 * (p : ℝ) ^ (7 / 16 : ℝ) := by linarith
        _ = 15 * (p : ℝ) ^ (7 / 16 : ℝ) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)

/-- **T96.3 (Explicit Unconditional `52 * p_n^{7/16}` Short-Interval Dirichlet Divisor Theorem)**:
For every `n : ℕ` with `7 ≤ nthPrime n`, `∑_{m ∈ I_n} τ(m)` equals `H * (log p_n + 2γ)` within
`52 * p_n ^ (7 / 16)`. -/
theorem abs_sum_card_divisors_sub_mainTerm_le_fifty_two_rpow_seven_sixteenths
    {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    |(∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) -
        (andricaSpan n : ℝ) * (Real.log (nthPrime n : ℝ) + 2 * Real.eulerMascheroniConstant)| ≤
      52 * (nthPrime n : ℝ) ^ (7 / 16 : ℝ) := by
  have hbase := abs_sum_card_divisors_sub_mainTerm_le_abs_frac hp7
  have hfrac := abs_andricaDivisorFracSum_le_sixteen_rpow_seven_sixteenths n
  have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast (by omega : 1 ≤ nthPrime n)
  have hrpow1 : (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (7 / 16 : ℝ) :=
    Real.one_le_rpow hp1 (by norm_num)
  linarith

end Andrica
