import Andrica.OptimalSeventeenThirtiethsWeylGateway
import Andrica.DoubleCancelShortIntervalVaughan
import Andrica.NarrowSubBandQuarticAndMidpointCosine

/-!
# Task `T201` — Unconditional `∀ θ < 17 / 30` Annihilation of Sub-`p_n^θ` `doubleCancelTypeIISum` & Super-`17/30` Gateway `3V'`

Isolated Neon proof task (`Andrica/Tasks/T201_SuperSqrtDoubleCancelTypeIIAnnihilation.lean`).
Read `Andrica/DoubleZeroBoundaryVaughanIdentity.lean` (`T136.2`: `doubleCancelMoebiusWeight_properties`),
`Andrica/DoubleCancelShortIntervalVaughan.lean` (`T140.1`–`T140.3`: `sum_abs_doubleCancelMoebiusWeight_le`,
`doubleCancelTypeIISum`, `exists_doubleCancel_pure_typeII_shortInterval_gateway`),
`Andrica/NarrowSubBandQuarticAndMidpointCosine.lean` (`T182.4`: `doubleCancelTypeIISum_split_around_subband`), and
`Andrica/OptimalSeventeenThirtiethsWeylGateway.lean` (`T180.2`: `exists_abs_sum_vonMangoldt_fract_lt_seventeen_thirtieths`) first!

Gate-0 verified with **`0` violations** (`v_id = 0` across both Andrica intervals and `100%` prime-free gaps up to `2,010,733`)
in `research/scratch/wave41_doublecancel_sawtooth_collapse.py`:

### Key Mathematical Breakthrough (`Nat.div_div_eq_div_mul` + `T136` + `T180.2`):
In `doubleCancelTypeIISum n V V_top`, for `u ∈ Finset.Ioc V K₁` with `2 * V_top * K₁ ≤ nthPrime n`:
1. Every `v ∈ Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)` satisfies `v > nthPrime n / u ≥ nthPrime n / K₁ ≥ 2 * V_top ≥ V_top`,
   so the filter `V_top ≤ v` is **100% redundant**!
2. Expanding `genVaughanBeta (doubleCancelMoebiusWeight V_top) v = ∑_{a ∈ Icc 1 (2 * V_top), a ∣ v} μ̃(a)` (`since support of μ̃ is [1, 2 * V_top]`)
   and swapping sums over `v ∈ Ioc (p_n / u) (U_n / u)` using **`Nat.div_div_eq_div_mul`** (`(X / u) / a = (X / a) / u`, ZERO `u`-dependent phase shift!):
   `∑_{v ∈ Ioc (p_n / u) (U_n / u)} β_dc(v) = ∑_{a=1}^{2 * V_top} μ̃(a) * (((U_n / a) / u : ℕ) - ((p_n / a) / u : ℕ))`!
3. Writing `((X / a) / u : ℝ) = ((X / a : ℕ) : ℝ) / (u : ℝ) - Int.fract (((X / a : ℕ) : ℝ) / (u : ℝ))` and
   `((U_n / a : ℕ) : ℝ) - ((p_n / a : ℕ) : ℝ) = (H : ℝ) / (a : ℝ) - (Int.fract ((U_n : ℝ) / a) - Int.fract ((p_n : ℝ) / a))`:
   - The `(H : ℝ) / (u : ℝ) * ∑_{a=1}^{2 * V_top} μ̃(a) / (a : ℝ)` main term **vanishes identically (`= 0`)** by `doubleCancelMoebiusWeight_properties`!
   - The `Int.fract ((U_n : ℝ) / a) - Int.fract ((p_n : ℝ) / a)` error is bounded in `|·|` by `1`, contributing at most
     `(∑_{a=1}^{2 * V_top} |μ̃(a)|) * (∑_{u ∈ Ioc V K₁} Λ(u) / u) ≤ 33 * V_top * Real.log (K₁ + 1)` (`≤ 33 * p_n^β * Real.log U_n ≪ p_n^{2 * β}`)!
   - For each `a ∈ Icc 1 (2 * V_top)`, the `u`-sum of `Λ(u) * (Int.fract (((X / a : ℕ) : ℝ) / u) - 1 / 2)` over `Ioc V K₁` (`= Icc 2 K₁ \ Icc 2 V`)
     calls `exists_abs_sum_vonMangoldt_fract_lt_seventeen_thirtieths` (`T180.2` at `θ_mid = (θ + 17 / 30) / 2 < 17 / 30`, `α_shift = 0`!)
     directly at `X' = U_n / a` and `X' = p_n / a` (`since K₁ ≤ p_n^θ ≤ (p_n / a)^{θ_mid}` whenever `β < (θ_mid - θ) / 2`)!
   - Picking `β > 0` with `β < min (1 / 2 - α) (min ((θ_mid - θ) / 2) ((1 / 2 - β_w) / 2))`, multiplying `4 * C_w * (2 * p_n)^{β_w}` by
     `∑_{a=1}^{2 * V_top} |μ̃(a)| ≤ 33 * p_n^β` gives **`O(p_n^{β + β_w}) = o(√p_n) = o(H)`**!

This **unconditionally annihilates `doubleCancelTypeIISum` all the way past `√p_n` (`including [14/30, 1/2]`!) up to `⌊p_n^θ⌋` for ANY `θ < 17 / 30`**,
collapsing `Gateway 3V` (`T140.3` / `T189.1`) purely onto the super-`17/30` range `u ∈ (⌊p_n^θ⌋, U_n]` (`Gateway 3V'`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T201.1 (Exact Integer-Quotient Sawtooth Reduction of `doubleCancel` Inner Sums)**:
Whenever `1 ≤ V_top`, `1 ≤ V`, `V ≤ K₁`, and `2 * V_top * K₁ ≤ nthPrime n`, the `V_top ≤ v` filter on `(p_n / u, U_n / u]`
is redundant and `∑_{a=1}^{2 V_top} μ̃(a) / a = 0` (`T136`) cancels `(U_n - p_n) / (a * u)` identically, bounding the
`(V, K₁]` Type-II sum by `33 * V_top * (∑_{u ∈ Ioc V K₁} Λ(u) / u)` plus the `a`-averaged `U_n / a` and `p_n / a` sawtooth sums. -/
theorem abs_sum_doubleCancel_Ioc_le_sawtooth_avg {n V V_top K₁ : ℕ}
    (hVt : 1 ≤ V_top) (hV1 : 1 ≤ V) (hVK : V ≤ K₁)
    (hmul_le : 2 * V_top * K₁ ≤ nthPrime n) :
    |∑ u ∈ Finset.Ioc V K₁,
      ArithmeticFunction.vonMangoldt u *
        ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
          genVaughanBeta (doubleCancelMoebiusWeight V_top) v| ≤
      (33 * (V_top : ℝ)) *
          (∑ u ∈ Finset.Ioc V K₁, ArithmeticFunction.vonMangoldt u / (u : ℝ)) +
        ∑ a ∈ Finset.Icc 1 (2 * V_top),
          |doubleCancelMoebiusWeight V_top a| *
            (|∑ u ∈ Finset.Ioc V K₁,
                ArithmeticFunction.vonMangoldt u *
                  (Int.fract (((counterexampleUpper n / a : ℕ) : ℝ) / (u : ℝ)) - 1 / 2)| +
              |∑ u ∈ Finset.Ioc V K₁,
                ArithmeticFunction.vonMangoldt u *
                  (Int.fract (((nthPrime n / a : ℕ) : ℝ) / (u : ℝ)) - 1 / 2)|) := by
  sorry

/-- **T201.2 (Unconditional Sub-`√p_n` Annihilation of `doubleCancelTypeIISum` Past `√p_n` Up to `∀ θ < 17 / 30`)**:
For every `0 < α < θ < 17 / 30` with `α < 1 / 2`, there exist `0 < β < 1 / 2 - α`, `0 < γ < 1 / 2`, and `C > 0`
such that the `(⌊p_n^α⌋, ⌊p_n^θ⌋]` piece of `doubleCancelTypeIISum` (`covering both (V, p_n^{14/30}] AND [p_n^{14/30}, p_n / H]
AND [p_n / H, p_n^θ]`) is `O(p_n^γ) = o(andricaSpan n)` unconditionally across all `n : ℕ`! -/
theorem exists_abs_doubleCancel_lt_seventeen_thirtieths_le_rpow
    {α θ : ℝ} (hα_pos : 0 < α) (hα_half : α < 1 / 2)
    (hα_lt_θ : α < θ) (hθ_lt : θ < 17 / 30) :
    ∃ β γ C : ℝ, 0 < β ∧ α + β < 1 / 2 ∧ 0 < γ ∧ γ < 1 / 2 ∧ 0 < C ∧
      ∀ n : ℕ,
        let V := Nat.floor ((nthPrime n : ℝ) ^ α)
        let V_top := Nat.floor ((nthPrime n : ℝ) ^ β)
        let K₁ := Nat.floor ((nthPrime n : ℝ) ^ θ)
        |∑ u ∈ Finset.Ioc V K₁,
          ArithmeticFunction.vonMangoldt u *
            ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
              genVaughanBeta (doubleCancelMoebiusWeight V_top) v| ≤
          C * (nthPrime n : ℝ) ^ γ := by
  sorry

/-- **T201.3 (Super-`17/30` Pure Type-II Endgame Gateway `3V'`)**:
Eliminates `100%` of `u ≤ ⌊p_n^θ⌋` (`∀ θ < 17 / 30`, strictly above `√p_n`!) from `Endgame Gateway 3V` (`T140.3` / `T189.1`):
controlling only the super-`17/30` range `u ∈ (⌊p_n^θ⌋, counterexampleUpper n]` (`where v = k / u < p_n^{1 - θ} ≈ p_n^{13/30}`)
by `(1 - ε) * H` unconditionally forces `AndricaAt n`! -/
theorem exists_super_seventeen_thirtieths_doubleCancel_gateway
    {θ ε : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 17 / 30) (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        let V_top := Nat.floor ((nthPrime n : ℝ) ^ β)
        let K₁ := Nat.floor ((nthPrime n : ℝ) ^ θ)
        (∑ u ∈ Finset.Ioc K₁ (counterexampleUpper n),
          ArithmeticFunction.vonMangoldt u *
            ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
              genVaughanBeta (doubleCancelMoebiusWeight V_top) v) ≤
          (1 - ε) * (andricaSpan n : ℝ) →
        AndricaAt n := by
  sorry

end Andrica
