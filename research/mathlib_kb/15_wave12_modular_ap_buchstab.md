# Wave 12 Mathlib & Codebase Reference — Modular AP Zero-Bridge Discharges & Depth-1 Buchstab Partition

## 1. Non-Principal Dirichlet Characters (`T47A`, `T47B`, `T47C`)

### Character Sums & Norms (`Mathlib.NumberTheory.DirichletCharacter.Orthogonality`, `MulChar.Basic`)
- `MulChar.sum_eq_zero_of_ne_one {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : ∑ a : ZMod q, χ a = 0`.
- **Unit norm bound `‖χ x‖ ≤ 1`**: For any `x : ZMod q`:
  * If `¬ IsUnit x`, `χ.map_nonunit hx : χ x = 0`, so `‖χ x‖ = 0 ≤ 1`.
  * If `hx : IsUnit x`, let `u : (ZMod q)ˣ := hx.unit`. Since `(χ u) ^ Fintype.card (ZMod q)ˣ = χ ((u ^ Fintype.card (ZMod q)ˣ : (ZMod q)ˣ)) = χ (1 : (ZMod q)ˣ) = 1` (`pow_card_eq_one`, `Units.val_pow_eq_pow_val`), taking norms gives `‖χ x‖ ^ Fintype.card (ZMod q)ˣ = 1`, hence `‖χ x‖ ≤ 1` (`Fintype.card_pos`).
- **Periodicity of `n ↦ χ n`**: `(n + q : ℕ) : ZMod q = (n : ZMod q)` (`Nat.cast_add`, `ZMod.natCast_self`, `add_zero`). Grouping `Finset.Icc 1 n` into `n / q` full blocks of length `q` (each summing to `0` via bijection `k ↦ (k : ZMod q)`) plus `Finset.Ioc (q * (n / q)) n` of cardinality `n % q < q` proves `‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ q`.

### Analytic Continuation of `entireL χ` (`hχ : χ ≠ 1`) Down to `Re s ≥ 1 / 16`
- By definition in `Andrica/GRHAnalytic.lean`, when `hχ : χ ≠ 1`, `entireL χ = DirichletCharacter.LFunction χ`, which is differentiable on all of `ℂ` (`differentiable_entireL χ`).
- On `1 < z.re`:
  * `DirichletCharacter.LFunction_eq_LSeries χ hz : DirichletCharacter.LFunction χ z = LSeries (χ ·) z`.
  * `LSeriesSummable (fun n : ℕ ↦ χ n) z` holds for `1 < z.re` by comparison with `(1 : ℕ → ℝ)` (`LSeriesSummable_of_bounded_of_one_lt_re (fun n ↦ norm_dirichletChar_le_one χ n) hz` or `Summable.of_norm_bounded`).
  * Applying `LSeries_eq_mul_integral (fun n ↦ χ n) (r := 0) le_rfl (by linarith) hS hO` (`Mathlib.NumberTheory.LSeries.SumCoeff`) gives:
    `LSeries (fun n ↦ χ n) z = z * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(z + 1))`.
- Using `mellin_differentiableAt_of_isBigO_rpow` (see `Andrica/LFunctionGrowth.lean` lines 60–110) and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on `{z : ℂ | 0 < z.re}` (`(convex_halfSpace_re_gt 0).isPreconnected`), this formula holds for **all** `0 < s.re`!
- For `1 / 16 ≤ s.re`: `‖∫ t in Set.Ioi (1 : ℝ), ...‖ ≤ q / s.re ≤ 16 * q`, so `‖entireL χ s‖ ≤ ‖s‖ * (16 * q) ≤ 17 * (q : ℝ) * (‖s‖ + 1)`.

### `Re s = 2` Möbius Lower Bound (`half_le_norm_entireL_ne_one_vertical_two`)
- Adapt `half_le_norm_entireL_one_vertical_two` in `Andrica/LFunctionGrowth.lean` (lines 170–255):
  Let `f : ArithmeticFunction ℂ := ⟨fun n ↦ if n = 0 then 0 else χ n, if_pos rfl⟩` and
  `g : ArithmeticFunction ℂ := ⟨fun n ↦ if n = 0 then 0 else χ n * (ArithmeticFunction.moebius n : ℂ), if_pos rfl⟩`.
  Because `χ` is multiplicative (`map_mul`, `map_one`), `f * g` twists `(1 : ArithmeticFunction ℂ) * μ = 1`, so `(f * g) 1 = 1` and `(f * g) n = 0` for `n ≠ 1` (`ArithmeticFunction.coe_zeta_mul_coe_moebius` or `Int.sum_divisors_moebius`). Then `LSeries_mul'` at `z = 2 + t * I` gives `LSeries f z * LSeries g z = 1`, and `‖LSeries g z‖ ≤ ∑' n : ℕ, (if n = 0 then 0 else (n : ℝ) ^ (-2 : ℝ)) ≤ 2`, proving `1 / 2 ≤ ‖entireL χ (2 + t * I)‖`.

### Quarter-Line (`Re s = 1 / 4`) Factorization & Residue Shift (`T47A`, `T47B`, `T47C`)
- Adapt `Andrica/QuarterLineExplicit.lean` (`exists_quarterLine_zero_factorization_of_rh`) almost verbatim:
  * Replace `33 * (‖s‖ + 1) ^ 2` with `17 * (q : ℝ) * (‖s‖ + 1)` (note `17 * (q : ℝ) * (5 + |t|) ≤ 17 * (q : ℝ) * (5 + |t|) ^ 2`, so `M := 17 * (q : ℝ) * (5 + |t|) ^ 2` has `1 ≤ M` for `[NeZero q]`!).
  * Under `hGRH : DirichletLNonvanishingRightOfHalf`, put `letI : Fact DirichletLNonvanishingRightOfHalf := ⟨hGRH⟩`. Then for any `w ∈ Metric.closedBall c_t (29 / 16)`, `w.re ≥ 2 - 29 / 16 = 3 / 16 > 0`. If `entireL χ w = 0` (`hχ : χ ≠ 1`), then `DirichletCharacter.LFunction χ w = 0`; since `w.re > 0`, `entireL_ne_zero_of_half_lt_re χ` rules out `w.re > 1 / 2`, and `LFunction_eq_zero_re q χ w (by linarith) (by linarith)` (`Andrica/GRHLean.lean`) directly gives `w.re = 1 / 2`!
- `Andrica/QuarterLineResidue.lean` ALREADY exports `rect_shift_logDeriv_quarter_of_factorization` for arbitrary entire `f`!
- `Andrica/QuarterLineL2.lean` ALREADY exports `norm_symSecondDiffKernel_quarter_le_min`, `norm_symSecondDiffKernel_strip_le_and_diff`, and `integral_Icc_norm_sq_trigPoly_le`!

## 2. Character Orthogonality & Modular Bridges (`T48`)
- `DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q)` (`Mathlib.NumberTheory.DirichletCharacter.Orthogonality`) where `ha : IsUnit (a : ZMod q)` comes from `(ZMod.isUnit_iff_coprime a q).mpr ha_coprime`!
- Note `n ≡ a [MOD q] ↔ (n : ZMod q) = (a : ZMod q)` (`← ZMod.natCast_eq_natCast_iff`).
- Splitting `∑ χ : DirichletCharacter ℂ q` into `χ = 1` (`Finset.add_sum_erase _ _ (Finset.mem_univ 1)`) and `χ ∈ Finset.univ.erase 1`:
  * For `χ = 1`: `(1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1`, and `(1 : DirichletCharacter ℂ q) n = if n.Coprime q then 1 else 0` (`ZMod.isUnit_iff_coprime` + `MulChar.one_apply` / `MulChar.map_nonunit`).
  * For non-coprime `n` (`¬ n.Coprime q`) with `vonMangoldt n ≠ 0`, `IsPrimePow n` gives `n = p ^ k` (`p.Prime`, `1 ≤ k`) with `p ∣ q` (`p ≤ q`). On any interval, there are at most `q * (Nat.log 2 ⌊Y⌋₊ + 1)` such prime powers, each with `vonMangoldt n ≤ Real.log q`.

## 3. Exact Depth-1 Buchstab Partition (`T49`)
- Let `p = nthPrime n`, `s = Nat.sqrt p`, `H = andricaSpan n = 1 + Nat.sqrt (4 * p)`, `U = counterexampleUpper n = p + H`.
- Since `p < (s + 1) ^ 2` (`Nat.lt_succ_sqrt p`), `(Real.sqrt p + 1) ^ 2 < ((s + 2 : ℕ) : ℝ) ^ 2`, so `U = ⌊(Real.sqrt p + 1) ^ 2⌋₊ < (s + 2) ^ 2` (`Nat.floor_lt` or `4 * p < (2 * s + 2) ^ 2` → `Nat.sqrt (4 * p) ≤ 2 * s + 1` → `p + 1 + Nat.sqrt (4 * p) ≤ (s^2 + 2*s) + 1 + (2*s + 1) = s^2 + 4*s + 2 < (s + 2)^2 = s^2 + 4*s + 4`, pure `ℕ` `nlinarith`/`omega`!).
- Therefore, no `m ≤ U` can be divisible by `q₁ * q₂` with `s + 2 ≤ q₁` and `s + 2 ≤ q₂` (`(s + 2) ^ 2 ≤ q₁ * q₂ ≤ m ≤ U < (s + 2) ^ 2`, contradiction!). In particular, if `q > s + 1` is prime and `q ∣ m` (`m ∈ counterexampleInterval n`), then `q` is the **unique** prime `> s + 1` dividing `m`, and `d := m / q` satisfies `1 ≤ d ≤ s + 1` (with `d = 1 ↔ m.Prime`).
