import Andrica.FiftyThreeHundredthsCofactorGateway

/-!
# Task `T115` — Depth-2 `d = 2` (`G₁ - G₂`) Odd-Divisor-Only `(13 / 20) * H` Floor-Free Chebyshev Remainder Gateway (`3P''''`)

Isolated Neon proof task (`Andrica/Tasks/T115_OddDivisorChebyshevGateway.lean`).
Read `Andrica/AsymmetricHyperbolaGateway.lean` (`T103.1` & `T103.3`: `sum_log_Ioc_asymmetric_hyperbola_psi`, lines `405–535`),
`Andrica/FloorFreeChebyshevRemainderGateway.lean` (`T107`: lines `60–290`), and
`Andrica/FiftyThreeHundredthsCofactorGateway.lean` (`T112`: lines `2320–2582`) first!

Verified with **`0` violations across all scanned primes (`empirical max = +0.2493 H << 0.65 H`) and `D₁ = 1..10,000`**
in `research/scratch/wave25_twowing_and_depth2_hyperbola.py` and `research/scratch/wave25_gate0_t114_t117.py`:
Applies the `G₁ - G₂` depth-2 asymmetric hyperbola cancellation on `J₂ = (nthPrime n / 2, counterexampleUpper n / 2]`
to **eliminate 100% of even divisors `d ∈ [2, D₁]`** from `Gateway 3P''` (`with ZERO Real.log collar integrals and ZERO Brun–Titchmarsh`):
1. `sum_inv_two_mul_Ioc_collar_le`: Exact rational 2-sub-block collar bound (`zero Real.log`!):
   for every `1 ≤ D₁`, `∑ e ∈ Finset.Ioc (D₁ / 2) (3 * D₁ / 4), (1 : ℝ) / (2 * (e : ℝ)) ≤ 9 / 40 + 2 / (D₁ : ℝ)`.
2. `exists_half_interval_chebyshevPsiRemainder_sum_upper_of_frac`:
   Given a two-endpoint fractional von Mangoldt bound `|F_Λ(L, U; ⌊L^θ⌋)| ≤ C * L^(1/2 - δ)` (`53/100 ≤ θ < 1`, `δ > 0`,
   discharged unconditionally at `θ = 6 / 11` in `T117`!), proves the unconditional depth-2 cancellation law at `d = 2`:
   for any `ε > 0`, eventually `∑ e ∈ Finset.Icc 1 ((p_n / 2) / ⌊(p_n / 2)^θ⌋), (Δψ(U_n / (2e)) - Δψ(p_n / (2e))) ≤ ε * H`!
3. `exists_unconditional_oddDivisor_fifty_three_hundredths_floorFree_gateway_of_frac`:
   Combines `T112.6` (`(9 / 10) * H` on `Icc 2 D₁` at `D₁ = p_n / ⌊p_n^{53/100}⌋`) with `1` + `2` (`at θ = 6 / 11` or `53 / 100`,
   since `2 ^ 153 < 3 ^ 100` implies `(p_n / 2) / ⌊(p_n / 2)^θ⌋ ≤ 3 * D₁ / 4` eventually for any `θ ≥ 53 / 100`!)
   and `Chebyshev.psi_mono` on the negative collar `Ioc (D₁ / 2) E₂` (`9/10 - 9/40 - 1/40 = 13/20`) to establish the
   **Odd-Divisor-Only `(13 / 20) * H = 0.65 H` Floor-Free Chebyshev Remainder Gateway**!

Complete Proof Guide:
1. **`sum_inv_two_mul_Ioc_collar_le` (~55 lines, ZERO `Real.log`!)**:
   - Split `Finset.Ioc (D₁ / 2) (3 * D₁ / 4) = Finset.Ioc (D₁ / 2) (5 * D₁ / 8) ∪ Finset.Ioc (5 * D₁ / 8) (3 * D₁ / 4)`
     (`Disjoint`, since `D₁ / 2 ≤ 5 * D₁ / 8 ≤ 3 * D₁ / 4` by `omega`!).
   - **Sub-block 1 (`Ioc (D₁ / 2) (5 * D₁ / 8)`)**:
     * Every `e ∈ Ioc (D₁ / 2) (5 * D₁ / 8)` has `D₁ / 2 + 1 ≤ e`, so `D₁ < 2 * e` (`by omega`), hence `(D₁ : ℝ) ≤ 2 * (e : ℝ)` and `1 / (2 * (e : ℝ)) ≤ 1 / (D₁ : ℝ)`!
     * Count: `(5 * D₁ / 8 - D₁ / 2 : ℕ) ≤ D₁ / 8 + 1` (`by omega`!), so `((5 * D₁ / 8 - D₁ / 2 : ℕ) : ℝ) ≤ (D₁ : ℝ) / 8 + 1`!
     * Multiplying by `1 / (D₁ : ℝ)` gives `≤ 1 / 8 + 1 / (D₁ : ℝ)`!
   - **Sub-block 2 (`Ioc (5 * D₁ / 8) (3 * D₁ / 4)`)**:
     * Every `e ∈ Ioc (5 * D₁ / 8) (3 * D₁ / 4)` has `5 * D₁ / 8 + 1 ≤ e`, so `5 * D₁ < 8 * e` (`by omega`)!
       In `ℝ`: `(5 / 4 : ℝ) * (D₁ : ℝ) ≤ 2 * (e : ℝ)`, hence `1 / (2 * (e : ℝ)) ≤ 4 / (5 * (D₁ : ℝ))`!
     * Count: `(3 * D₁ / 4 - 5 * D₁ / 8 : ℕ) ≤ D₁ / 8 + 1` (`by omega`!), so cast is `≤ (D₁ : ℝ) / 8 + 1`!
     * Multiplying by `4 / (5 * (D₁ : ℝ))` gives `≤ ((D₁ : ℝ) / 8 + 1) * (4 / (5 * (D₁ : ℝ))) = 1 / 10 + (4 / 5) / (D₁ : ℝ) ≤ 1 / 10 + 1 / (D₁ : ℝ)`!
   - Sum: `(1 / 8 + 1 / D₁) + (1 / 10 + 1 / D₁) = 9 / 40 + 2 / (D₁ : ℝ)` (`by ring` / `linarith`)!
2. **`exists_half_interval_chebyshevPsiRemainder_sum_upper_of_frac` (~140 lines)**:
   - Let `p := nthPrime n`, `U := counterexampleUpper n`, `H := andricaSpan n` (`U = p + H`), `L₂ := p / 2`, `U₂ := U / 2`, `H₂ := U₂ - L₂`.
   - Note `2 * L₂ ≤ p ≤ 2 * L₂ + 1` and `2 * U₂ ≤ U ≤ 2 * U₂ + 1`, so `|(H₂ : ℝ) - (H : ℝ) / 2| ≤ 1` (`omega` + `push_cast`)!
   - Set `K₂ := Nat.floor ((L₂ : ℝ) ^ θ)`, `D₂' := U₂ / K₂`, `E₂ := L₂ / K₂`.
   - **Key floor-free bridge between `U / (2 * e)` and `U₂ / e`**:
     Notice `Chebyshev.psi (x) = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, Λ(k)` (`FloorFreeChebyshevRemainderGateway.lean` lines `62–75`),
     and for every `e ≥ 1`:
     `⌊(U : ℝ) / ((2 * e : ℕ) : ℝ)⌋₊ = U / (2 * e)` (`Nat.floor_div_eq_div`), while `U / (2 * e) = (U / 2) / e = U₂ / e = ⌊(U₂ : ℝ) / (e : ℝ)⌋₊` (`by rw [Nat.div_div_eq_div_mul, mul_comm]`!)!
     SAME for `p`: `⌊(p : ℝ) / ((2 * e : ℕ) : ℝ)⌋₊ = L₂ / e`!
     Therefore **`Chebyshev.psi ((U : ℝ) / ((2 * e : ℕ) : ℝ)) = Chebyshev.psi ((U₂ : ℝ) / (e : ℝ))`** AND **`Chebyshev.psi ((p : ℝ) / ((2 * e : ℕ) : ℝ)) = Chebyshev.psi ((L₂ : ℝ) / (e : ℝ))`** IDENTICALLY!!
     Consequently, for every `e ≥ 1`:
     `(Δψ(U / (2e)) - Δψ(p / (2e))) - (Δψ(U₂ / e) - Δψ(L₂ / e)) = ((H₂ : ℝ) - (H : ℝ) / 2) / (e : ℝ)`,
     whose absolute value summed over `e ∈ Finset.Icc 1 E₂` is `≤ ∑ e ∈ Icc 1 E₂, 1 / (e : ℝ) ≤ 1 + Real.log (E₂ : ℝ) ≤ 1 + Real.log (p : ℝ) = o(H)`!
   - **Now upper-bound `∑ e ∈ Finset.Icc 1 E₂, (Δψ(U₂ / e) - Δψ(L₂ / e))` via `sum_log_Ioc_asymmetric_hyperbola_psi` at `(L₂, U₂, K₂)`**:
     * Apply `sum_log_Ioc_asymmetric_hyperbola_psi (L := L₂) (U := U₂) (K := K₂)`:
       `∑ e ∈ Icc 1 D₂', (ψ(U₂ / e) - ψ(max K₂ (L₂ / e))) = (∑ m ∈ Ioc L₂ U₂, log m) - H₂ * (∑ k ∈ Icc 2 K₂, Λ(k)/k) + F_Λ(L₂, U₂; K₂)`.
     * Trivial upper bound on `log` sum: every `m ∈ Ioc L₂ U₂` has `m ≤ U₂`, so `∑ m ∈ Ioc L₂ U₂, log m ≤ (H₂ : ℝ) * Real.log (U₂ : ℝ)`!
     * **Lower** bound on Mertens + Harmonic (`the opposite half of abs_lt / abs_le in T103.3 lines 418–437!`! ):
       From `tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni` (`at ε_m := ε / 8`) and `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`:
       `(∑ k ∈ Icc 2 K₂, Λ(k)/k) + 1 + (∑ e ∈ Icc 2 D₂', 1 / (e : ℝ)) ≥ Real.log (K₂ : ℝ) + Real.log (D₂' : ℝ) - ε / 4`!
       And what is `Real.log (U₂ : ℝ) - (Real.log (K₂ : ℝ) + Real.log (D₂' : ℝ))`?!
       Since `U₂ < K₂ * (D₂' + 1) ≤ 2 * K₂ * D₂'`? Wait: `(D₂' : ℝ) * (K₂ : ℝ) ≤ U₂ < ((D₂' : ℝ) + 1) * (K₂ : ℝ) = D₂' * K₂ * (1 + 1 / D₂')`, so
       `Real.log (U₂ : ℝ) - (Real.log (K₂ : ℝ) + Real.log (D₂' : ℝ)) ≤ Real.log (1 + 1 / (D₂' : ℝ)) ≤ 1 / (D₂' : ℝ) ≤ ε / 4` (`for large D₂'`)!!
       LOOK HOW CLEAN THAT IS: `(H₂ : ℝ) * log U₂ - (H₂ : ℝ) * (Mertens + 1 + Harmonic) ≤ (ε / 2) * H₂ ≤ (ε / 4) * H`!
     * Boundary `D₂' = U₂ / K₂` vs `E₂ = L₂ / K₂`: since `θ ≥ 53 / 100 > 1 / 2`, `H₂ < K₂` eventually, so `D₂' ≤ E₂ + 1` and `max K₂ (L₂ / e) = L₂ / e` for ALL `1 ≤ e ≤ E₂` (`exact same 40-line argument as T112 lines 2350–2480`, with the optional `e = E₂ + 1` boundary term bounded by `O(p^{1/25}) = o(H)`!)!
     * Finally `|F_Λ(L₂, U₂; K₂)| ≤ C * L₂^(1/2 - δ) ≤ C * p^(1/2 - δ) = o(H)`!
3. **`exists_unconditional_oddDivisor_fifty_three_hundredths_floorFree_gateway_of_frac` (~90 lines)**:
   - Obtain `N₁` from `exists_unconditional_fifty_three_hundredths_floorFree_gateway` (`T112.6`: `(9 / 10) * H` on `Icc 2 D₁` at `D₁ = p / ⌊p^{53/100}⌋`) and `N₂` from `exists_half_interval_chebyshevPsiRemainder_sum_upper_of_frac` (`at ε = 1 / 80`).
   - Partition `Finset.Icc 2 D₁` into `(Finset.Icc 3 D₁).filter Odd` (`note 2 is not odd, so (Icc 2 D₁).filter Odd = (Icc 3 D₁).filter Odd`!) and `(Finset.Icc 2 D₁).filter (fun d ↦ ¬Odd d)` (`which is the injective image of e ∈ Finset.Icc 1 (D₁ / 2) under e ↦ 2 * e`!).
   - Show eventually `D₁ / 2 ≤ E₂` AND `E₂ ≤ 3 * D₁ / 4` (`where E₂ = (p / 2) / ⌊(p / 2)^θ⌋` at `θ = 53 / 100` — note for `θ = 53 / 100`:
     * `E₂ ≈ 2^{-47/100} * D₁`: since `2 ^ 47 > 1` (`in fact 2^{-47/100} > 1 / 2` because `(1 / 2)^{100} = 1 / 2^{100} < 1 / 2^{47}`!), `(1 / 2) * D₁ < E₂` eventually, so `D₁ / 2 ≤ E₂`!
     * And since `(3 / 4 : ℝ) ^ (100 : ℕ) > (1 / 2 : ℝ) ^ (47 : ℕ)` (`⇔ 2 ^ 153 < 3 ^ 100`, proved in 1 line by `norm_num`!), `2^{-47/100} < 3 / 4` (`say ≤ 73 / 100` since `2 ^ 153 * 100 ^ 100`... even simpler: prove `(2 : ℝ) ^ (-47 / 100 : ℝ) ≤ 73 / 100` by raising both sides to power `100 : ℕ` via `norm_num`: `100 ^ 100 < 2 ^ 47 * 73 ^ 100` by `norm_num`!!), so eventually `E₂ ≤ 3 * D₁ / 4`!).
   - Rewrite `∑ e ∈ Icc 1 (D₁ / 2), f(2 * e) = (∑ e ∈ Icc 1 E₂, f(2 * e)) - (∑ e ∈ Ioc (D₁ / 2) E₂, f(2 * e))`:
     * First term `≤ (1 / 80) * H`!
     * For each `e ∈ Ioc (D₁ / 2) E₂` (`⊆ Ioc (D₁ / 2) (3 * D₁ / 4)`): `-f(2 * e) = H / (2 * e) - (ψ(U / (2e)) - ψ(p / (2e))) ≤ H / (2 * e)` (`by Chebyshev.psi_mono`, ZERO BT!), so
       `-∑ e ∈ Ioc (D₁ / 2) E₂, f(2 * e) ≤ H * ∑ e ∈ Ioc (D₁ / 2) (3 * D₁ / 4), 1 / (2 * e) ≤ H * (9 / 40 + 2 / D₁) ≤ (9 / 40 + 1 / 80) * H = (19 / 80) * H` (`once 160 ≤ D₁`)!
   - Thus `even_sum ≤ (1 / 80 + 19 / 80) * H = (1 / 4) * H`, so `odd_sum ≤ (13 / 20) * H ⟹ odd_sum + even_sum ≤ (13 / 20 + 1 / 4) * H = (9 / 10) * H ⟹ AndricaAt n`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T115.1 (Log-Free Rational 2-Block Collar Harmonic Bound)**:
For every `1 ≤ D₁`, `∑_{e ∈ Ioc (D₁/2) (3 D₁/4)} 1 / (2 e) ≤ 9 / 40 + 2 / D₁` (proved purely algebraically with zero `Real.log`). -/
theorem sum_inv_two_mul_Ioc_collar_le {D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    (∑ e ∈ Finset.Ioc (D₁ / 2) (3 * D₁ / 4), (1 : ℝ) / (2 * (e : ℝ))) ≤
      9 / 40 + 2 / (D₁ : ℝ) := by
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  have hIoc_eq :
      Finset.Ioc (D₁ / 2) (3 * D₁ / 4) =
        Finset.Ioc (D₁ / 2) (5 * D₁ / 8) ∪ Finset.Ioc (5 * D₁ / 8) (3 * D₁ / 4) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Ioc (D₁ / 2) (5 * D₁ / 8)) (Finset.Ioc (5 * D₁ / 8) (3 * D₁ / 4)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  rw [hIoc_eq, Finset.sum_union hdisj]
  have hdiv8 : ((D₁ / 8 : ℕ) : ℝ) ≤ (D₁ : ℝ) / 8 := by
    have hnat : (8 * (D₁ / 8) : ℕ) ≤ D₁ := Nat.mul_div_le D₁ 8
    have hR : (8 : ℝ) * ((D₁ / 8 : ℕ) : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hnat
    linarith
  have hblock1 :
      (∑ e ∈ Finset.Ioc (D₁ / 2) (5 * D₁ / 8), (1 : ℝ) / (2 * (e : ℝ))) ≤
        1 / 8 + 1 / (D₁ : ℝ) := by
    have hsum_le :
        (∑ e ∈ Finset.Ioc (D₁ / 2) (5 * D₁ / 8), (1 : ℝ) / (2 * (e : ℝ))) ≤
          ∑ _e ∈ Finset.Ioc (D₁ / 2) (5 * D₁ / 8), (1 : ℝ) / (D₁ : ℝ) := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [Finset.mem_Ioc] at he
      have hle : (D₁ : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast (by omega : D₁ ≤ 2 * e)
      exact one_div_le_one_div_of_le hD₁_pos hle
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_le
    have hcard : 5 * D₁ / 8 - D₁ / 2 ≤ D₁ / 8 + 1 := by omega
    have hcard_R : ((5 * D₁ / 8 - D₁ / 2 : ℕ) : ℝ) ≤ (D₁ : ℝ) / 8 + 1 := by
      have : ((5 * D₁ / 8 - D₁ / 2 : ℕ) : ℝ) ≤ ((D₁ / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at this
      linarith
    have hmul :
        ((5 * D₁ / 8 - D₁ / 2 : ℕ) : ℝ) * ((1 : ℝ) / (D₁ : ℝ)) ≤
          ((D₁ : ℝ) / 8 + 1) * ((1 : ℝ) / (D₁ : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_R (by positivity)
    have hcalc : ((D₁ : ℝ) / 8 + 1) * ((1 : ℝ) / (D₁ : ℝ)) = 1 / 8 + 1 / (D₁ : ℝ) := by
      field_simp [hD₁_pos.ne']
    linarith
  have hblock2 :
      (∑ e ∈ Finset.Ioc (5 * D₁ / 8) (3 * D₁ / 4), (1 : ℝ) / (2 * (e : ℝ))) ≤
        1 / 10 + 1 / (D₁ : ℝ) := by
    have hsum_le :
        (∑ e ∈ Finset.Ioc (5 * D₁ / 8) (3 * D₁ / 4), (1 : ℝ) / (2 * (e : ℝ))) ≤
          ∑ _e ∈ Finset.Ioc (5 * D₁ / 8) (3 * D₁ / 4), (4 : ℝ) / (5 * (D₁ : ℝ)) := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [Finset.mem_Ioc] at he
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h58 : (5 : ℝ) * (D₁ : ℝ) ≤ 8 * (e : ℝ) := by exact_mod_cast (by omega : 5 * D₁ ≤ 8 * e)
      linarith
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_le
    have hcard : 3 * D₁ / 4 - 5 * D₁ / 8 ≤ D₁ / 8 + 1 := by omega
    have hcard_R : ((3 * D₁ / 4 - 5 * D₁ / 8 : ℕ) : ℝ) ≤ (D₁ : ℝ) / 8 + 1 := by
      have : ((3 * D₁ / 4 - 5 * D₁ / 8 : ℕ) : ℝ) ≤ ((D₁ / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at this
      linarith
    have hmul :
        ((3 * D₁ / 4 - 5 * D₁ / 8 : ℕ) : ℝ) * ((4 : ℝ) / (5 * (D₁ : ℝ))) ≤
          ((D₁ : ℝ) / 8 + 1) * ((4 : ℝ) / (5 * (D₁ : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard_R (by positivity)
    have hcalc : ((D₁ : ℝ) / 8 + 1) * ((4 : ℝ) / (5 * (D₁ : ℝ))) = 1 / 10 + 4 / (5 * (D₁ : ℝ)) := by
      field_simp [hD₁_pos.ne']
      ring
    have h45 : 4 / (5 * (D₁ : ℝ)) ≤ 1 / (D₁ : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hD₁_pos]
      linarith
    linarith
  have htwo_div : (2 : ℝ) / (D₁ : ℝ) = 1 / (D₁ : ℝ) + 1 / (D₁ : ℝ) := by ring
  linarith [hblock1, hblock2, htwo_div]

/-- **T115.2 (Depth-2 `d = 2` Half-Interval Chebyshev Remainder Vanishing Law)**:
Given a general two-endpoint von Mangoldt fractional bound at exponent `53 / 100`, the `d = 2` hyperbola sum
`G₂(n) = ∑_{e=1}^{(p_n/2) / ⌊(p_n/2)^{53/100}⌋} (Δψ(U_n / (2e)) - Δψ(p_n / (2e)))` satisfies `G₂(n) ≤ ε * H` eventually
for every `ε > 0` (100% Mertens + harmonic main-term cancellation!). -/
private lemma psi_Ioc_sub_t115 {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) := by
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
  have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
  rw [hsdiff] at h
  rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
  linarith

private lemma abs_cofactor_Icc_one_sub_chebyshevPsiRemainder_le
    {L U : ℕ} (hL : (16 : ℝ) ^ (100 : ℝ) ≤ (L : ℝ)) (hLU : L ≤ U)
    (hH_le : ((U - L : ℕ) : ℝ) ≤ 3 * Real.sqrt (L : ℝ)) :
    |(∑ d ∈ Finset.Icc 1 (U / Nat.floor ((L : ℝ) ^ (53 / 100 : ℝ))),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((L : ℝ) ^ (53 / 100 : ℝ))) (L / d) : ℕ) : ℝ)) -
          ((U - L : ℕ) : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc 1 (L / Nat.floor ((L : ℝ) ^ (53 / 100 : ℝ))),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))))| ≤
      600 * (L : ℝ) ^ (1 / 25 : ℝ) := by
  set H := U - L
  set K := Nat.floor ((L : ℝ) ^ (53 / 100 : ℝ))
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL
  have hL1_le : (1 : ℝ) ≤ (L : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hL_3_100 : (16 : ℝ) ≤ (L : ℝ) ^ (3 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 3 / 100)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 3)
    linarith
  have hL_sqrt_ge16 : (16 : ℝ) ≤ Real.sqrt (L : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have h1 := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (50 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 50)
    linarith
  have hL_53_eq : (L : ℝ) ^ (53 / 100 : ℝ) = (L : ℝ) ^ (3 / 100 : ℝ) * Real.sqrt (L : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
    norm_num
  have hL_53_ge : 16 * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ (53 / 100 : ℝ) := by
    rw [hL_53_eq]
    exact mul_le_mul_of_nonneg_right hL_3_100 (Real.sqrt_nonneg _)
  have hH_lt_K : H < K := by
    have hlt_fl : (L : ℝ) ^ (53 / 100 : ℝ) - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one ((L : ℝ) ^ (53 / 100 : ℝ))
      linarith
    have hR : (H : ℝ) < (K : ℝ) := by linarith
    exact Nat.cast_lt.mp hR
  have hK_pos : 0 < K := by
    have hR : (0 : ℝ) < (K : ℝ) := by
      have := Nat.lt_floor_add_one ((L : ℝ) ^ (53 / 100 : ℝ))
      linarith
    exact Nat.cast_pos.mp hR
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpow : (K : ℝ) ≤ (L : ℝ) ^ (53 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hL_pos.le _)
  have hU_eq : U = L + H := by omega
  have hL_div_le_U_div : L / K ≤ U / K := Nat.div_le_div_right hLU
  have hU_div_le : U / K ≤ L / K + 1 := by
    have hL_lt : L < K * (L / K + 1) := Nat.lt_mul_div_succ L hK_pos
    have hU_lt : U < (L / K + 2) * K := by
      have : U < L + K := by omega
      nlinarith
    have hdiv_lt : U / K < L / K + 2 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hU_lt
    omega
  have hL_div_K_ge2 : 2 ≤ L / K := by
    have hL47_ge : (16 : ℝ) ≤ (L : ℝ) ^ (47 / 100 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 47 / 100)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (47 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 47)
      linarith
    have hL_div_ge : (L : ℝ) ^ (47 / 100 : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
      have h1 : (L : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) ≤ (L : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_left hL_pos.le hK_pos_R hK_le_rpow
      have h2 : (L : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) = (L : ℝ) ^ (47 / 100 : ℝ) := by
        rw [show (L : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) =
            (L : ℝ) ^ (1 : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hL_pos]
        norm_num
      linarith
    have h3K_le_L_R : (3 : ℝ) * (K : ℝ) ≤ (L : ℝ) := by
      have : (3 : ℝ) ≤ (L : ℝ) / (K : ℝ) := by linarith
      exact (le_div_iff₀ hK_pos_R).mp this
    have h3K_le_L : 3 * K ≤ L := by exact_mod_cast h3K_le_L_R
    have h3_le : 3 ≤ L / K := (Nat.le_div_iff_mul_le hK_pos).mpr (by linarith)
    omega
  have hcongr :
      (∑ d ∈ Finset.Icc 1 (L / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) =
      (∑ d ∈ Finset.Icc 1 (L / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hK_le_Ld : K ≤ L / d := by
      have hdK : d * K ≤ L := (Nat.le_div_iff_mul_le hK_pos).mp hd.2
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
    rw [max_eq_right hK_le_Ld]
    have hdiff := psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff (by omega : 1 ≤ d) hLU
    exact hdiff
  have hsplit : U / K = L / K ∨ U / K = L / K + 1 := by omega
  rcases hsplit with heq | hsucc
  · rw [heq, hcongr, sub_self, abs_zero]
    positivity
  · set dstar := L / K + 1
    have hIcc_eq : Finset.Icc 1 (U / K) = insert dstar (Finset.Icc 1 (L / K)) := by
      rw [hsucc]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdstar_not_mem : dstar ∉ Finset.Icc 1 (L / K) := by
      simp only [Finset.mem_Icc, dstar]
      omega
    rw [hIcc_eq, Finset.sum_insert hdstar_not_mem, hcongr, add_sub_cancel_right]
    set M := max K (L / dstar)
    have hdstar_pos : 0 < dstar := by omega
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith)
    have hL_le_Ud : L / dstar ≤ U / dstar := Nat.div_le_div_right hLU
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hL_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (L / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub_t115 hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hU_le_2L : U ≤ 2 * L := by
      have hK_le_L : K ≤ L := by
        have hL_le_K : (K : ℝ) ≤ (L : ℝ) := by
          have : (L : ℝ) ^ (53 / 100 : ℝ) ≤ (L : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hL1_le (by norm_num : (53 / 100 : ℝ) ≤ 1)
          linarith
        exact_mod_cast hL_le_K
      omega
    have hlog_U : Real.log (U : ℝ) ≤ 200 * (L : ℝ) ^ (1 / 100 : ℝ) := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by
        have : 1 ≤ L := by exact_mod_cast hL1_le
        exact_mod_cast (by omega : 0 < U)
      have hU_le_R : (U : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hU_le_2L
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (L : ℝ)) := Real.log_le_log hU_pos hU_le_R
      have h2 : Real.log (2 * (L : ℝ)) = 100 * Real.log ((2 * (L : ℝ)) ^ (1 / 100 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]
        ring
      have h3 : Real.log ((2 * (L : ℝ)) ^ (1 / 100 : ℝ)) ≤ (2 * (L : ℝ)) ^ (1 / 100 : ℝ) :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (L : ℝ)) ^ (1 / 100 : ℝ) =
          (2 : ℝ) ^ (1 / 100 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ) :=
        Real.mul_rpow (by norm_num) hL_pos.le
      have h5 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 100 : ℝ) ≤ 1)
      nlinarith [Real.rpow_nonneg hL_pos.le (1 / 100 : ℝ)]
    have hdstar_ge : (L : ℝ) ^ (47 / 100 : ℝ) ≤ (dstar : ℝ) := by
      have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
      have hL_lt_Kd_R : (L : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hL_lt_Kd
      have h1 : (L : ℝ) / (K : ℝ) < (dstar : ℝ) := (div_lt_iff₀ hK_pos_R).mpr (by linarith)
      have h2 : (L : ℝ) ^ (47 / 100 : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
        have ha : (L : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) ≤ (L : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hK_pos_R hK_le_rpow
        have hb : (L : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) = (L : ℝ) ^ (47 / 100 : ℝ) := by
          rw [show (L : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) =
              (L : ℝ) ^ (1 : ℝ) / (L : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hL_pos]
          norm_num
        linarith
      linarith
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ 3 * (L : ℝ) ^ (3 / 100 : ℝ) := by
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      have hL47_pos : (0 : ℝ) < (L : ℝ) ^ (47 / 100 : ℝ) := Real.rpow_pos_of_pos hL_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (3 * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (47 / 100 : ℝ) :=
        div_le_div₀ (by positivity) hH_le hL47_pos hdstar_ge
      have h2 : (3 * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (47 / 100 : ℝ) = 3 * (L : ℝ) ^ (3 / 100 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hL_pos]
        norm_num
      linarith
    have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
      have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
      have hmul_le : (U / dstar - K) * dstar ≤ H := by
        have h1 : (U / dstar - K) * dstar = (U / dstar) * dstar - K * dstar :=
          Nat.sub_mul (U / dstar) K dstar
        have h2 : (U / dstar) * dstar ≤ U := Nat.div_mul_le_self U dstar
        omega
      have hsub_le : U / dstar - M ≤ U / dstar - K := Nat.sub_le_sub_left hK_le_M _
      have hmul_le_R : ((U / dstar - M : ℕ) : ℝ) * (dstar : ℝ) ≤ (H : ℝ) := by
        have h_nat : (U / dstar - M) * dstar ≤ H :=
          le_trans (Nat.mul_le_mul_right dstar hsub_le) hmul_le
        exact_mod_cast h_nat
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      exact (le_div_iff₀ hdstar_pos_R).mpr hmul_le_R
    have hpsi_le : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) ≤
        600 * (L : ℝ) ^ (1 / 25 : ℝ) := by
      rw [hpsi_eq]
      have hsum_le :
          (∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k) ≤
            ∑ _k ∈ Finset.Ioc M (U / dstar), Real.log (U : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ioc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le_U : (k : ℝ) ≤ (U : ℝ) := by
          have : k ≤ U := le_trans hk.2 (Nat.div_le_self U dstar)
          exact_mod_cast this
        exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hk_pos hk_le_U)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_le
      have hU1 : 1 ≤ U := by
        have : 1 ≤ L := by exact_mod_cast hL1_le
        omega
      have h1 : ((U / dstar - M : ℕ) : ℝ) * Real.log (U : ℝ) ≤
          (3 * (L : ℝ) ^ (3 / 100 : ℝ)) * (200 * (L : ℝ) ^ (1 / 100 : ℝ)) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        exact Real.log_nonneg (by exact_mod_cast hU1)
      have h2 : (3 * (L : ℝ) ^ (3 / 100 : ℝ)) * (200 * (L : ℝ) ^ (1 / 100 : ℝ)) =
          600 * (L : ℝ) ^ (1 / 25 : ℝ) := by
        rw [show (3 * (L : ℝ) ^ (3 / 100 : ℝ)) * (200 * (L : ℝ) ^ (1 / 100 : ℝ)) =
            600 * ((L : ℝ) ^ (3 / 100 : ℝ) * (L : ℝ) ^ (1 / 100 : ℝ)) by ring,
          ← Real.rpow_add hL_pos]
        norm_num
      linarith
    have hL_3_le_25 : (L : ℝ) ^ (3 / 100 : ℝ) ≤ (L : ℝ) ^ (1 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1_le (by norm_num)
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- **T115.2 (Depth-2 `d = 2` Half-Interval Chebyshev Remainder Vanishing Law)**:
Given a general two-endpoint von Mangoldt fractional bound at exponent `53 / 100`, the `d = 2` hyperbola sum
`G₂(n) = ∑_{e=1}^{(p_n/2) / ⌊(p_n/2)^{53/100}⌋} (Δψ(U_n / (2e)) - Δψ(p_n / (2e)))` satisfies `G₂(n) ≤ ε * H` eventually
for every `ε > 0` (100% Mertens + harmonic main-term cancellation!). -/
theorem exists_half_interval_chebyshevPsiRemainder_sum_upper_of_frac
    {δ : ℝ} (hδ : 0 < δ)
    (hfrac_gen : ∃ C : ℝ, 0 < C ∧ ∀ L U : ℕ, 1 ≤ L → L ≤ U → U ≤ 2 * L →
      |∑ k ∈ Finset.Icc 2 (Nat.floor ((L : ℝ) ^ (53 / 100 : ℝ))),
        ArithmeticFunction.vonMangoldt k *
          ((((U % k : ℕ) : ℝ) - ((L % k : ℕ) : ℝ)) / (k : ℝ))| ≤
        C * (L : ℝ) ^ (1 / 2 - δ : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ e ∈ Finset.Icc 1
          ((nthPrime n / 2) / Nat.floor (((nthPrime n / 2 : ℕ) : ℝ) ^ (53 / 100 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((2 * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / ((2 * e : ℕ) : ℝ)))) ≤
        ε * (andricaSpan n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := hfrac_gen
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (ε / 16 : ℝ) (by positivity)
  obtain ⟨D_m, hD_m⟩ := hmert_tend
  set D₀ : ℕ := max D_m (max 16 (Nat.ceil (16 / ε) + 2))
  have hMert_lower : ∀ K' D' : ℕ, D₀ ≤ K' → D₀ ≤ D' →
      Real.log (K' : ℝ) + Real.log (D' : ℝ) - ε / 8 ≤
        (∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 1 D', (1 : ℝ) / (d : ℝ)) := by
    intro K' D' hK' hD'
    have hK'_ge_Dm : D_m ≤ K' := le_trans (le_max_left _ _) hK'
    have hD'_ge_ceil : Nat.ceil (16 / ε) + 2 ≤ D' :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD'
    have hD'_ge1 : 1 ≤ D' := by omega
    have h1 := hD_m K' hK'_ge_Dm
    rw [Real.dist_eq] at h1
    have h1' := (abs_lt.mp h1).1
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD'_ge1
    have h2' := (abs_le.mp h2).1
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
    have hceil_le : (16 / ε : ℝ) ≤ (D' : ℝ) := by
      have h16 : (16 / ε : ℝ) ≤ (Nat.ceil (16 / ε) : ℝ) := Nat.le_ceil _
      have hD'_cast : ((Nat.ceil (16 / ε) : ℕ) : ℝ) ≤ (D' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (16 / ε) ≤ D')
      linarith
    have hinv_le : 1 / (D' : ℝ) ≤ ε / 16 := by
      have h16_eq : 1 / (ε / 16) = 16 / ε := by ring
      exact (one_div_le hD'_pos (by positivity)).mpr (by linarith)
    linarith
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hL2_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hp_atTop (2 * B + 2)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := hM n hn
    have h2 : (nthPrime n : ℝ) ≤ 2 * ((nthPrime n / 2 : ℕ) : ℝ) + 1 := by
      have : nthPrime n ≤ 2 * (nthPrime n / 2) + 1 := by omega
      exact_mod_cast this
    linarith
  have hL2_47_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 2 : ℕ) : ℝ) ^ (47 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 100)).comp hL2_atTop
  have hL2_delta_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 2 : ℕ) : ℝ) ^ δ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp hL2_atTop
  have hp_38_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 8 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hp_atTop
  have hp_2350_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (23 / 50 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23 / 50)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ^ (100 : ℝ) ≤ ((nthPrime n / 2 : ℕ) : ℝ) ∧
      (D₀ : ℝ) + 1 ≤ ((nthPrime n / 2 : ℕ) : ℝ) ^ (47 / 100 : ℝ) ∧
      2 * C / ε ≤ ((nthPrime n / 2 : ℕ) : ℝ) ^ δ ∧
      32 / ε + 12 / ε ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) ∧
      1200 / ε ≤ (nthPrime n : ℝ) ^ (23 / 50 : ℝ) :=
    (hL2_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))).and
      ((hL2_47_atTop.eventually_ge_atTop ((D₀ : ℝ) + 1)).and
        ((hL2_delta_atTop.eventually_ge_atTop (2 * C / ε)).and
          ((hp_38_atTop.eventually_ge_atTop (32 / ε + 12 / ε)).and
            (hp_2350_atTop.eventually_ge_atTop (1200 / ε)))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨hL2_16, hL2_47_ge, hL2_delta_ge, hp_38_ge, hp_2350_ge⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set L₂ := p / 2
  set U₂ := U / 2
  set H₂ := U₂ - L₂
  set K₂ := Nat.floor ((L₂ : ℝ) ^ (53 / 100 : ℝ))
  set E₂ := L₂ / K₂
  set D₂' := U₂ / K₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 2 ≤ p := two_le_nthPrime n
    exact_mod_cast (by omega : 0 < p)
  have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := lt_of_lt_of_le (by positivity) hL2_16
  have hL2_ge1_R : (1 : ℝ) ≤ (L₂ : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hL2_ge1 : 1 ≤ L₂ := by exact_mod_cast hL2_ge1_R
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hL2_le_U2 : L₂ ≤ U₂ := Nat.div_le_div_right hp_le_U
  have hL2_le_p : L₂ ≤ p := Nat.div_le_self p 2
  have hL2_le_p_R : (L₂ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hL2_le_p
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith [Real.sqrt_pos.mpr hp_pos]
  have hH2_diff : |(H₂ : ℝ) - (H : ℝ) / 2| ≤ 1 := by
    have hnat1 : H ≤ 2 * H₂ + 1 := by omega
    have hnat2 : 2 * H₂ ≤ H + 1 := by omega
    have hR1 : (H : ℝ) ≤ 2 * (H₂ : ℝ) + 1 := by exact_mod_cast hnat1
    have hR2 : 2 * (H₂ : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hnat2
    rw [abs_le]
    constructor <;> linarith
  have hH2_le_23_H : (H₂ : ℝ) ≤ (2 / 3 : ℝ) * (H : ℝ) := by
    have hp_ge_100 : 100 ≤ p := by
      have : (100 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := by
        have h1 : (16 : ℝ) ^ (2 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith [show (100 : ℝ) ≤ (16 : ℝ) ^ (2 : ℝ) by norm_num]
      have hL2_ge : (100 : ℝ) ≤ (L₂ : ℝ) := by linarith
      have : 100 ≤ L₂ := by exact_mod_cast hL2_ge
      omega
    have hsqrt_ge_10 : 10 ≤ Real.sqrt (p : ℝ) := by
      have : (10 : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : 100 ≤ p)
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using Real.sqrt_le_sqrt this
    have hH_ge_20 : 20 ≤ (H : ℝ) := by linarith [hH_bounds.1]
    linarith [(abs_le.mp hH2_diff).2]
  have hH2_le_3sqrt : (H₂ : ℝ) ≤ 3 * Real.sqrt (L₂ : ℝ) := by
    have hp_le_3L2 : (p : ℝ) ≤ 3 * (L₂ : ℝ) := by
      have : p ≤ 3 * L₂ := by omega
      exact_mod_cast this
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (L₂ : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (3 * (L₂ : ℝ)) := Real.sqrt_le_sqrt hp_le_3L2
      have h2 : Real.sqrt (3 * (L₂ : ℝ)) = Real.sqrt 3 * Real.sqrt (L₂ : ℝ) :=
        Real.sqrt_mul (by norm_num) (L₂ : ℝ)
      have h3 : Real.sqrt 3 ≤ 2 := by
        have : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt this
      nlinarith [Real.sqrt_nonneg (L₂ : ℝ)]
    have hL2_sqrt_ge16 : 16 ≤ Real.sqrt (L₂ : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 := Real.rpow_le_rpow (by positivity) hL2_16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (50 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 50)
      linarith
    linarith [(abs_le.mp hH2_diff).2, hH_bounds.2]
  have hK2_ge_D0 : D₀ ≤ K₂ := by
    have h47_le_53 : (L₂ : ℝ) ^ (47 / 100 : ℝ) ≤ (L₂ : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL2_ge1_R (by norm_num)
    have hfl := Nat.lt_floor_add_one ((L₂ : ℝ) ^ (53 / 100 : ℝ))
    have hR : (D₀ : ℝ) < (K₂ : ℝ) := by linarith
    exact (Nat.cast_lt.mp hR).le
  have hK2_pos : 0 < K₂ := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK2_pos_R : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast hK2_pos
  have hK2_le_rpow : (K₂ : ℝ) ≤ (L₂ : ℝ) ^ (53 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hL2_pos.le _)
  have hD2'_ge_D0 : D₀ ≤ D₂' := by
    have h1 : (L₂ : ℝ) / (K₂ : ℝ) ≤ (U₂ : ℝ) / (K₂ : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hL2_le_U2) hK2_pos_R.le
    have h2 : (L₂ : ℝ) ^ (47 / 100 : ℝ) ≤ (L₂ : ℝ) / (K₂ : ℝ) := by
      have ha : (L₂ : ℝ) / (L₂ : ℝ) ^ (53 / 100 : ℝ) ≤ (L₂ : ℝ) / (K₂ : ℝ) :=
        div_le_div_of_nonneg_left hL2_pos.le hK2_pos_R hK2_le_rpow
      have hb : (L₂ : ℝ) / (L₂ : ℝ) ^ (53 / 100 : ℝ) = (L₂ : ℝ) ^ (47 / 100 : ℝ) := by
        rw [show (L₂ : ℝ) / (L₂ : ℝ) ^ (53 / 100 : ℝ) =
            (L₂ : ℝ) ^ (1 : ℝ) / (L₂ : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hL2_pos]
        norm_num
      linarith
    have hU2_lt : U₂ < K₂ * (D₂' + 1) := Nat.lt_mul_div_succ U₂ hK2_pos
    have hU2_lt_R : (U₂ : ℝ) < (K₂ : ℝ) * ((D₂' : ℝ) + 1) := by exact_mod_cast hU2_lt
    have h3 : (U₂ : ℝ) / (K₂ : ℝ) < (D₂' : ℝ) + 1 := (div_lt_iff₀ hK2_pos_R).mpr (by linarith)
    have hR : (D₀ : ℝ) < (D₂' : ℝ) := by linarith
    exact (Nat.cast_lt.mp hR).le
  have hD2'_ge16 : 16 ≤ D₂' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD2'_ge_D0
  have hD2'_ge_ceil : Nat.ceil (16 / ε) + 2 ≤ D₂' :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD2'_ge_D0
  have hD2'_pos : (0 : ℝ) < (D₂' : ℝ) := by exact_mod_cast (by omega : 0 < D₂')
  have hE2_ge1 : 1 ≤ E₂ := by
    have hK2_le_L2_R : (K₂ : ℝ) ≤ (L₂ : ℝ) := by
      have : (L₂ : ℝ) ^ (53 / 100 : ℝ) ≤ (L₂ : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hL2_ge1_R (by norm_num : (53 / 100 : ℝ) ≤ 1)
      linarith
    have hK2_le_L2 : K₂ ≤ L₂ := by exact_mod_cast hK2_le_L2_R
    exact Nat.div_pos hK2_le_L2 hK2_pos
  have hE2_le_p : E₂ ≤ p := le_trans (Nat.div_le_self L₂ K₂) hL2_le_p
  have hU2_le_2L2 : U₂ ≤ 2 * L₂ := by
    have hK2_le_L2_R : (K₂ : ℝ) ≤ (L₂ : ℝ) := by
      have : (L₂ : ℝ) ^ (53 / 100 : ℝ) ≤ (L₂ : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hL2_ge1_R (by norm_num : (53 / 100 : ℝ) ≤ 1)
      linarith
    have hK2_le_L2 : K₂ ≤ L₂ := by exact_mod_cast hK2_le_L2_R
    have hL_3_100 : (16 : ℝ) ≤ (L₂ : ℝ) ^ (3 / 100 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hL2_16 (by norm_num : (0 : ℝ) ≤ 3 / 100)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (3 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 3)
      linarith
    have hL_53_ge : 16 * Real.sqrt (L₂ : ℝ) ≤ (L₂ : ℝ) ^ (53 / 100 : ℝ) := by
      have h1 : (L₂ : ℝ) ^ (53 / 100 : ℝ) = (L₂ : ℝ) ^ (3 / 100 : ℝ) * Real.sqrt (L₂ : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL2_pos]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right hL_3_100 (Real.sqrt_nonneg _)
    have hL_sqrt_ge16 : 16 ≤ Real.sqrt (L₂ : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 := Real.rpow_le_rpow (by positivity) hL2_16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (50 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 50)
      linarith
    have hfl := Nat.lt_floor_add_one ((L₂ : ℝ) ^ (53 / 100 : ℝ))
    have hH2_lt_K2 : H₂ < K₂ := Nat.cast_lt.mp (by linarith : (H₂ : ℝ) < (K₂ : ℝ))
    omega
  -- Step A: Bridge ∑_{e=1}^{E₂} (Δψ(U/(2e)) - Δψ(p/(2e))) to ∑_{e=1}^{E₂} (Δψ(U₂/e) - Δψ(L₂/e))
  have hbridge :
      (∑ e ∈ Finset.Icc 1 E₂,
        (chebyshevPsiRemainder ((U : ℝ) / ((2 * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / ((2 * e : ℕ) : ℝ)))) -
      (∑ e ∈ Finset.Icc 1 E₂,
        (chebyshevPsiRemainder ((U₂ : ℝ) / (e : ℝ)) -
          chebyshevPsiRemainder ((L₂ : ℝ) / (e : ℝ)))) ≤
      ∑ e ∈ Finset.Icc 1 E₂, (1 : ℝ) / (e : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [Finset.mem_Icc] at he
    have he_pos : 0 < e := by omega
    have he_pos_R : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hψU : Chebyshev.psi ((U : ℝ) / ((2 * e : ℕ) : ℝ)) = Chebyshev.psi ((U₂ : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [U₂]
      rw [← Nat.div_div_eq_div_mul]
    have hψp : Chebyshev.psi ((p : ℝ) / ((2 * e : ℕ) : ℝ)) = Chebyshev.psi ((L₂ : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [L₂]
      rw [← Nat.div_div_eq_div_mul]
    have hdiff_eq :
        (chebyshevPsiRemainder ((U : ℝ) / ((2 * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / ((2 * e : ℕ) : ℝ))) -
        (chebyshevPsiRemainder ((U₂ : ℝ) / (e : ℝ)) -
          chebyshevPsiRemainder ((L₂ : ℝ) / (e : ℝ))) =
        ((H₂ : ℝ) - (H : ℝ) / 2) / (e : ℝ) := by
      unfold chebyshevPsiRemainder
      rw [hψU, hψp]
      have hUp_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      have hU2_eq : U₂ = L₂ + H₂ := by omega
      have hU2_R : (U₂ : ℝ) = (L₂ : ℝ) + (H₂ : ℝ) := by exact_mod_cast hU2_eq
      push_cast
      field_simp [he_pos_R.ne']
      linarith
    rw [hdiff_eq]
    exact div_le_div_of_nonneg_right (abs_le.mp hH2_diff).2 he_pos_R.le
  -- Bound ∑_{e=1}^{E₂} 1/e ≤ (ε / 4) * H
  have hharm_le : (∑ e ∈ Finset.Icc 1 E₂, (1 : ℝ) / (e : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hE2_ge1
    have h1_upp := (abs_le.mp h1).2
    have hgamma_le2 : Real.eulerMascheroniConstant ≤ 2 := by
      have hg := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (le_refl 1)
      have hg_low := (abs_le.mp hg).1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, sub_zero] at hg_low
      linarith
    have hE2_pos_R : (0 : ℝ) < (E₂ : ℝ) := by exact_mod_cast (by omega : 0 < E₂)
    have hinv_le1 : 1 / (E₂ : ℝ) ≤ 1 := by
      rw [one_div_le hE2_pos_R (by positivity), one_div_one]
      exact_mod_cast hE2_ge1
    have hlog_E2_le : Real.log (E₂ : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hE2_pos_R (by exact_mod_cast hE2_le_p)
    have hlog_p_le : Real.log (p : ℝ) ≤ 8 * (p : ℝ) ^ (1 / 8 : ℝ) := by
      have hp8_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hA : Real.log (p : ℝ) = 8 * Real.log ((p : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [Real.log_rpow hp_pos]; ring
      have hB := Real.log_le_sub_one_of_pos hp8_pos
      linarith
    have hp18_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hp38_pos : 0 < (p : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have h8_le : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hA : 32 / ε ≤ (p : ℝ) ^ (3 / 8 : ℝ) := by linarith [show (0 : ℝ) < 12 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (32 / ε) = 8 := by field_simp [hε.ne']; ring
      have hC' : 8 ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := by
        calc (8 : ℝ) = (ε / 4 : ℝ) * (32 / ε) := hB.symm
          _ ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
      have hD : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hC' hp18_pos.le
      have hE : ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) =
          (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
        norm_num
      linarith
    have h3_le : 3 ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
        have : 2 ≤ p := two_le_nthPrime n
        exact_mod_cast (by omega : 1 ≤ p)
      have hp38_le_sqrt : (p : ℝ) ^ (3 / 8 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      have hA : 12 / ε ≤ Real.sqrt (p : ℝ) := by linarith [show (0 : ℝ) < 32 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (12 / ε) = 3 := by field_simp [hε.ne']; ring
      calc (3 : ℝ) = (ε / 4 : ℝ) * (12 / ε) := hB.symm
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
    have hH_mul : (ε / 4 : ℝ) * (2 * Real.sqrt (p : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity)
    linarith only [h1_upp, hgamma_le2, hinv_le1, hlog_E2_le, hlog_p_le, h8_le, h3_le, hH_mul]
  -- Step B: Hyperbola identity on (L₂, U₂, K₂)
  have hK2_ge1 : 1 ≤ K₂ := by omega
  have hhyp := sum_log_Ioc_asymmetric_hyperbola_psi hL2_ge1 hL2_le_U2 hK2_ge1
  have hk_sum_eq :
      (∑ k ∈ Finset.Icc 2 K₂,
        ArithmeticFunction.vonMangoldt k * (((U₂ / k : ℕ) : ℝ) - ((L₂ / k : ℕ) : ℝ))) =
      (H₂ : ℝ) * (∑ k ∈ Finset.Icc 2 K₂, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
        (∑ k ∈ Finset.Icc 2 K₂,
          ArithmeticFunction.vonMangoldt k *
            ((((U₂ % k : ℕ) : ℝ) - ((L₂ % k : ℕ) : ℝ)) / (k : ℝ))) := by
    have hterm : ∀ k ∈ Finset.Icc 2 K₂,
        ArithmeticFunction.vonMangoldt k * (((U₂ / k : ℕ) : ℝ) - ((L₂ / k : ℕ) : ℝ)) =
          (H₂ : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            ArithmeticFunction.vonMangoldt k *
              ((((U₂ % k : ℕ) : ℝ) - ((L₂ % k : ℕ) : ℝ)) / (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hU2_dm : (k : ℝ) * ((U₂ / k : ℕ) : ℝ) + ((U₂ % k : ℕ) : ℝ) = (U₂ : ℝ) := by
        exact_mod_cast Nat.div_add_mod U₂ k
      have hL2_dm : (k : ℝ) * ((L₂ / k : ℕ) : ℝ) + ((L₂ % k : ℕ) : ℝ) = (L₂ : ℝ) := by
        exact_mod_cast Nat.div_add_mod L₂ k
      have hU2L2 : (U₂ : ℝ) - (L₂ : ℝ) = (H₂ : ℝ) := by exact_mod_cast (by omega : U₂ - L₂ = H₂)
      have hdiff : ((U₂ / k : ℕ) : ℝ) - ((L₂ / k : ℕ) : ℝ) =
          (H₂ : ℝ) / (k : ℝ) - ((((U₂ % k : ℕ) : ℝ) - ((L₂ % k : ℕ) : ℝ)) / (k : ℝ)) := by
        field_simp [hk_ne]
        linarith
      rw [hdiff]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  set F₂ := ∑ k ∈ Finset.Icc 2 K₂,
    ArithmeticFunction.vonMangoldt k * ((((U₂ % k : ℕ) : ℝ) - ((L₂ % k : ℕ) : ℝ)) / (k : ℝ))
  have hF2_le : F₂ ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 : |F₂| ≤ C * (L₂ : ℝ) ^ (1 / 2 - δ : ℝ) := hC L₂ U₂ hL2_ge1 hL2_le_U2 hU2_le_2L2
    have hL2_rpow_eq : (L₂ : ℝ) ^ (1 / 2 - δ : ℝ) = Real.sqrt (L₂ : ℝ) / (L₂ : ℝ) ^ δ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hL2_pos]
    have hsqrt_le : Real.sqrt (L₂ : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hL2_le_p_R
    have hL2_delta_pos : 0 < (L₂ : ℝ) ^ δ := Real.rpow_pos_of_pos hL2_pos δ
    have hC_div : C / (L₂ : ℝ) ^ δ ≤ ε / 2 := by
      rw [div_le_iff₀ hL2_delta_pos]
      have h1' : 2 * C ≤ ε * (L₂ : ℝ) ^ δ := by
        calc 2 * C = ε * (2 * C / ε) := by field_simp [hε.ne']
          _ ≤ ε * (L₂ : ℝ) ^ δ := mul_le_mul_of_nonneg_left hL2_delta_ge hε.le
      linarith
    have h2 : C * (L₂ : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hL2_rpow_eq, mul_div_assoc']
      calc (C * Real.sqrt (L₂ : ℝ)) / (L₂ : ℝ) ^ δ
          = (C / (L₂ : ℝ) ^ δ) * Real.sqrt (L₂ : ℝ) := by ring
        _ ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul hC_div hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h3 : (ε / 2 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 4)
      linarith
    exact (abs_le.mp h1).2.trans (h2.trans h3)
  have hlog_Ioc_le : (∑ m ∈ Finset.Ioc L₂ U₂, Real.log (m : ℝ)) ≤ (H₂ : ℝ) * Real.log (U₂ : ℝ) := by
    have hU2_pos : (0 : ℝ) < (U₂ : ℝ) := by exact_mod_cast (by omega : 0 < U₂)
    have hsum_le :
        (∑ m ∈ Finset.Ioc L₂ U₂, Real.log (m : ℝ)) ≤ ∑ _m ∈ Finset.Ioc L₂ U₂, Real.log (U₂ : ℝ) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [Finset.mem_Ioc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact Real.log_le_log hm_pos (by exact_mod_cast hm.2)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_le
    exact hsum_le
  have hlogU2_diff : Real.log (U₂ : ℝ) - (Real.log (K₂ : ℝ) + Real.log (D₂' : ℝ)) ≤ ε / 16 := by
    have hU2_pos : (0 : ℝ) < (U₂ : ℝ) := by exact_mod_cast (by omega : 0 < U₂)
    have hU2_lt : (U₂ : ℝ) < (K₂ : ℝ) * ((D₂' : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ U₂ hK2_pos
    have h1 : Real.log (U₂ : ℝ) ≤ Real.log ((K₂ : ℝ) * ((D₂' : ℝ) + 1)) :=
      Real.log_le_log hU2_pos hU2_lt.le
    have h2 : Real.log ((K₂ : ℝ) * ((D₂' : ℝ) + 1)) =
        Real.log (K₂ : ℝ) + Real.log ((D₂' : ℝ) + 1) :=
      Real.log_mul hK2_pos_R.ne' (by positivity)
    have h3 : Real.log ((D₂' : ℝ) + 1) - Real.log (D₂' : ℝ) ≤ 1 / (D₂' : ℝ) := by
      rw [← Real.log_div (by positivity) hD2'_pos.ne']
      have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (D₂' : ℝ) + 1) hD2'_pos)
      have hdiv : ((D₂' : ℝ) + 1) / (D₂' : ℝ) - 1 = 1 / (D₂' : ℝ) := by
        field_simp [hD2'_pos.ne']
        ring
      linarith
    have hceil_le : (16 / ε : ℝ) ≤ (D₂' : ℝ) := by
      have h16 : (16 / ε : ℝ) ≤ (Nat.ceil (16 / ε) : ℝ) := Nat.le_ceil _
      have hD2'_cast : ((Nat.ceil (16 / ε) : ℕ) : ℝ) ≤ (D₂' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (16 / ε) ≤ D₂')
      linarith
    have hinv_le : 1 / (D₂' : ℝ) ≤ ε / 16 := by
      have h16_eq : 1 / (ε / 16) = 16 / ε := by ring
      exact (one_div_le hD2'_pos (by positivity)).mpr (by linarith)
    linarith only [h1, h2, h3, hinv_le]
  have hmert_main := hMert_lower K₂ D₂' hK2_ge_D0 hD2'_ge_D0
  have hcentered_D2' :
      (∑ d ∈ Finset.Icc 1 D₂',
        ((Chebyshev.psi ((U₂ / d : ℕ) : ℝ) - Chebyshev.psi ((max K₂ (L₂ / d) : ℕ) : ℝ)) -
          (H₂ : ℝ) / (d : ℝ))) ≤
      (1 / 8 : ℝ) * ε * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) := by
    have hsplit_sum :
        (∑ d ∈ Finset.Icc 1 D₂',
          ((Chebyshev.psi ((U₂ / d : ℕ) : ℝ) - Chebyshev.psi ((max K₂ (L₂ / d) : ℕ) : ℝ)) -
            (H₂ : ℝ) / (d : ℝ))) =
        (∑ d ∈ Finset.Icc 1 D₂',
          (Chebyshev.psi ((U₂ / d : ℕ) : ℝ) - Chebyshev.psi ((max K₂ (L₂ / d) : ℕ) : ℝ))) -
        (H₂ : ℝ) * (∑ d ∈ Finset.Icc 1 D₂', (1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsplit_sum]
    have hsum_psi_eq :
        (∑ d ∈ Finset.Icc 1 D₂',
          (Chebyshev.psi ((U₂ / d : ℕ) : ℝ) - Chebyshev.psi ((max K₂ (L₂ / d) : ℕ) : ℝ))) =
        (∑ m ∈ Finset.Ioc L₂ U₂, Real.log (m : ℝ)) -
          (H₂ : ℝ) * (∑ k ∈ Finset.Icc 2 K₂, ArithmeticFunction.vonMangoldt k / (k : ℝ)) + F₂ := by
      linarith only [hhyp, hk_sum_eq]
    have hmain_coeff :
        Real.log (U₂ : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K₂, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D₂', (1 : ℝ) / (d : ℝ))) ≤ (3 / 16 : ℝ) * ε := by
      linarith only [hlogU2_diff, hmert_main]
    have hH2_nn : (0 : ℝ) ≤ (H₂ : ℝ) := Nat.cast_nonneg _
    have hmul_main :
        (H₂ : ℝ) * (Real.log (U₂ : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K₂, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D₂', (1 : ℝ) / (d : ℝ)))) ≤
        (H₂ : ℝ) * ((3 / 16 : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hmain_coeff hH2_nn
    have hH2_prod : (H₂ : ℝ) * ((3 / 16 : ℝ) * ε) ≤ (1 / 8 : ℝ) * ε * (H : ℝ) := by
      calc (H₂ : ℝ) * ((3 / 16 : ℝ) * ε)
          ≤ ((2 / 3 : ℝ) * (H : ℝ)) * ((3 / 16 : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right hH2_le_23_H (by positivity)
        _ = (1 / 8 : ℝ) * ε * (H : ℝ) := by ring
    have hmul_expand :
        (H₂ : ℝ) * Real.log (U₂ : ℝ) -
          (H₂ : ℝ) * (∑ k ∈ Finset.Icc 2 K₂, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
          (H₂ : ℝ) * (∑ d ∈ Finset.Icc 1 D₂', (1 : ℝ) / (d : ℝ)) ≤
        (1 / 8 : ℝ) * ε * (H : ℝ) := by
      linarith only [hmul_main, hH2_prod,
        show (H₂ : ℝ) * (Real.log (U₂ : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K₂, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D₂', (1 : ℝ) / (d : ℝ)))) =
          (H₂ : ℝ) * Real.log (U₂ : ℝ) -
          (H₂ : ℝ) * (∑ k ∈ Finset.Icc 2 K₂, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
          (H₂ : ℝ) * (∑ d ∈ Finset.Icc 1 D₂', (1 : ℝ) / (d : ℝ)) by ring]
    linarith only [hsum_psi_eq, hlog_Ioc_le, hF2_le, hmul_expand]
  have hboundary_le :
      (∑ d ∈ Finset.Icc 1 E₂,
        (chebyshevPsiRemainder ((U₂ : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L₂ : ℝ) / (d : ℝ)))) -
      (∑ d ∈ Finset.Icc 1 D₂',
        ((Chebyshev.psi ((U₂ / d : ℕ) : ℝ) - Chebyshev.psi ((max K₂ (L₂ / d) : ℕ) : ℝ)) -
          (H₂ : ℝ) / (d : ℝ))) ≤
      (ε / 4 : ℝ) * (H : ℝ) := by
    have habs := abs_cofactor_Icc_one_sub_chebyshevPsiRemainder_le hL2_16 hL2_le_U2 hH2_le_3sqrt
    have hdiff_le :
        -(600 * (L₂ : ℝ) ^ (1 / 25 : ℝ)) ≤
          (∑ d ∈ Finset.Icc 1 D₂',
            ((Chebyshev.psi ((U₂ / d : ℕ) : ℝ) - Chebyshev.psi ((max K₂ (L₂ / d) : ℕ) : ℝ)) -
              (H₂ : ℝ) / (d : ℝ))) -
          (∑ d ∈ Finset.Icc 1 E₂,
            (chebyshevPsiRemainder ((U₂ : ℝ) / (d : ℝ)) -
              chebyshevPsiRemainder ((L₂ : ℝ) / (d : ℝ)))) :=
      (abs_le.mp habs).1
    have h600_le : 600 * (L₂ : ℝ) ^ (1 / 25 : ℝ) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
      have hL2_25_le : (L₂ : ℝ) ^ (1 / 25 : ℝ) ≤ (p : ℝ) ^ (1 / 25 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hL2_le_p_R (by norm_num)
      have hA : 600 ≤ (ε / 2 : ℝ) * (p : ℝ) ^ (23 / 50 : ℝ) := by
        have h1 : 600 = (ε / 2 : ℝ) * (1200 / ε) := by field_simp [hε.ne']; norm_num
        calc (600 : ℝ) = (ε / 2 : ℝ) * (1200 / ε) := h1
          _ ≤ (ε / 2 : ℝ) * (p : ℝ) ^ (23 / 50 : ℝ) :=
              mul_le_mul_of_nonneg_left hp_2350_ge (by positivity)
      have hp125_nn : 0 ≤ (p : ℝ) ^ (1 / 25 : ℝ) := Real.rpow_nonneg hp_pos.le _
      have hB : 600 * (p : ℝ) ^ (1 / 25 : ℝ) ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
        calc 600 * (p : ℝ) ^ (1 / 25 : ℝ)
            ≤ ((ε / 2 : ℝ) * (p : ℝ) ^ (23 / 50 : ℝ)) * (p : ℝ) ^ (1 / 25 : ℝ) :=
              mul_le_mul_of_nonneg_right hA hp125_nn
          _ = (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
              norm_num
      have hC' : (ε / 2 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
        have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 4)
        linarith
      linarith only [hL2_25_le, hB, hC']
    linarith only [hdiff_le, h600_le]
  have hsum_eps :
      (1 / 8 : ℝ) * ε * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) +
        (ε / 4 : ℝ) * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) ≤ ε * (H : ℝ) := by
    have hεH : 0 ≤ ε * (H : ℝ) := mul_nonneg hε.le hH_pos.le
    linarith only [hεH, show (1 / 8 : ℝ) * ε * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) +
      (ε / 4 : ℝ) * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) = (7 / 8 : ℝ) * (ε * (H : ℝ)) by ring]
  linarith only [hbridge, hharm_le, hcentered_D2', hboundary_le, hsum_eps]

/-- **T115.3 (Endgame Gateway `3P''''` — Odd-Divisor-Only `(13 / 20) * H = 0.65 H` Floor-Free Chebyshev Gateway)**:
Eliminates **100% of even divisors `d ∈ [2, D₁]`** from `Gateway 3P''` (`T112.6`) via `G₁ - G₂` and `Chebyshev.psi_mono`
on the `(D₁ / 2, E₂]` collar, reducing `AndricaAt n` to `(13 / 20) * H` over odd `d` alone! -/
theorem exists_unconditional_oddDivisor_fifty_three_hundredths_floorFree_gateway_of_frac
    {δ : ℝ} (hδ : 0 < δ)
    (hfrac_gen : ∃ C : ℝ, 0 < C ∧ ∀ L U : ℕ, 1 ≤ L → L ≤ U → U ≤ 2 * L →
      |∑ k ∈ Finset.Icc 2 (Nat.floor ((L : ℝ) ^ (53 / 100 : ℝ))),
        ArithmeticFunction.vonMangoldt k *
          ((((U % k : ℕ) : ℝ) - ((L % k : ℕ) : ℝ)) / (k : ℝ))| ≤
        C * (L : ℝ) ^ (1 / 2 - δ : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 3
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ)))).filter Odd,
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (13 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_fifty_three_hundredths_floorFree_gateway
  obtain ⟨N₂, hN₂⟩ := exists_half_interval_chebyshevPsiRemainder_sum_upper_of_frac
    hδ hfrac_gen (by norm_num : (0 : ℝ) < 1 / 80)
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp47_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (47 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 100)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (1000 : ℝ) ≤ (nthPrime n : ℝ) ^ (47 / 100 : ℝ) :=
    (hp_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))).and
      (hp47_atTop.eventually_ge_atTop 1000)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ (max N₂ N₃), fun n hn hodd ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases hN₃ n hn₃ with ⟨hp16, hp47⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (53 / 100 : ℝ))
  set D₁ := p / K₁
  set L₂ := p / 2
  set K₂ := Nat.floor ((L₂ : ℝ) ^ (53 / 100 : ℝ))
  set E₂ := L₂ / K₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp16
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hp_53_ge : (100 : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) := by
    have h1 : (p : ℝ) ^ (47 / 100 : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
    linarith
  have hp_ge_1000 : (1000 : ℝ) ≤ (p : ℝ) := by
    have h1 : (p : ℝ) ^ (47 / 100 : ℝ) ≤ (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num : (47 / 100 : ℝ) ≤ 1)
    linarith
  have hp_ge_1000_nat : 1000 ≤ p := by exact_mod_cast hp_ge_1000
  have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (by omega : 0 < L₂)
  have hL2_ge_49_100 : (49 / 100 : ℝ) * (p : ℝ) ≤ (L₂ : ℝ) := by
    have hnat : p ≤ 2 * L₂ + 1 := by omega
    have hR : (p : ℝ) ≤ 2 * (L₂ : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hL2_53_ge : (100 : ℝ) ≤ (L₂ : ℝ) ^ (53 / 100 : ℝ) := by
    have hp_ge_65536 : (65536 : ℝ) ≤ (p : ℝ) := by
      have h1 : (16 : ℝ) ^ (4 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℝ) by norm_num]
    have hL2_ge_10000 : (10000 : ℝ) ≤ (L₂ : ℝ) := by linarith
    have h1 : (10000 : ℝ) ^ (1 / 2 : ℝ) ≤ (10000 : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10000) (by norm_num)
    have h2 : (10000 : ℝ) ^ (53 / 100 : ℝ) ≤ (L₂ : ℝ) ^ (53 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hL2_ge_10000 (by norm_num)
    have h3 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    linarith
  have hK1_pos : 0 < K₁ := by
    have := Nat.lt_floor_add_one ((p : ℝ) ^ (53 / 100 : ℝ))
    have hR : (0 : ℝ) < (K₁ : ℝ) := by linarith
    exact Nat.cast_pos.mp hR
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK2_pos : 0 < K₂ := by
    have := Nat.lt_floor_add_one ((L₂ : ℝ) ^ (53 / 100 : ℝ))
    have hR : (0 : ℝ) < (K₂ : ℝ) := by linarith
    exact Nat.cast_pos.mp hR
  have hK2_pos_R : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast hK2_pos
  have hK1_le_rpow : (K₁ : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK1_ge_rpow : (99 / 100 : ℝ) * (p : ℝ) ^ (53 / 100 : ℝ) ≤ (K₁ : ℝ) := by
    have := Nat.lt_floor_add_one ((p : ℝ) ^ (53 / 100 : ℝ))
    linarith
  have hK2_le_rpow : (K₂ : ℝ) ≤ (L₂ : ℝ) ^ (53 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hL2_pos.le _)
  have hK2_ge_rpow : (99 / 100 : ℝ) * (L₂ : ℝ) ^ (53 / 100 : ℝ) ≤ (K₂ : ℝ) := by
    have := Nat.lt_floor_add_one ((L₂ : ℝ) ^ (53 / 100 : ℝ))
    linarith
  have hD1_ge_160 : 160 ≤ D₁ := by
    have h1 : (p : ℝ) ^ (47 / 100 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) := by
      have ha : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK1_pos_R hK1_le_rpow
      have hb : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) = (p : ℝ) ^ (47 / 100 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith
    have hp_lt_KD : p < K₁ * (D₁ + 1) := Nat.lt_mul_div_succ p hK1_pos
    have hp_lt_KD_R : (p : ℝ) < (K₁ : ℝ) * ((D₁ : ℝ) + 1) := by exact_mod_cast hp_lt_KD
    have h2 : (p : ℝ) / (K₁ : ℝ) < (D₁ : ℝ) + 1 := (div_lt_iff₀ hK1_pos_R).mpr (by linarith)
    have hR : (160 : ℝ) < (D₁ : ℝ) := by linarith
    exact (Nat.cast_lt.mp hR).le
  have hD1_ge1 : 1 ≤ D₁ := by omega
  have h2_53_ge : (7 / 5 : ℝ) ≤ (2 : ℝ) ^ (53 / 100 : ℝ) := by
    have hpow : (7 / 5 : ℝ) ^ (100 : ℕ) ≤ ((2 : ℝ) ^ (53 / 100 : ℝ)) ^ (100 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (53 / 100 : ℝ)) 100, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 100 ≠ 0)).mp hpow
  have h2_neg47_le : (2 : ℝ) ^ (-47 / 100 : ℝ) ≤ (73 / 100 : ℝ) := by
    have hpow : ((2 : ℝ) ^ (-47 / 100 : ℝ)) ^ (100 : ℕ) ≤ (73 / 100 : ℝ) ^ (100 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-47 / 100 : ℝ)) 100, ← Real.rpow_mul (by norm_num)]
      have hmul : (-47 / 100 : ℝ) * ((100 : ℕ) : ℝ) = -(47 : ℕ) := by norm_num
      rw [hmul, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 100 ≠ 0)).mp hpow
  have hD1_upper : (D₁ : ℝ) ≤ (100 / 99 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) := by
    have hmul : (K₁ : ℝ) * (D₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.mul_div_le p K₁
    have h1 : (D₁ : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) := (le_div_iff₀ hK1_pos_R).mpr (by linarith)
    have h2 : (p : ℝ) / (K₁ : ℝ) ≤ (p : ℝ) / ((99 / 100 : ℝ) * (p : ℝ) ^ (53 / 100 : ℝ)) :=
      div_le_div_of_nonneg_left hp_pos.le (by positivity) hK1_ge_rpow
    have h3 : (p : ℝ) / ((99 / 100 : ℝ) * (p : ℝ) ^ (53 / 100 : ℝ)) =
        (100 / 99 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) := by
      rw [show (p : ℝ) / ((99 / 100 : ℝ) * (p : ℝ) ^ (53 / 100 : ℝ)) =
          (100 / 99 : ℝ) * ((p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ)) by
            rw [Real.rpow_one]; ring,
        ← Real.rpow_sub hp_pos]
      norm_num
    linarith
  have hD1_lower : (p : ℝ) ^ (47 / 100 : ℝ) - 1 < (D₁ : ℝ) := by
    have hp_lt : p < K₁ * (D₁ + 1) := Nat.lt_mul_div_succ p hK1_pos
    have hp_lt_R : (p : ℝ) < (K₁ : ℝ) * ((D₁ : ℝ) + 1) := by exact_mod_cast hp_lt
    have h1 : (p : ℝ) / (K₁ : ℝ) < (D₁ : ℝ) + 1 := (div_lt_iff₀ hK1_pos_R).mpr (by linarith)
    have h2 : (p : ℝ) ^ (47 / 100 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) := by
      have ha : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK1_pos_R hK1_le_rpow
      have hb : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) = (p : ℝ) ^ (47 / 100 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith
    linarith
  have hD1_div2_le_E2 : D₁ / 2 ≤ E₂ := by
    have hL2_le_p2 : (L₂ : ℝ) ≤ (p : ℝ) / 2 := by
      have : 2 * L₂ ≤ p := by omega
      have : (2 : ℝ) * (L₂ : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hK2_le_p2 : (K₂ : ℝ) ≤ ((p : ℝ) / 2) ^ (53 / 100 : ℝ) :=
      le_trans hK2_le_rpow (Real.rpow_le_rpow hL2_pos.le hL2_le_p2 (by norm_num))
    have hL2_div_K2_ge : (343 / 500 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) ≤ (L₂ : ℝ) / (K₂ : ℝ) := by
      have h1 : ((49 / 100 : ℝ) * (p : ℝ)) / (((p : ℝ) / 2) ^ (53 / 100 : ℝ)) ≤
          (L₂ : ℝ) / (K₂ : ℝ) :=
        div_le_div₀ (by positivity) hL2_ge_49_100 hK2_pos_R hK2_le_p2
      have h2 : ((49 / 100 : ℝ) * (p : ℝ)) / (((p : ℝ) / 2) ^ (53 / 100 : ℝ)) =
          (49 / 100 : ℝ) * (2 : ℝ) ^ (53 / 100 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) := by
        rw [Real.div_rpow hp_pos.le (by norm_num)]
        have hsub : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) = (p : ℝ) ^ (47 / 100 : ℝ) := by
          rw [show (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) =
              (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hp_pos]
          norm_num
        calc ((49 / 100 : ℝ) * (p : ℝ)) / ((p : ℝ) ^ (53 / 100 : ℝ) / (2 : ℝ) ^ (53 / 100 : ℝ))
            = (49 / 100 : ℝ) * (2 : ℝ) ^ (53 / 100 : ℝ) * ((p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ)) := by
              field_simp
          _ = _ := by rw [hsub]
      have h3 : (343 / 500 : ℝ) ≤ (49 / 100 : ℝ) * (2 : ℝ) ^ (53 / 100 : ℝ) := by linarith
      have hp47_nn : 0 ≤ (p : ℝ) ^ (47 / 100 : ℝ) := Real.rpow_nonneg hp_pos.le _
      have h4 := mul_le_mul_of_nonneg_right h3 hp47_nn
      linarith
    have hL2_lt : L₂ < K₂ * (E₂ + 1) := Nat.lt_mul_div_succ L₂ hK2_pos
    have hL2_lt_R : (L₂ : ℝ) < (K₂ : ℝ) * ((E₂ : ℝ) + 1) := by exact_mod_cast hL2_lt
    have hE2_gt : (L₂ : ℝ) / (K₂ : ℝ) - 1 < (E₂ : ℝ) := by
      have : (L₂ : ℝ) / (K₂ : ℝ) < (E₂ : ℝ) + 1 := (div_lt_iff₀ hK2_pos_R).mpr (by linarith)
      linarith
    have hD1_div2_R : ((D₁ / 2 : ℕ) : ℝ) ≤ (D₁ : ℝ) / 2 := by
      have : (2 : ℝ) * ((D₁ / 2 : ℕ) : ℝ) ≤ (D₁ : ℝ) := by
        exact_mod_cast Nat.mul_div_le D₁ 2
      linarith
    have hR : ((D₁ / 2 : ℕ) : ℝ) < (E₂ : ℝ) := by linarith
    exact (Nat.cast_lt.mp hR).le
  have hE2_le_3D1_4 : E₂ ≤ 3 * D₁ / 4 := by
    have hL2_le_p2 : (L₂ : ℝ) ≤ (p : ℝ) / 2 := by
      have : 2 * L₂ ≤ p := by omega
      have : (2 : ℝ) * (L₂ : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hE2_le_div : (E₂ : ℝ) ≤ (L₂ : ℝ) / (K₂ : ℝ) := by
      have hmul : (K₂ : ℝ) * (E₂ : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast Nat.mul_div_le L₂ K₂
      exact (le_div_iff₀ hK2_pos_R).mpr (by linarith)
    have hdiv_le : (L₂ : ℝ) / (K₂ : ℝ) ≤ (100 / 99 : ℝ) * (L₂ : ℝ) ^ (47 / 100 : ℝ) := by
      have h1 : (L₂ : ℝ) / (K₂ : ℝ) ≤ (L₂ : ℝ) / ((99 / 100 : ℝ) * (L₂ : ℝ) ^ (53 / 100 : ℝ)) :=
        div_le_div_of_nonneg_left hL2_pos.le (by positivity) hK2_ge_rpow
      have h2 : (L₂ : ℝ) / ((99 / 100 : ℝ) * (L₂ : ℝ) ^ (53 / 100 : ℝ)) =
          (100 / 99 : ℝ) * (L₂ : ℝ) ^ (47 / 100 : ℝ) := by
        rw [show (L₂ : ℝ) / ((99 / 100 : ℝ) * (L₂ : ℝ) ^ (53 / 100 : ℝ)) =
            (100 / 99 : ℝ) * ((L₂ : ℝ) ^ (1 : ℝ) / (L₂ : ℝ) ^ (53 / 100 : ℝ)) by
              rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hL2_pos]
        norm_num
      linarith
    have hL2_47_le : (L₂ : ℝ) ^ (47 / 100 : ℝ) ≤ ((p : ℝ) / 2) ^ (47 / 100 : ℝ) :=
      Real.rpow_le_rpow hL2_pos.le hL2_le_p2 (by norm_num)
    have hp2_47_eq : ((p : ℝ) / 2) ^ (47 / 100 : ℝ) =
        (2 : ℝ) ^ (-47 / 100 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) := by
      rw [Real.div_rpow hp_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      ring_nf
    have hE2_upper : (E₂ : ℝ) ≤ (73 / 99 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) := by
      have h1 : (2 : ℝ) ^ (-47 / 100 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) ≤
          (73 / 100 : ℝ) * (p : ℝ) ^ (47 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right h2_neg47_le (Real.rpow_nonneg hp_pos.le _)
      linarith
    have h3D1_4_lower : (3 / 4 : ℝ) * (D₁ : ℝ) - 1 < ((3 * D₁ / 4 : ℕ) : ℝ) := by
      have hnat : 3 * D₁ < 4 * (3 * D₁ / 4 + 1) := Nat.lt_mul_div_succ (3 * D₁) (by norm_num : 0 < 4)
      have hR : 3 * (D₁ : ℝ) < 4 * (((3 * D₁ / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hR : (E₂ : ℝ) < ((3 * D₁ / 4 : ℕ) : ℝ) := by linarith
    exact (Nat.cast_lt.mp hR).le
  -- Partition Finset.Icc 2 D₁ into Odd and Even parts
  set f : ℕ → ℝ := fun d ↦
    chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ))
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 D₁) Odd f
  have hodd_filter_eq : (Finset.Icc 2 D₁).filter Odd = (Finset.Icc 3 D₁).filter Odd := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd2, hdD⟩, hodd⟩
      refine ⟨⟨?_, hdD⟩, hodd⟩
      rw [Nat.odd_iff] at hodd
      omega
    · rintro ⟨⟨hd3, hdD⟩, hodd⟩
      exact ⟨⟨by omega, hdD⟩, hodd⟩
  have heven_eq :
      (∑ d ∈ (Finset.Icc 2 D₁).filter (fun d ↦ ¬ Odd d), f d) =
        ∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e) := by
    refine Finset.sum_bij (fun d _ ↦ d / 2) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff] at hd
      rw [Finset.mem_Icc]
      exact ⟨by omega, Nat.div_le_div_right hd.1.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff] at hd₁ hd₂
      omega
    · intro e he
      rw [Finset.mem_Icc] at he
      refine ⟨2 * e, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff] at hd
      congr 1
      omega
  have hIcc_E2_split :
      Finset.Icc 1 E₂ = Finset.Icc 1 (D₁ / 2) ∪ Finset.Ioc (D₁ / 2) E₂ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj_E2 : Disjoint (Finset.Icc 1 (D₁ / 2)) (Finset.Ioc (D₁ / 2) E₂) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have heven_split :
      (∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e)) =
        (∑ e ∈ Finset.Icc 1 E₂, f (2 * e)) - ∑ e ∈ Finset.Ioc (D₁ / 2) E₂, f (2 * e) := by
    have hsum_u := Finset.sum_union hdisj_E2 (f := fun e ↦ f (2 * e))
    rw [← hIcc_E2_split] at hsum_u
    linarith
  have hG2_upper : (∑ e ∈ Finset.Icc 1 E₂, f (2 * e)) ≤ (1 / 80 : ℝ) * (H : ℝ) :=
    hN₂ n hn₂
  have hcollar_neg_le :
      -(∑ e ∈ Finset.Ioc (D₁ / 2) E₂, f (2 * e)) ≤ (19 / 80 : ℝ) * (H : ℝ) := by
    have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
    have hp_le_U_R : (p : ℝ) ≤ (U : ℝ) := by
      have : p ≤ U := by
        dsimp only [p, U]
        rw [counterexampleUpper_eq]
        omega
      exact_mod_cast this
    have hU_sub_p : (U : ℝ) - (p : ℝ) = (H : ℝ) := by
      have hU_eq : U = p + H := by
        dsimp only [U, p, H]
        rw [counterexampleUpper_eq]
        unfold andricaSpan
        omega
      have hU_eq_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      linarith
    have hterm_le : ∀ e ∈ Finset.Ioc (D₁ / 2) E₂,
        -f (2 * e) ≤ (H : ℝ) * ((1 : ℝ) / (2 * (e : ℝ))) := by
      intro e he
      rw [Finset.mem_Ioc] at he
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
      have hpsi_mono :
          Chebyshev.psi ((p : ℝ) / ((2 * e : ℕ) : ℝ)) ≤
            Chebyshev.psi ((U : ℝ) / ((2 * e : ℕ) : ℝ)) :=
        Chebyshev.psi_mono (div_le_div_of_nonneg_right hp_le_U_R (by positivity))
      push_cast at hpsi_mono
      dsimp only [f]
      unfold chebyshevPsiRemainder
      push_cast
      have hlin : (U : ℝ) / (2 * (e : ℝ)) - (p : ℝ) / (2 * (e : ℝ)) =
          (H : ℝ) * ((1 : ℝ) / (2 * (e : ℝ))) := by
        rw [← sub_div, hU_sub_p]
        ring
      linarith only [hpsi_mono, hlin]
    have hsum1 :
        -(∑ e ∈ Finset.Ioc (D₁ / 2) E₂, f (2 * e)) ≤
          (H : ℝ) * ∑ e ∈ Finset.Ioc (D₁ / 2) E₂, (1 : ℝ) / (2 * (e : ℝ)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hsub_collar : Finset.Ioc (D₁ / 2) E₂ ⊆ Finset.Ioc (D₁ / 2) (3 * D₁ / 4) :=
      Finset.Ioc_subset_Ioc_right hE2_le_3D1_4
    have hsum2 :
        (∑ e ∈ Finset.Ioc (D₁ / 2) E₂, (1 : ℝ) / (2 * (e : ℝ))) ≤
          ∑ e ∈ Finset.Ioc (D₁ / 2) (3 * D₁ / 4), (1 : ℝ) / (2 * (e : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_collar fun e _ _ ↦ by positivity
    have hcollar_bound := sum_inv_two_mul_Ioc_collar_le hD1_ge1
    have h2_div_D1 : 2 / (D₁ : ℝ) ≤ 1 / 80 := by
      have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      rw [div_le_div_iff₀ hD1_pos (by norm_num)]
      have : (160 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD1_ge_160
      linarith
    have hsum3 : (∑ e ∈ Finset.Ioc (D₁ / 2) E₂, (1 : ℝ) / (2 * (e : ℝ))) ≤ 19 / 80 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum3 hH_nn
    linarith
  have htotal_le :
      (∑ d ∈ Finset.Icc 2 D₁, f d) ≤ (9 / 10 : ℝ) * (H : ℝ) := by
    rw [← hsplit, hodd_filter_eq, heven_eq, heven_split]
    linarith only [hodd, hG2_upper, hcollar_neg_le]
  exact hN₁ n hn₁ htotal_le

end Andrica
