import Andrica.VaughanIdentityAndL2
import Andrica.AllScaleBilinearExpSum

/-!
# Task `T116` — Asymmetric Vaughan Identity, Divisor-Free Coprime `(h, r)` Counting & Bucketed `(h, r)`-Dispersed Type-II Inequality

Isolated Neon proof task (`Andrica/Tasks/T116_AsymVaughanAndDispersedTypeII.lean`).
Read `Andrica/VaughanIdentityAndL2.lean` (`T97`: lines `19–215`),
`Andrica/AllScaleBilinearExpSum.lean` (`T104`: lines `99–588`), and
`research/mathlib_kb/04_discovered_patterns.md` (`use top-level private lemmas, NEVER have with Type*`) first!

Verified with **`0` violations across all assertions** in `research/scratch/wave25_dispersed_lp_and_complete_zeros.py`
and `research/scratch/wave25_gate0_t114_t117.py`:
1. `vaughanTypeIAsymCoeff`, `vaughan_vonMangoldt_asym_eq`, `abs_vaughanTypeIAsymCoeff_le`:
   Decouples `μ_{≤ U_cut}` and `Λ_{≤ V_cut}` in Vaughan's identity (`50`-line adaptation of `T97.1`–`T97.2`), shrinking
   Type `I_2` from `V^2` to `U_cut * V_cut` while keeping `m > U_cut` on the outer Cauchy–Schwarz sum!
2. `card_diag_mul_eq_Ico_le`: Divisor-free coprime `(h', r')` diagonal bound (`≤ 8 * H₀ * R * (1 + log(2 * R))`).
3. `card_offdiag_mul_sub_Ico_le`: Divisor-free, **log-free** off-diagonal bound (`≤ 128 * H₀ * R * Q`).
4. `norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le`:
   Pure-`ℕ` bucketed `(h, r)`-dispersion Cauchy–Schwarz (`b(h, r) := (h * R^2) / (r * Q) < (2 * H₀ * R) / Q + 1`),
   **eliminating `H₀` (`J = X^j`) completely from the inner phase `Y = X * |h₁ r₂ - h₂ r₁| / (r₁ r₂) ≤ 4 X Q / R^2`**!

Complete Proof Guide:
1. **`vaughan_vonMangoldt_asym_eq` & `abs_vaughanTypeIAsymCoeff_le` (~95 lines)**:
   - Copy-adapt `vaughan_vonMangoldt_eq` and `abs_vaughanTypeICoeff_le` (`VaughanIdentityAndL2.lean` lines `31–215`),
     defining `μU := ⟨fun n ↦ if 1 ≤ n ∧ n ≤ U_cut then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩` and
     `ΛV := ⟨fun n ↦ if 1 ≤ n ∧ n ≤ V_cut then ArithmeticFunction.vonMangoldt n else 0, by simp⟩`!
   - Since `max U_cut V_cut < k`, `V_cut < k`, so `((μR * ζR) * ΛV) k = 0`; `μU * ΛV` vanishes for `U_cut * V_cut < m`;
     and `((μR - μU) * ζR) m = if U_cut < m then -vaughanTypeIICoeff U_cut m else 0`!
2. **`card_diag_mul_eq_Ico_le` (~95 lines, ZERO divisor bound!)**:
   - Let `Box := Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)`.
   - Rewrite `(Box ×ˢ Box).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)` via `Finset.card_eq_sum_ones` and `Finset.sum_product`
     as `∑ p₁ ∈ Box, ((Box.filter (fun p₂ ↦ p₁.1 * p₂.2 = p₂.1 * p₁.2)).card : ℝ)`!
   - For fixed `p₁ = (h₁, r₁) ∈ Box`: `1 ≤ h₁ < 2 * H₀`, `R ≤ r₁ < 2 * R`.
     Set `g₁ := Nat.gcd h₁ r₁` (`1 ≤ g₁`, `g₁ ≤ r₁ < 2 * R`), `h₁' := h₁ / g₁`, `r₁' := r₁ / g₁`.
     Note `Nat.Coprime h₁' r₁'` (`Nat.coprime_div_gcd_div_gcd (by omega)`), `h₁ = g₁ * h₁'`, `r₁ = g₁ * r₁'`, `1 ≤ r₁'`.
   - For `p₂ = (h₂, r₂) ∈ Box` with `h₁ * r₂ = h₂ * r₁`:
     `g₁ * (h₁' * r₂) = g₁ * (h₂ * r₁')`, cancel `g₁ > 0` (`Nat.eq_of_mul_eq_mul_left`): `h₁' * r₂ = h₂ * r₁'`.
     Since `Nat.Coprime r₁' h₁'` (`hcop.symm`), `r₁' ∣ h₁' * r₂` (`⟨h₂, ...⟩`) implies **`r₁' ∣ r₂`** (`Nat.Coprime.dvd_of_dvd_mul_left`)!
     Set `g₂ := r₂ / r₁'`. Then `r₂ = r₁' * g₂` (`and h₂ = h₁' * g₂` since `r₁' > 0`), so **`p₂ ↦ p₂.2 / r₁'` is injective** on `Box.filter ...`!
     Moreover `1 ≤ g₂` (`since R ≤ r₂` and `r₁' ≤ r₁ < 2 * R`... even simpler: `1 ≤ r₁ ≤ r₁?` No: `r₁' ∣ r₂` and `0 < r₂ ⟹ 1 ≤ r₂ / r₁'`), and `r₁' * g₂ = r₂ < 2 * R ≤ 2 * r₁ = r₁' * (2 * g₁)`, so **`g₂ < 2 * g₁`** (`g₂ ∈ Finset.Ico 1 (2 * g₁)`)!
     Hence `(Box.filter ...).card ≤ (Finset.Ico 1 (2 * g₁)).card = 2 * g₁ - 1 ≤ 2 * g₁`!
   - Now bound `(g₁ : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (2 * R), if d ∣ h₁ ∧ d ∣ r₁ then (d : ℝ) else 0` (`Finset.single_le_sum` at `d = g₁ ∈ Icc 1 (2 * R)`!).
   - Swap sums (`Finset.sum_comm`): for each `d ∈ Finset.Icc 1 (2 * R)`,
     `((Finset.Ico H₀ (2 * H₀)).filter (d ∣ ·)).card ≤ (2 * H₀ - 1) / d` (`injection h ↦ h / d` into `Finset.Icc 1 ((2 * H₀ - 1) / d)`!), whose real cast is `≤ 2 * (H₀ : ℝ) / (d : ℝ)`!
     Identically `((Finset.Ico R (2 * R)).filter (d ∣ ·)).card ≤ 2 * (R : ℝ) / (d : ℝ)`!
   - Thus `∑ d ∈ Icc 1 (2 * R), 2 * (d : ℝ) * (2 * H₀ / d) * (2 * R / d) = 8 * H₀ * R * ∑ d ∈ Icc 1 (2 * R), 1 / (d : ℝ) ≤ 8 * H₀ * R * (1 + Real.log (2 * (R : ℝ)))` (`via harmonic_le_one_add_log (2 * R)` — see `VaughanIdentityAndL2.lean` lines `482–490`!)!
3. **`card_offdiag_mul_sub_Ico_le` (~150 lines, ZERO divisor bound, ZERO `Real.log`!)**:
   - First prove a 12-line helper `sum_Icc_inv_sq_le_two (N : ℕ) : ∑ g ∈ Finset.Icc 1 N, 1 / (g : ℝ) ^ 2 ≤ 2`
     by proving `∑ g ∈ Finset.Icc 1 N, 1 / (g : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ)` for `1 ≤ N` by induction on `N` (`at N + 1`: `1 / (N + 1)^2 ≤ 1 / (N * (N + 1)) = 1 / N - 1 / (N + 1)`)!
   - Next prove the `H₀ ≤ R` lemma `card_offdiag_le_of_le (hHR : H₀ ≤ R)`:
     * Every `((h₁, r₁), (h₂, r₂)) ∈ OffDiag` has `g := Nat.gcd h₁ h₂ ∈ Finset.Icc 1 (min (2 * H₀) (4 * Q))`
       (`since g ≤ h₁ < 2 * H₀`, and `(g : ℤ) ∣ (h₁ : ℤ) * r₂ - (h₂ : ℤ) * r₁ =: dZ`, so `g ∣ dZ.natAbs ∈ [1, 4 * Q]`, giving `g ≤ 4 * Q`!),
       and `d' := ((h₁ : ℤ) * r₂ - (h₂ : ℤ) * r₁) / (g : ℤ) ∈ (Finset.Icc (-(((4 * Q) / g : ℕ) : ℤ)) (((4 * Q) / g : ℕ) : ℤ)).erase 0`!
     * Partition `OffDiag` by `(g, (h₁, h₂), d')` (`or bound via Finset.card_le_card_of_injOn / sigma`!):
       - For fixed `g`: `#{(h₁, h₂) ∈ (Ico H₀ (2 * H₀))^2 : g ∣ h₁ ∧ g ∣ h₂} ≤ ((2 * H₀ - 1) / g)^2 ≤ 4 * H₀^2 / g^2`!
       - For fixed `g`: `#d' = 2 * ((4 * Q) / g) ≤ 8 * Q / g`!
       - For fixed `(h₁, h₂)` with `Nat.gcd h₁ h₂ = g` (`set h₁' := h₁ / g`, `h₂' := h₂ / g`, `Nat.Coprime h₁' h₂'`, `1 ≤ h₁'`) and fixed `d' : ℤ`:
         let `Sol := (Ico R (2 * R) ×ˢ Ico R (2 * R)).filter (fun p ↦ (h₁' : ℤ) * p.2 - (h₂' : ℤ) * p.1 = d')`.
         If `Sol = ∅`, `Sol.card = 0 ≤ 2 * g * R / H₀`!
         If `Sol.Nonempty`, pick `(r₁⁰, r₂⁰) ∈ Sol`! For ANY `(r₁, r₂) ∈ Sol`:
         `(h₁' : ℤ) * ((r₂ : ℤ) - r₂⁰) = (h₂' : ℤ) * ((r₁ : ℤ) - r₁⁰)`.
         Since `IsCoprime (h₁' : ℤ) (h₂' : ℤ)` (`hcop.isCoprime`), `(h₁' : ℤ) ∣ ((r₁ : ℤ) - r₁⁰)` (`IsCoprime.dvd_of_dvd_mul_left`),
         so `r₁ % h₁' = r₁⁰ % h₁'` (`Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr` + `exact_mod_cast`), AND `r₁` uniquely determines `r₂` (`since h₁' > 0`)!
         Now map `(r₁, r₂) ∈ Sol ↦ (r₁ - R) / h₁' ∈ Finset.range (R / h₁' + 1)`!
         Why is `(r₁, r₂) ↦ (r₁ - R) / h₁'` injective on `Sol`?!
         Suppose `(r₁ - R) / h₁' = (r₁* - R) / h₁'` for `(r₁, r₂), (r₁*, r₂*) ∈ Sol`:
         WLOG `r₁ ≤ r₁*`; then `(r₁* - R) - (r₁ - R) = r₁* - r₁` is `< h₁'` (`since same quotient mod h₁'`) AND divisible by `h₁'` (`since r₁ % h₁' = r₁* % h₁'`), so `r₁ = r₁*`, hence `r₂ = r₂*`!
         Thus `(Sol.card : ℝ) ≤ ((R / h₁' + 1 : ℕ) : ℝ) ≤ (R : ℝ) / (h₁' : ℝ) + 1`.
         Since `H₀ ≤ h₁ = g * h₁'`, `(H₀ : ℝ) / (g : ℝ) ≤ (h₁' : ℝ)`, so `(R : ℝ) / (h₁' : ℝ) ≤ (g : ℝ) * (R : ℝ) / (H₀ : ℝ)`.
         And since **`H₀ ≤ R`** and `1 ≤ g`, `1 ≤ (g : ℝ) * (R : ℝ) / (H₀ : ℝ)`, giving `(Sol.card : ℝ) ≤ 2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ)`!
     * Combine: `(4 * H₀^2 / g^2) * (8 * Q / g) * (2 * g * R / H₀) = 64 * H₀ * R * Q * (1 / g^2)`, summed over `g` giving `≤ 128 * H₀ * R * Q`!
   - For `R < H₀`: biject `OffDiag H₀ R Q` with `OffDiag R H₀ Q` via `((h₁, r₁), (h₂, r₂)) ↦ ((r₂, h₁), (r₁, h₂))` (`involutive!`, `((r₂ : ℤ) * h₁ - r₁ * h₂).natAbs = ((h₁ : ℤ) * r₂ - h₂ * r₁).natAbs`), apply `card_offdiag_le_of_le hRH.le`, and `ring`!
4. **`norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le` (~160 lines)**:
   - Set `B_cnt : ℕ := (2 * H₀ * R) / Q + 1` (`note (B_cnt : ℝ) ≤ 4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ)` since `Q ≤ 2 * H₀ * R`!).
   - Define the **pure-`ℕ` bucket map** `bkt (hr : ℕ × ℕ) : ℕ := (hr.1 * R ^ 2) / (hr.2 * Q)` and `P_bkt (b : ℕ) := (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)).filter (fun hr ↦ bkt hr = b)`.
   - Verify two 8-line `ℕ` lemmas:
     * **Range**: for `hr = (h, r) ∈ Ico H₀ (2 * H₀) ×ˢ Ico R (2 * R)`, `bkt hr < B_cnt`:
       since `2 * H₀ * R < B_cnt * Q` (`Nat.lt_mul_div_succ`), multiplying by `r ≥ R` gives `h * R^2 < 2 * H₀ * R^2 ≤ 2 * H₀ * R * r < B_cnt * (r * Q)`, so `(h * R^2) / (r * Q) < B_cnt` (`Nat.div_lt_iff_lt_mul`)!
       Hence `Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R) = (Finset.range B_cnt).biUnion P_bkt` (`pairwiseDisjoint` since `bkt hr = b`!).
     * **Same-bucket cross-product bound**: if `bkt (h₁, r₁) = b = bkt (h₂, r₂)` (`r_i ∈ [R, 2 * R)`):
       `b * (r₁ * Q) ≤ h₁ * R^2 < (b + 1) * (r₁ * Q)` (`Nat.mul_div_le`, `Nat.lt_mul_div_succ`), multiply by `r₂`;
       `b * (r₂ * Q) ≤ h₂ * R^2 < (b + 1) * (r₂ * Q)`, multiply by `r₁`!
       Both `h₁ * r₂ * R^2` and `h₂ * r₁ * R^2` lie in `[b * r₁ * r₂ * Q, b * r₁ * r₂ * Q + r₁ * r₂ * Q)`, so
       `((h₁ : ℤ) * r₂ - (h₂ : ℤ) * r₁).natAbs * R^2 < r₁ * r₂ * Q < 4 * Q * R^2`, cancelling `R^2 > 0` gives **`((h₁ : ℤ) * r₂ - (h₂ : ℤ) * r₁).natAbs ≤ 4 * Q`**!
   - Apply Cauchy–Schwarz over `(b, m) ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂` (`exactly like AllScaleBilinearExpSum.lean lines 490–514`!).
   - Expand `∑ b ∈ range B_cnt, ∑ m ∈ Ico M₁ M₂, ‖Z b m‖^2`:
     * Split each `(p₁, p₂) ∈ P_bkt b ×ˢ P_bkt b` into `p₁.1 * p₂.2 = p₂.1 * p₁.2` (`Diag`) vs `p₁.1 * p₂.2 ≠ p₂.1 * p₁.2` (`OffDiag`)!
     * Note `η : ℕ → ℂ` satisfies `‖η h‖ ≤ 1` (`Complex.abs_re_le_norm` bounds `(η p₁.1 * starRingEnd ℂ (η p₂.1) * ...).re ≤ ‖η p₁.1‖ * ‖η p₂.1‖ * |β p₁.2| * |β p₂.2| * ‖∑_m ...‖ ≤ B_max^2 * ‖∑_m ...‖`!)!
     * For every `(p₁, p₂)` with `p₁.1 * p₂.2 = p₂.1 * p₁.2`: `(X * p₁.1 / (m * p₁.2)) - (X * p₂.1 / (m * p₂.2)) = 0` (`field_simp`!), so `e(0) = 1`, `‖η p₁.1‖ * ‖η p₂.1‖ * |β p₁.2| * |β p₂.2| ≤ B_max^2`, and `(M_int p₁.2 p₂.2).card ≤ M₂ - M₁`!
       Since `(Finset.range B_cnt).biUnion (fun b ↦ (P_bkt b ×ˢ P_bkt b).filter ...) ⊆ Diag`, `Finset.sum_le_sum_of_subset_of_nonneg` + `card_diag_mul_eq_Ico_le` bounds the diagonal sum across ALL `b` by `((M₂ - M₁ : ℕ) : ℝ) * B_max^2 * (8 * H₀ * R * (1 + Real.log (2 * R)))`!
     * For every `(p₁, p₂)` in the same `P_bkt b` with `p₁.1 * p₂.2 ≠ p₂.1 * p₁.2`: set `d_abs := ((p₁.1 : ℤ) * p₂.2 - (p₂.1 : ℤ) * p₁.2).natAbs ∈ [1, 4 * Q]`, and `Y := X * (d_abs : ℝ) / ((p₁.2 : ℝ) * (p₂.2 : ℝ))`!
       Notice `X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) - X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ) = ± (Y / (m : ℝ))` (`exact analogue of norm_sum_typeII_pair_all_pos_le`, `AllScaleBilinearExpSum.lean` lines `130–224`!)!
       Applying `norm_sum_e_div_dyadic_all_pos_le` to `m ∈ Ico A' B'` (`5 ≤ M₁ ≤ A' < B' ≤ M₂ ≤ 2 * A'`) gives `≤ E_disp`, where:
       - `8 * (A'^2 / Y) ≤ 8 * (M₂^2 * (2 * R)^2 / X) = 32 * ((M₂ : ℝ)^2 * (R : ℝ)^2 / X)` (`since d_abs ≥ 1` and `r_i ≤ 2 * R`),
       - `16 * (Y / A'^2) ≤ 16 * (4 * X * Q / (M₁^2 * R^2)) = 64 * (X * (Q : ℝ) / ((M₁ : ℝ)^2 * (R : ℝ)^2))` (`since d_abs ≤ 4 * Q` and `r_i ≥ R`),
       - `400 * √(Y / A') ≤ 400 * √(4 * X * Q / (M₁ * R^2)) = 800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ)^2))`!
       Since `(Finset.range B_cnt).biUnion (fun b ↦ (P_bkt b ×ˢ P_bkt b).filter ...) ⊆ OffDiag`, `card_offdiag_mul_sub_Ico_le` bounds the off-diagonal sum across ALL `b` by `B_max^2 * (128 * H₀ * R * Q) * E_disp`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Asymmetric Vaughan Type-`I_2` coefficient `∑_{a*c = m, a ≤ U_cut, c ≤ V_cut} μ(a) Λ(c)`. -/
noncomputable def vaughanTypeIAsymCoeff (U_cut V_cut m : ℕ) : ℝ :=
  ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ U_cut ∧ ac.2 ≤ V_cut),
    (ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2

/-- **T116.1 (Exact Asymmetric Finite Vaughan Convolution Identity)**:
Decouples `μ_{≤ U_cut}` and `Λ_{≤ V_cut}` for `max U_cut V_cut < k`, shrinking Type `I_2` to `m ≤ U_cut * V_cut`
while keeping `m > U_cut` on the outer Type-`II` sum. -/
theorem vaughan_vonMangoldt_asym_eq {U_cut V_cut k : ℕ}
    (hU : 1 ≤ U_cut) (hV : 1 ≤ V_cut) (hk : max U_cut V_cut < k) :
    ArithmeticFunction.vonMangoldt k =
      (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
        (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) -
      (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
        vaughanTypeIAsymCoeff U_cut V_cut mb.1) -
      (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
        vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) := by
  have _ := hU
  have _ := hV
  have hk0 : k ≠ 0 := by omega
  have hkV : V_cut < k := lt_of_le_of_lt (le_max_right U_cut V_cut) hk
  let μU : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if 1 ≤ n ∧ n ≤ U_cut then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩
  let ΛV : ArithmeticFunction ℝ :=
    ⟨fun n ↦ if 1 ≤ n ∧ n ≤ V_cut then ArithmeticFunction.vonMangoldt n else 0, by simp⟩
  let ζR : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let μR : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have halg :
      ((μR - μU) * ζR) * (ArithmeticFunction.vonMangoldt - ΛV) =
        μR * (ζR * ArithmeticFunction.vonMangoldt) -
        (μR * ζR) * ΛV -
        μU * (ζR * ArithmeticFunction.vonMangoldt) +
        (μU * ΛV) * ζR := by
    ring
  have hval := congr_arg (fun f : ArithmeticFunction ℝ ↦ f k) halg
  have hζΛ : ζR * ArithmeticFunction.vonMangoldt = ArithmeticFunction.log :=
    ArithmeticFunction.zeta_mul_vonMangoldt
  have hμlog : μR * ArithmeticFunction.log = ArithmeticFunction.vonMangoldt :=
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  have hμζ : μR * ζR = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hΛVk : ((μR * ζR) * ΛV) k = 0 := by
    rw [hμζ, one_mul]
    change (if 1 ≤ k ∧ k ≤ V_cut then ArithmeticFunction.vonMangoldt k else 0) = 0
    simp [Nat.not_le.mpr hkV]
  have hμUlog :
      (μU * (ζR * ArithmeticFunction.vonMangoldt)) k =
        ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
          (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) := by
    rw [hζΛ, ArithmeticFunction.mul_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hab
    have hab1 : 1 ≤ ab.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using hab.1.symm))
    change (if 1 ≤ ab.1 ∧ ab.1 ≤ U_cut then (ArithmeticFunction.moebius ab.1 : ℝ) else 0) *
        Real.log (ab.2 : ℝ) =
      if ab.1 ≤ U_cut then (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) else 0
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 h1.2)
    · exact False.elim (h1 ⟨hab1, h2⟩)
    · simp
  have hμUΛV : ∀ m : ℕ, (μU * ΛV) m = vaughanTypeIAsymCoeff U_cut V_cut m := by
    intro m
    rw [ArithmeticFunction.mul_apply]
    unfold vaughanTypeIAsymCoeff
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ac hac ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hac
    have hm0 : m ≠ 0 := hac.2
    have ha0 : 1 ≤ ac.1 := Nat.pos_of_ne_zero (fun h ↦ hm0 (by simpa [h] using hac.1.symm))
    have hc0 : 1 ≤ ac.2 := Nat.pos_of_ne_zero (fun h ↦ hm0 (by simpa [h] using hac.1.symm))
    change (if 1 ≤ ac.1 ∧ ac.1 ≤ U_cut then (ArithmeticFunction.moebius ac.1 : ℝ) else 0) *
        (if 1 ≤ ac.2 ∧ ac.2 ≤ V_cut then ArithmeticFunction.vonMangoldt ac.2 else 0) =
      if ac.1 ≤ U_cut ∧ ac.2 ≤ V_cut then
        (ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2 else 0
    split_ifs <;> simp_all
  have hI_zero : ∀ {m : ℕ}, U_cut * V_cut < m → vaughanTypeIAsymCoeff U_cut V_cut m = 0 := by
    intro m hm
    unfold vaughanTypeIAsymCoeff
    refine Finset.sum_eq_zero fun ac hac ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hac
    exfalso
    nlinarith [hac.1.1, hac.2.1, hac.2.2]
  have hI_term :
      ((μU * ΛV) * ζR) k =
        ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
          vaughanTypeIAsymCoeff U_cut V_cut mb.1 := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun mb hmb ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hmb
    have hb0 : mb.2 ≠ 0 := fun h ↦ hk0 (by simpa [h] using hmb.1.symm)
    have hζb : ζR mb.2 = 1 := by simp [ζR, hb0]
    rw [hζb, mul_one, hμUΛV]
    split_ifs with hle
    · rfl
    · exact hI_zero (Nat.lt_of_not_ge hle)
  have hA_eq : ∀ m : ℕ, ((μR - μU) * ζR) m =
      if U_cut < m then -vaughanTypeIICoeff U_cut m else 0 := by
    intro m
    have hsub : (μR - μU) * ζR = 1 - μU * ζR := by
      rw [sub_mul, hμζ]
    rw [hsub]
    change (1 : ArithmeticFunction ℝ) m - (μU * ζR) m =
      if U_cut < m then -vaughanTypeIICoeff U_cut m else 0
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [ArithmeticFunction.map_zero]
    · by_cases hmU : U_cut < m
      · have hm1 : m ≠ 1 := by omega
        have h1m : (1 : ArithmeticFunction ℝ) m = 0 := by simp [hm1]
        have hμUζ : (μU * ζR) m = vaughanTypeIICoeff U_cut m := by
          rw [ArithmeticFunction.coe_mul_zeta_apply]
          unfold vaughanTypeIICoeff
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
          change (if 1 ≤ a ∧ a ≤ U_cut then (ArithmeticFunction.moebius a : ℝ) else 0) =
            if a ≤ U_cut then (ArithmeticFunction.moebius a : ℝ) else 0
          split_ifs <;> simp_all
        simp [hmU, h1m, hμUζ]
      · have hmle : m ≤ U_cut := Nat.le_of_not_gt hmU
        have hμUζ : (μU * ζR) m = (μR * ζR) m := by
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
          have haU : a ≤ U_cut := le_trans (Nat.le_of_dvd hmpos (Nat.dvd_of_mem_divisors ha)) hmle
          change (if 1 ≤ a ∧ a ≤ U_cut then (ArithmeticFunction.moebius a : ℝ) else 0) =
            (ArithmeticFunction.moebius a : ℝ)
          simp [ha1, haU]
        simp [hmU, hμUζ, hμζ]
  have hLHS :
      (((μR - μU) * ζR) * (ArithmeticFunction.vonMangoldt - ΛV)) k =
        -(∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
            vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) := by
    rw [ArithmeticFunction.mul_apply, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun mr hmr ↦ ?_
    rw [Nat.mem_divisorsAntidiagonal] at hmr
    have hr1 : 1 ≤ mr.2 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using hmr.1.symm))
    change ((μR - μU) * ζR) mr.1 * (ArithmeticFunction.vonMangoldt mr.2 - ΛV mr.2) =
      if U_cut < mr.1 ∧ V_cut < mr.2 then
        -(vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) else 0
    rw [hA_eq mr.1]
    change (if U_cut < mr.1 then -vaughanTypeIICoeff U_cut mr.1 else 0) *
        (ArithmeticFunction.vonMangoldt mr.2 -
          if 1 ≤ mr.2 ∧ mr.2 ≤ V_cut then ArithmeticFunction.vonMangoldt mr.2 else 0) =
      if U_cut < mr.1 ∧ V_cut < mr.2 then
        -(vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) else 0
    by_cases h1 : U_cut < mr.1 <;> by_cases h2 : V_cut < mr.2
    · have hnot : ¬(1 ≤ mr.2 ∧ mr.2 ≤ V_cut) := fun h ↦ by omega
      simp [h1, h2, hnot]
    · have hle : mr.2 ≤ V_cut := Nat.le_of_not_gt h2
      simp [h1, h2, hr1, hle]
    · simp [h1, h2]
    · simp [h1, h2]
  have hRHS_main :
      (μR * (ζR * ArithmeticFunction.vonMangoldt)) k = ArithmeticFunction.vonMangoldt k := by
    rw [hζΛ, hμlog]
  change (((μR - μU) * ζR) * (ArithmeticFunction.vonMangoldt - ΛV)) k =
    (μR * (ζR * ArithmeticFunction.vonMangoldt)) k -
      ((μR * ζR) * ΛV) k -
      (μU * (ζR * ArithmeticFunction.vonMangoldt)) k +
      ((μU * ΛV) * ζR) k at hval
  rw [hLHS, hRHS_main, hΛVk, hμUlog, hI_term] at hval
  linarith

/-- **T116.2 (Pointwise Bound on `vaughanTypeIAsymCoeff`)**:
For all `U_cut, V_cut, m : ℕ`, `|vaughanTypeIAsymCoeff U_cut V_cut m| ≤ Real.log (m : ℝ)`. -/
theorem abs_vaughanTypeIAsymCoeff_le (U_cut V_cut m : ℕ) :
    |vaughanTypeIAsymCoeff U_cut V_cut m| ≤ Real.log (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · unfold vaughanTypeIAsymCoeff
    simp
  · unfold vaughanTypeIAsymCoeff
    have h1 : |∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ U_cut ∧ ac.2 ≤ V_cut),
        (ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2| ≤
        ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ U_cut ∧ ac.2 ≤ V_cut),
          |(ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ U_cut ∧ ac.2 ≤ V_cut),
        |(ArithmeticFunction.moebius ac.1 : ℝ) * ArithmeticFunction.vonMangoldt ac.2| ≤
        ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ U_cut ∧ ac.2 ≤ V_cut),
          ArithmeticFunction.vonMangoldt ac.2 := by
      refine Finset.sum_le_sum fun ac _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hμ : |(ArithmeticFunction.moebius ac.1 : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := ac.1))
      simpa using mul_le_mul_of_nonneg_right hμ ArithmeticFunction.vonMangoldt_nonneg
    have h3 : ∑ ac ∈ m.divisorsAntidiagonal.filter (fun ac ↦ ac.1 ≤ U_cut ∧ ac.2 ≤ V_cut),
        ArithmeticFunction.vonMangoldt ac.2 ≤
        ∑ ac ∈ m.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ac.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have h4 : ∑ ac ∈ m.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ac.2 =
        Real.log (m : ℝ) := by
      have hswap : ∑ ac ∈ m.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ac.2 =
          ∑ c ∈ m.divisors, ArithmeticFunction.vonMangoldt c :=
        Nat.sum_divisorsAntidiagonal' (f := fun _ c ↦ ArithmeticFunction.vonMangoldt c)
      exact hswap.trans ArithmeticFunction.vonMangoldt_sum
    exact h1.trans (h2.trans (h3.trans_eq h4))

private lemma card_Ico_dvd_le_t116 {A d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d) :
    (((Finset.Ico A (2 * A)).filter (fun x ↦ d ∣ x)).card : ℝ) ≤ 2 * (A : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcard : ((Finset.Ico A (2 * A)).filter (fun x ↦ d ∣ x)).card ≤ (2 * A - 1) / d := by
    have hinj :
        ((Finset.Ico A (2 * A)).filter (fun x ↦ d ∣ x)).card ≤
          (Finset.Icc 1 ((2 * A - 1) / d)).card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ x / d) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
        have hq_pos : 1 ≤ x / d := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2) hd
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hq_pos, Nat.div_le_div_right (by omega)⟩
      · intro x hx y hy hxy
        dsimp only at hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        calc
          x = d * (x / d) := (Nat.mul_div_cancel' hx.2).symm
          _ = d * (y / d) := by rw [hxy]
          _ = y := Nat.mul_div_cancel' hy.2
    simpa [Nat.card_Icc] using hinj
  have hmul : ((2 * A - 1) / d) * d ≤ 2 * A :=
    (Nat.div_mul_le_self (2 * A - 1) d).trans (by omega)
  have hcard_mul : (((Finset.Ico A (2 * A)).filter (fun x ↦ d ∣ x)).card : ℝ) * (d : ℝ) ≤
      2 * (A : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right d hcard).trans hmul
  exact (le_div_iff₀ hd_pos).mpr hcard_mul

/-- **T116.3 (Divisor-Free Coprime `(h', r')` Diagonal Count Bound)**:
Counts solutions to `h₁ * r₂ = h₂ * r₁` in `(Ico H₀ (2 H₀) ×ˢ Ico R (2 R))^2` with zero divisor-function loss. -/
theorem card_diag_mul_eq_Ico_le {H₀ R : ℕ} (hH₀ : 1 ≤ H₀) (hR : 1 ≤ R) :
    ((((Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)) ×ˢ
        (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))).filter
      (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℝ) ≤
      8 * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) := by
  let Box : Finset (ℕ × ℕ) := Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)
  have hcard_eq :
      (((Box ×ˢ Box).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℝ) =
        ∑ p₁ ∈ Box, ((Box.filter (fun p₂ ↦ p₁.1 * p₂.2 = p₂.1 * p₁.2)).card : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have hfiber_le : ∀ p₁ ∈ Box,
      ((Box.filter (fun p₂ ↦ p₁.1 * p₂.2 = p₂.1 * p₁.2)).card : ℝ) ≤
        2 * ∑ d ∈ Finset.Icc 1 (2 * R),
          if d ∣ p₁.1 ∧ d ∣ p₁.2 then (d : ℝ) else 0 := by
    intro p₁ hp₁
    rcases p₁ with ⟨h₁, r₁⟩
    dsimp [Box] at hp₁
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp₁
    set g₁ : ℕ := Nat.gcd h₁ r₁
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left r₁ (by omega)
    have hg₁_dvd_h : g₁ ∣ h₁ := Nat.gcd_dvd_left h₁ r₁
    have hg₁_dvd_r : g₁ ∣ r₁ := Nat.gcd_dvd_right h₁ r₁
    have hg₁_le_2R : g₁ ≤ 2 * R := (Nat.le_of_dvd (by omega) hg₁_dvd_r).trans hp₁.2.2.le
    set h₁' : ℕ := h₁ / g₁
    set r₁' : ℕ := r₁ / g₁
    have hcop : Nat.Coprime h₁' r₁' := Nat.coprime_div_gcd_div_gcd hg₁_pos
    have hh₁_eq : h₁ = g₁ * h₁' := (Nat.mul_div_cancel' hg₁_dvd_h).symm
    have hr₁_eq : r₁ = g₁ * r₁' := (Nat.mul_div_cancel' hg₁_dvd_r).symm
    have hr₁'_pos : 0 < r₁' := Nat.div_pos (Nat.le_of_dvd (by omega) hg₁_dvd_r) hg₁_pos
    have hcard_le :
        (Box.filter (fun p₂ ↦ h₁ * p₂.2 = p₂.1 * r₁)).card ≤ (Finset.Ico 1 (2 * g₁)).card := by
      refine Finset.card_le_card_of_injOn (fun p₂ ↦ p₂.2 / r₁') ?_ ?_
      · intro p₂ hp₂
        rw [Finset.mem_coe, Finset.mem_filter] at hp₂
        have hp₂_box := hp₂.1
        dsimp [Box] at hp₂_box
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp₂_box
        have hmul_eq : g₁ * (h₁' * p₂.2) = g₁ * (p₂.1 * r₁') := by
          calc
            g₁ * (h₁' * p₂.2) = (g₁ * h₁') * p₂.2 := by ring
            _ = h₁ * p₂.2 := by rw [← hh₁_eq]
            _ = p₂.1 * r₁ := hp₂.2
            _ = p₂.1 * (g₁ * r₁') := by rw [← hr₁_eq]
            _ = g₁ * (p₂.1 * r₁') := by ring
        have hred : h₁' * p₂.2 = p₂.1 * r₁' := Nat.eq_of_mul_eq_mul_left hg₁_pos hmul_eq
        have hdvd_mul : r₁' ∣ h₁' * p₂.2 := ⟨p₂.1, by linarith⟩
        have hdvd_r₂ : r₁' ∣ p₂.2 := hcop.symm.dvd_of_dvd_mul_left hdvd_mul
        have hr₂_eq : p₂.2 = r₁' * (p₂.2 / r₁') := (Nat.mul_div_cancel' hdvd_r₂).symm
        have hg₂_ge1 : 1 ≤ p₂.2 / r₁' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_r₂) hr₁'_pos
        have hg₂_lt : p₂.2 / r₁' < 2 * g₁ := by
          have hlt_r : r₁' * (p₂.2 / r₁') < r₁' * (2 * g₁) := by
            calc
              r₁' * (p₂.2 / r₁') = p₂.2 := hr₂_eq.symm
              _ < 2 * R := hp₂_box.2.2
              _ ≤ 2 * r₁ := by omega
              _ = 2 * (g₁ * r₁') := by rw [← hr₁_eq]
              _ = r₁' * (2 * g₁) := by ring
          exact Nat.lt_of_mul_lt_mul_left hlt_r
        rw [Finset.mem_coe, Finset.mem_Ico]
        exact ⟨hg₂_ge1, hg₂_lt⟩
      · intro p₂ hp₂ q₂ hq₂ hdiv_eq
        dsimp only at hdiv_eq
        rw [Finset.mem_coe, Finset.mem_filter] at hp₂ hq₂
        have hred_p : h₁' * p₂.2 = p₂.1 * r₁' := by
          have : g₁ * (h₁' * p₂.2) = g₁ * (p₂.1 * r₁') := by
            calc
              g₁ * (h₁' * p₂.2) = h₁ * p₂.2 := by rw [← mul_assoc, ← hh₁_eq]
              _ = p₂.1 * r₁ := hp₂.2
              _ = g₁ * (p₂.1 * r₁') := by rw [hr₁_eq]; ring
          exact Nat.eq_of_mul_eq_mul_left hg₁_pos this
        have hred_q : h₁' * q₂.2 = q₂.1 * r₁' := by
          have : g₁ * (h₁' * q₂.2) = g₁ * (q₂.1 * r₁') := by
            calc
              g₁ * (h₁' * q₂.2) = h₁ * q₂.2 := by rw [← mul_assoc, ← hh₁_eq]
              _ = q₂.1 * r₁ := hq₂.2
              _ = g₁ * (q₂.1 * r₁') := by rw [hr₁_eq]; ring
          exact Nat.eq_of_mul_eq_mul_left hg₁_pos this
        have hdvd_p : r₁' ∣ p₂.2 := hcop.symm.dvd_of_dvd_mul_left ⟨p₂.1, by linarith⟩
        have hdvd_q : r₁' ∣ q₂.2 := hcop.symm.dvd_of_dvd_mul_left ⟨q₂.1, by linarith⟩
        have hr₂_eq : p₂.2 = q₂.2 := by
          calc
            p₂.2 = r₁' * (p₂.2 / r₁') := (Nat.mul_div_cancel' hdvd_p).symm
            _ = r₁' * (q₂.2 / r₁') := by rw [hdiv_eq]
            _ = q₂.2 := Nat.mul_div_cancel' hdvd_q
        have hh₂_eq : p₂.1 = q₂.1 := by
          have : p₂.1 * r₁' = q₂.1 * r₁' := by
            calc
              p₂.1 * r₁' = h₁' * p₂.2 := hred_p.symm
              _ = h₁' * q₂.2 := by rw [hr₂_eq]
              _ = q₂.1 * r₁' := hred_q
          exact Nat.eq_of_mul_eq_mul_right hr₁'_pos this
        ext <;> simp [hh₂_eq, hr₂_eq]
    have hcard_le2 : (Box.filter (fun p₂ ↦ h₁ * p₂.2 = p₂.1 * r₁)).card ≤ 2 * g₁ := by
      refine hcard_le.trans ?_
      rw [Nat.card_Ico]
      omega
    have hcard_R : ((Box.filter (fun p₂ ↦ h₁ * p₂.2 = p₂.1 * r₁)).card : ℝ) ≤ 2 * (g₁ : ℝ) := by
      exact_mod_cast hcard_le2
    have hg₁_sum : (g₁ : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (2 * R),
        if d ∣ h₁ ∧ d ∣ r₁ then (d : ℝ) else 0 := by
      have hmem : g₁ ∈ Finset.Icc 1 (2 * R) := Finset.mem_Icc.mpr ⟨hg₁_pos, hg₁_le_2R⟩
      have hnn : ∀ d ∈ Finset.Icc 1 (2 * R),
          0 ≤ (if d ∣ h₁ ∧ d ∣ r₁ then (d : ℝ) else 0) := by
        intro d _
        split_ifs <;> positivity
      have hsingle := Finset.single_le_sum hnn hmem
      simpa [hg₁_dvd_h, hg₁_dvd_r] using hsingle
    exact hcard_R.trans (mul_le_mul_of_nonneg_left hg₁_sum (by positivity))
  have hsum1 :
      (((Box ×ˢ Box).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℝ) ≤
        ∑ p₁ ∈ Box, 2 * ∑ d ∈ Finset.Icc 1 (2 * R),
          if d ∣ p₁.1 ∧ d ∣ p₁.2 then (d : ℝ) else 0 := by
    rw [hcard_eq]
    exact Finset.sum_le_sum hfiber_le
  have hsum2 :
      (∑ p₁ ∈ Box, 2 * ∑ d ∈ Finset.Icc 1 (2 * R),
          if d ∣ p₁.1 ∧ d ∣ p₁.2 then (d : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 (2 * R),
          2 * (d : ℝ) * (((Finset.Ico H₀ (2 * H₀)).filter (fun h ↦ d ∣ h)).card : ℝ) *
            (((Finset.Ico R (2 * R)).filter (fun r ↦ d ∣ r)).card : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp [Box]
    rw [Finset.sum_product]
    have hsplit :
        (∑ h ∈ Finset.Ico H₀ (2 * H₀), ∑ r ∈ Finset.Ico R (2 * R),
            2 * (if d ∣ h ∧ d ∣ r then (d : ℝ) else 0)) =
          ∑ h ∈ Finset.Ico H₀ (2 * H₀), ∑ r ∈ Finset.Ico R (2 * R),
            (2 * (d : ℝ)) * (if d ∣ h then (1 : ℝ) else 0) *
              (if d ∣ r then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hh : d ∣ h <;> by_cases hr : d ∣ r <;> simp [hh, hr]
    rw [hsplit]
    have hsum_h :
        (((Finset.Ico H₀ (2 * H₀)).filter (fun h ↦ d ∣ h)).card : ℝ) =
          ∑ h ∈ Finset.Ico H₀ (2 * H₀), if d ∣ h then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      rfl
    have hsum_r :
        (((Finset.Ico R (2 * R)).filter (fun r ↦ d ∣ r)).card : ℝ) =
          ∑ r ∈ Finset.Ico R (2 * R), if d ∣ r then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      rfl
    calc
      (∑ h ∈ Finset.Ico H₀ (2 * H₀), ∑ r ∈ Finset.Ico R (2 * R),
          (2 * (d : ℝ)) * (if d ∣ h then (1 : ℝ) else 0) * (if d ∣ r then (1 : ℝ) else 0))
          = ∑ h ∈ Finset.Ico H₀ (2 * H₀),
              (2 * (d : ℝ)) * (if d ∣ h then (1 : ℝ) else 0) *
                ∑ r ∈ Finset.Ico R (2 * R), (if d ∣ r then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = (2 * (d : ℝ)) * (∑ h ∈ Finset.Ico H₀ (2 * H₀), (if d ∣ h then (1 : ℝ) else 0)) *
            (∑ r ∈ Finset.Ico R (2 * R), (if d ∣ r then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = 2 * (d : ℝ) * (((Finset.Ico H₀ (2 * H₀)).filter (fun h ↦ d ∣ h)).card : ℝ) *
            (((Finset.Ico R (2 * R)).filter (fun r ↦ d ∣ r)).card : ℝ) := by
            rw [← hsum_h, ← hsum_r]
  have hsum3 :
      (∑ d ∈ Finset.Icc 1 (2 * R),
          2 * (d : ℝ) * (((Finset.Ico H₀ (2 * H₀)).filter (fun h ↦ d ∣ h)).card : ℝ) *
            (((Finset.Ico R (2 * R)).filter (fun r ↦ d ∣ r)).card : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 (2 * R),
          8 * (H₀ : ℝ) * (R : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hH_le := card_Ico_dvd_le_t116 hH₀ hd1
    have hR_le := card_Ico_dvd_le_t116 hR hd1
    calc
      2 * (d : ℝ) * (((Finset.Ico H₀ (2 * H₀)).filter (fun h ↦ d ∣ h)).card : ℝ) *
          (((Finset.Ico R (2 * R)).filter (fun r ↦ d ∣ r)).card : ℝ)
          ≤ 2 * (d : ℝ) * (2 * (H₀ : ℝ) / (d : ℝ)) * (2 * (R : ℝ) / (d : ℝ)) := by
            gcongr
      _ = 8 * (H₀ : ℝ) * (R : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
            field_simp [hd_pos.ne']
            ring
  have hH_le : (∑ d ∈ Finset.Icc 1 (2 * R), (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (2 * (R : ℝ)) := by
    have heq : (∑ d ∈ Finset.Icc 1 (2 * R), (1 : ℝ) / (d : ℝ)) = (harmonic (2 * R) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [one_div]
    rw [heq]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using harmonic_le_one_add_log (2 * R)
  calc
    (((Box ×ˢ Box).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 (2 * R), 8 * (H₀ : ℝ) * (R : ℝ) * ((1 : ℝ) / (d : ℝ)) :=
          hsum1.trans (hsum2.symm ▸ hsum3)
    _ = 8 * (H₀ : ℝ) * (R : ℝ) * ∑ d ∈ Finset.Icc 1 (2 * R), (1 : ℝ) / (d : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ 8 * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) := by
          gcongr

private lemma sum_Icc_inv_sq_le_sub_t116 :
    ∀ {N : ℕ}, 1 ≤ N → ∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ)
  | 0, h => by omega
  | 1, _ => by norm_num
  | N + 2, _ => by
      have hN1 : 1 ≤ N + 1 := by omega
      have ih := sum_Icc_inv_sq_le_sub_t116 hN1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 2)]
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      have hstep :
          (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) := by
        have hdiff :
            (1 : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) =
              1 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        rw [hdiff]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        push_cast
        nlinarith
      linarith

private lemma sum_Icc_inv_sq_le_two_t116 (N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · have h := sum_Icc_inv_sq_le_sub_t116 hN
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma card_offdiag_le_of_le_t116 {H₀ R Q : ℕ}
    (hH₀ : 1 ≤ H₀) (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hHR : H₀ ≤ R) :
    ((((Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)) ×ˢ
        (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))).filter
      (fun p ↦
        1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
        ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)).card : ℝ) ≤
      128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) := by
  let I_H := Finset.Ico H₀ (2 * H₀)
  let I_R := Finset.Ico R (2 * R)
  let Box := I_H ×ˢ I_R
  let OffDiag := (Box ×ˢ Box).filter (fun p ↦
    1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
    ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)
  have hfib_g :
      OffDiag.card =
        ∑ g ∈ Finset.Icc 1 (4 * Q), (OffDiag.filter (fun p ↦ Nat.gcd p.1.1 p.2.1 = g)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ Nat.gcd p.1.1 p.2.1) ?_
    intro p hp
    dsimp [OffDiag, Box, I_H] at hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_Ico] at hp
    have hg_pos : 1 ≤ Nat.gcd p.1.1 p.2.1 := Nat.gcd_pos_of_pos_left p.2.1 (by omega)
    have hg_dvd_det :
        (Nat.gcd p.1.1 p.2.1 : ℤ) ∣
          (p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ) := by
      have h1 : (Nat.gcd p.1.1 p.2.1 : ℤ) ∣ (p.1.1 : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left p.1.1 p.2.1)
      have h2 : (Nat.gcd p.1.1 p.2.1 : ℤ) ∣ (p.2.1 : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right p.1.1 p.2.1)
      exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    have hg_dvd_abs :
        Nat.gcd p.1.1 p.2.1 ∣
          ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs :=
      Int.natCast_dvd.mp hg_dvd_det
    have hg_le :
        Nat.gcd p.1.1 p.2.1 ≤
          ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs :=
      Nat.le_of_dvd (by omega) hg_dvd_abs
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hg_pos, hg_le.trans hp.2.2⟩
  have hg_bound : ∀ g ∈ Finset.Icc 1 (4 * Q),
      ((OffDiag.filter (fun p ↦ Nat.gcd p.1.1 p.2.1 = g)).card : ℝ) ≤
        64 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) * ((1 : ℝ) / (g : ℝ) ^ 2) := by
    intro g hg
    rw [Finset.mem_Icc] at hg
    have hg1 : 1 ≤ g := hg.1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    let OffDiag_g := OffDiag.filter (fun p ↦ Nat.gcd p.1.1 p.2.1 = g)
    let H_g := (I_H ×ˢ I_H).filter (fun hh ↦ Nat.gcd hh.1 hh.2 = g)
    let k_g : ℕ := (4 * Q) / g
    let D_g := (Finset.Icc (-(k_g : ℤ)) (k_g : ℤ)).erase 0
    let Sol : ℕ × ℕ → ℤ → Finset (ℕ × ℕ) := fun hh d' ↦
      (I_R ×ˢ I_R).filter (fun rr ↦
        (hh.1 : ℤ) * (rr.2 : ℤ) - (hh.2 : ℤ) * (rr.1 : ℤ) = (g : ℤ) * d')
    have hfib_hd :
        OffDiag_g.card =
          ∑ q ∈ H_g ×ˢ D_g,
            (OffDiag_g.filter (fun p ↦
              ((p.1.1, p.2.1),
                ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)) / (g : ℤ)) = q)).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro p hp
      dsimp [OffDiag_g, OffDiag, Box] at hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      have hp1 : p.1.1 ∈ I_H := (Finset.mem_product.mp hp.1.1.1).1
      have hp2 : p.2.1 ∈ I_H := (Finset.mem_product.mp hp.1.1.2).1
      have hgcd : Nat.gcd p.1.1 p.2.1 = g := hp.2
      have hd_bd := hp.1.2
      set dZ : ℤ := (p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)
      have hg_dvd_dZ : (g : ℤ) ∣ dZ := by
        have h1 : (g : ℤ) ∣ (p.1.1 : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hgcd ▸ Nat.gcd_dvd_left p.1.1 p.2.1)
        have h2 : (g : ℤ) ∣ (p.2.1 : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hgcd ▸ Nat.gcd_dvd_right p.1.1 p.2.1)
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
      rcases hg_dvd_dZ with ⟨d', hdZ_eq⟩
      have hd'_eq : dZ / (g : ℤ) = d' := by
        rw [hdZ_eq, Int.mul_ediv_cancel_left _ (by exact_mod_cast (by omega : g ≠ 0))]
      have hd'_ne : d' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdZ_eq
        simp [hdZ_eq] at hd_bd
      have hnatAbs_eq : dZ.natAbs = g * d'.natAbs := by
        rw [hdZ_eq, Int.natAbs_mul, Int.natAbs_natCast]
      have hd'_abs_le : d'.natAbs ≤ k_g := by
        dsimp [k_g]
        rw [Nat.le_div_iff_mul_le (by omega : 0 < g)]
        rw [mul_comm, ← hnatAbs_eq]
        exact hd_bd.2
      have hd'_mem : d' ∈ D_g := by
        dsimp [D_g]
        rw [Finset.mem_erase, Finset.mem_Icc]
        refine ⟨hd'_ne, ?_⟩
        omega
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨?_, ?_⟩
      · dsimp [H_g]
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp1, hp2⟩, hgcd⟩
      · change ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)) / (g : ℤ) ∈ D_g
        change dZ / (g : ℤ) ∈ D_g
        rw [hd'_eq]
        exact hd'_mem
    have hcard_fiber_le : ∀ q ∈ H_g ×ˢ D_g,
        (OffDiag_g.filter (fun p ↦
          ((p.1.1, p.2.1),
            ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)) / (g : ℤ)) = q)).card ≤
          (Sol q.1 q.2).card := by
      intro q hq
      rcases q with ⟨⟨h₁, h₂⟩, d'⟩
      refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.2, p.2.2)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        have hp_off := hp.1
        dsimp [OffDiag_g, OffDiag, Box] at hp_off
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product] at hp_off
        have hgcd : Nat.gcd p.1.1 p.2.1 = g := hp_off.2
        have hq_eq : ((p.1.1, p.2.1),
            ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)) / (g : ℤ)) = ((h₁, h₂), d') :=
          hp.2
        have hh1_eq : p.1.1 = h₁ := congrArg (fun z ↦ z.1.1) hq_eq
        have hh2_eq : p.2.1 = h₂ := congrArg (fun z ↦ z.1.2) hq_eq
        have hd'_eq : ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)) / (g : ℤ) = d' :=
          congrArg (fun z ↦ z.2) hq_eq
        have hg_dvd : (g : ℤ) ∣ (p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ) := by
          have h1 : (g : ℤ) ∣ (p.1.1 : ℤ) :=
            Int.natCast_dvd_natCast.mpr (hgcd ▸ Nat.gcd_dvd_left p.1.1 p.2.1)
          have h2 : (g : ℤ) ∣ (p.2.1 : ℤ) :=
            Int.natCast_dvd_natCast.mpr (hgcd ▸ Nat.gcd_dvd_right p.1.1 p.2.1)
          exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
        have hmul_eq : (h₁ : ℤ) * (p.2.2 : ℤ) - (h₂ : ℤ) * (p.1.2 : ℤ) = (g : ℤ) * d' := by
          rw [← hh1_eq, ← hh2_eq, ← hd'_eq]
          exact (Int.mul_ediv_cancel' hg_dvd).symm
        dsimp [Sol]
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp_off.1.1.1.2, hp_off.1.1.2.2⟩, hmul_eq⟩
      · intro p₁ hp₁ p₂ hp₂ hrr
        dsimp only at hrr
        rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        have hh11 : p₁.1.1 = h₁ := congrArg (fun z ↦ z.1.1) hp₁.2
        have hh12 : p₂.1.1 = h₁ := congrArg (fun z ↦ z.1.1) hp₂.2
        have hh21 : p₁.2.1 = h₂ := congrArg (fun z ↦ z.1.2) hp₁.2
        have hh22 : p₂.2.1 = h₂ := congrArg (fun z ↦ z.1.2) hp₂.2
        have hr1 : p₁.1.2 = p₂.1.2 := (Prod.ext_iff.mp hrr).1
        have hr2 : p₁.2.2 = p₂.2.2 := (Prod.ext_iff.mp hrr).2
        ext <;> simp [hh11, hh12, hh21, hh22, hr1, hr2]
    have hSol_le : ∀ hh ∈ H_g, ∀ d' ∈ D_g,
        ((Sol hh d').card : ℝ) ≤ 2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ) := by
      intro hh hhh d' _
      rcases hh with ⟨h₁, h₂⟩
      dsimp [H_g, I_H] at hhh
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hhh
      have hgcd : Nat.gcd h₁ h₂ = g := hhh.2
      set h₁' : ℕ := h₁ / g
      set h₂' : ℕ := h₂ / g
      have hcop : Nat.Coprime h₁' h₂' := by
        simpa [h₁', h₂', hgcd] using Nat.coprime_div_gcd_div_gcd (by omega : 0 < Nat.gcd h₁ h₂)
      have hh₁_eq : h₁ = g * h₁' := (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left h₁ h₂)).symm
      have hh₂_eq : h₂ = g * h₂' := (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right h₁ h₂)).symm
      have hh₁'_pos : 0 < h₁' :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (hgcd ▸ Nat.gcd_dvd_left h₁ h₂)) hg1
      by_cases hne : (Sol (h₁, h₂) d').Nonempty
      · rcases hne with ⟨⟨r₁₀, r₂₀⟩, hr₀⟩
        have hSol_sub : ∀ rr ∈ Sol (h₁, h₂) d',
            (h₁' : ℤ) ∣ ((rr.1 : ℤ) - (r₁₀ : ℤ)) ∧
              (h₁' : ℤ) * (rr.2 : ℤ) - (h₂' : ℤ) * (rr.1 : ℤ) = d' := by
          intro rr hrr
          dsimp [Sol] at hrr hr₀
          rw [Finset.mem_filter] at hrr hr₀
          have hred : (h₁' : ℤ) * (rr.2 : ℤ) - (h₂' : ℤ) * (rr.1 : ℤ) = d' := by
            have hh1Z : (g : ℤ) * (h₁' : ℤ) = (h₁ : ℤ) := by exact_mod_cast hh₁_eq.symm
            have hh2Z : (g : ℤ) * (h₂' : ℤ) = (h₂ : ℤ) := by exact_mod_cast hh₂_eq.symm
            have : (g : ℤ) * ((h₁' : ℤ) * (rr.2 : ℤ) - (h₂' : ℤ) * (rr.1 : ℤ)) =
                (g : ℤ) * d' := by
              calc
                (g : ℤ) * ((h₁' : ℤ) * (rr.2 : ℤ) - (h₂' : ℤ) * (rr.1 : ℤ))
                    = ((g : ℤ) * (h₁' : ℤ)) * (rr.2 : ℤ) - ((g : ℤ) * (h₂' : ℤ)) * (rr.1 : ℤ) := by
                      ring
                _ = (h₁ : ℤ) * (rr.2 : ℤ) - (h₂ : ℤ) * (rr.1 : ℤ) := by
                      rw [hh1Z, hh2Z]
                _ = (g : ℤ) * d' := hrr.2
            exact mul_left_cancel₀ (by exact_mod_cast (by omega : g ≠ 0)) this
          have hred0 : (h₁' : ℤ) * (r₂₀ : ℤ) - (h₂' : ℤ) * (r₁₀ : ℤ) = d' := by
            have hh1Z : (g : ℤ) * (h₁' : ℤ) = (h₁ : ℤ) := by exact_mod_cast hh₁_eq.symm
            have hh2Z : (g : ℤ) * (h₂' : ℤ) = (h₂ : ℤ) := by exact_mod_cast hh₂_eq.symm
            have : (g : ℤ) * ((h₁' : ℤ) * (r₂₀ : ℤ) - (h₂' : ℤ) * (r₁₀ : ℤ)) =
                (g : ℤ) * d' := by
              calc
                (g : ℤ) * ((h₁' : ℤ) * (r₂₀ : ℤ) - (h₂' : ℤ) * (r₁₀ : ℤ))
                    = ((g : ℤ) * (h₁' : ℤ)) * (r₂₀ : ℤ) - ((g : ℤ) * (h₂' : ℤ)) * (r₁₀ : ℤ) := by
                      ring
                _ = (h₁ : ℤ) * (r₂₀ : ℤ) - (h₂ : ℤ) * (r₁₀ : ℤ) := by
                      rw [hh1Z, hh2Z]
                _ = (g : ℤ) * d' := hr₀.2
            exact mul_left_cancel₀ (by exact_mod_cast (by omega : g ≠ 0)) this
          have hdiff : (h₁' : ℤ) * ((rr.2 : ℤ) - (r₂₀ : ℤ)) =
              (h₂' : ℤ) * ((rr.1 : ℤ) - (r₁₀ : ℤ)) := by
            linarith
          have hdvd_mul : (h₁' : ℤ) ∣ (h₂' : ℤ) * ((rr.1 : ℤ) - (r₁₀ : ℤ)) :=
            ⟨(rr.2 : ℤ) - (r₂₀ : ℤ), hdiff.symm⟩
          have hdvd : (h₁' : ℤ) ∣ ((rr.1 : ℤ) - (r₁₀ : ℤ)) :=
            hcop.isCoprime.dvd_of_dvd_mul_left hdvd_mul
          exact ⟨hdvd, hred⟩
        have hSol_card : (Sol (h₁, h₂) d').card ≤ R / h₁' + 1 := by
          have hinj : (Sol (h₁, h₂) d').card ≤ (Finset.range (R / h₁' + 1)).card := by
            refine Finset.card_le_card_of_injOn (fun rr ↦ (rr.1 - R) / h₁') ?_ ?_
            · intro rr hrr
              dsimp only
              rw [Finset.mem_coe] at hrr ⊢
              dsimp [Sol, I_R] at hrr
              rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hrr
              rw [Finset.mem_range]
              have hdiv_le : (rr.1 - R) / h₁' ≤ R / h₁' :=
                Nat.div_le_div_right (by omega)
              omega
            · intro rr₁ hrr₁ rr₂ hrr₂ hq_eq
              dsimp only at hq_eq
              rw [Finset.mem_coe] at hrr₁ hrr₂
              have hs₁ := hSol_sub rr₁ hrr₁
              have hs₂ := hSol_sub rr₂ hrr₂
              dsimp [Sol, I_R] at hrr₁ hrr₂
              rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hrr₁ hrr₂
              have hr₁_eq : rr₁.1 = rr₂.1 := by
                have hdvd_diff : (h₁' : ℤ) ∣ ((rr₂.1 : ℤ) - (rr₁.1 : ℤ)) := by
                  have := dvd_sub hs₂.1 hs₁.1
                  simpa [sub_sub_sub_cancel_right] using this
                have hd₁ := Nat.div_add_mod (rr₁.1 - R) h₁'
                have hd₂ := Nat.div_add_mod (rr₂.1 - R) h₁'
                have hm₁ := Nat.mod_lt (rr₁.1 - R) hh₁'_pos
                have hm₂ := Nat.mod_lt (rr₂.1 - R) hh₁'_pos
                rcases le_total rr₁.1 rr₂.1 with hle | hle
                · have hdvd_nat : h₁' ∣ rr₂.1 - rr₁.1 := by
                    apply Int.natCast_dvd_natCast.mp
                    have : ((rr₂.1 - rr₁.1 : ℕ) : ℤ) = (rr₂.1 : ℤ) - (rr₁.1 : ℤ) := by omega
                    rwa [this]
                  have hlt_h₁' : rr₂.1 - rr₁.1 < h₁' := by
                    rw [hq_eq] at hd₁
                    omega
                  have hzero : rr₂.1 - rr₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_h₁'
                  omega
                · have hdvd_nat : h₁' ∣ rr₁.1 - rr₂.1 := by
                    apply Int.natCast_dvd_natCast.mp
                    have : ((rr₁.1 - rr₂.1 : ℕ) : ℤ) = (rr₁.1 : ℤ) - (rr₂.1 : ℤ) := by omega
                    rw [this]
                    simpa [neg_sub] using dvd_neg.mpr hdvd_diff
                  have hlt_h₁' : rr₁.1 - rr₂.1 < h₁' := by
                    rw [hq_eq] at hd₁
                    omega
                  have hzero : rr₁.1 - rr₂.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_h₁'
                  omega
              have hr₂_eq : rr₁.2 = rr₂.2 := by
                have hs₁2 := hs₁.2
                rw [hr₁_eq] at hs₁2
                have hlin : (h₁' : ℤ) * (rr₁.2 : ℤ) = (h₁' : ℤ) * (rr₂.2 : ℤ) := by
                  linarith [hs₁2, hs₂.2]
                have hlin' : (rr₁.2 : ℤ) = (rr₂.2 : ℤ) :=
                  mul_left_cancel₀ (by exact_mod_cast hh₁'_pos.ne') hlin
                exact_mod_cast hlin'
              ext <;> simp [hr₁_eq, hr₂_eq]
          simpa [Finset.card_range] using hinj
        have hh₁'_pos_R : (0 : ℝ) < (h₁' : ℝ) := by exact_mod_cast hh₁'_pos
        have hH₀_pos_R : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
        have hdiv_le_R : ((R / h₁' : ℕ) : ℝ) ≤ (R : ℝ) / (h₁' : ℝ) := by
          rw [le_div_iff₀ hh₁'_pos_R]
          exact_mod_cast Nat.div_mul_le_self R h₁'
        have hH_le_gh : (H₀ : ℝ) ≤ (g : ℝ) * (h₁' : ℝ) := by
          exact_mod_cast (hhh.1.1.1.trans hh₁_eq.le)
        have hR_div_le : (R : ℝ) / (h₁' : ℝ) ≤ (g : ℝ) * (R : ℝ) / (H₀ : ℝ) := by
          rw [div_le_div_iff₀ hh₁'_pos_R hH₀_pos_R]
          calc
            (R : ℝ) * (H₀ : ℝ) ≤ (R : ℝ) * ((g : ℝ) * (h₁' : ℝ)) :=
              mul_le_mul_of_nonneg_left hH_le_gh (by positivity)
            _ = (g : ℝ) * (R : ℝ) * (h₁' : ℝ) := by ring
        have hone_le : (1 : ℝ) ≤ (g : ℝ) * (R : ℝ) / (H₀ : ℝ) := by
          rw [one_le_div hH₀_pos_R]
          have hHR_R : (H₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hHR
          have h1g_R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
          nlinarith
        calc
          ((Sol (h₁, h₂) d').card : ℝ) ≤ ((R / h₁' + 1 : ℕ) : ℝ) := by exact_mod_cast hSol_card
          _ = ((R / h₁' : ℕ) : ℝ) + 1 := by push_cast; ring
          _ ≤ (R : ℝ) / (h₁' : ℝ) + 1 := by linarith
          _ ≤ (g : ℝ) * (R : ℝ) / (H₀ : ℝ) + (g : ℝ) * (R : ℝ) / (H₀ : ℝ) := by linarith
          _ = 2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hH_g_card : (H_g.card : ℝ) ≤ 4 * (H₀ : ℝ) ^ 2 / (g : ℝ) ^ 2 := by
      have hsub : H_g ⊆ (I_H.filter (fun h ↦ g ∣ h)) ×ˢ (I_H.filter (fun h ↦ g ∣ h)) := by
        intro hh hhh
        dsimp [H_g] at hhh
        rw [Finset.mem_filter, Finset.mem_product] at hhh
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨hhh.1.1, hhh.2 ▸ Nat.gcd_dvd_left hh.1 hh.2⟩,
          ⟨hhh.1.2, hhh.2 ▸ Nat.gcd_dvd_right hh.1 hh.2⟩⟩
      have hcard_le : (H_g.card : ℝ) ≤
          ((I_H.filter (fun h ↦ g ∣ h)).card : ℝ) * ((I_H.filter (fun h ↦ g ∣ h)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
      have h1 : ((I_H.filter (fun h ↦ g ∣ h)).card : ℝ) ≤ 2 * (H₀ : ℝ) / (g : ℝ) :=
        card_Ico_dvd_le_t116 hH₀ hg1
      calc
        (H_g.card : ℝ)
            ≤ ((I_H.filter (fun h ↦ g ∣ h)).card : ℝ) *
                ((I_H.filter (fun h ↦ g ∣ h)).card : ℝ) := hcard_le
        _ ≤ (2 * (H₀ : ℝ) / (g : ℝ)) * (2 * (H₀ : ℝ) / (g : ℝ)) := by gcongr
        _ = 4 * (H₀ : ℝ) ^ 2 / (g : ℝ) ^ 2 := by ring
    have hD_g_card : (D_g.card : ℝ) ≤ 8 * (Q : ℝ) / (g : ℝ) := by
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(k_g : ℤ)) (k_g : ℤ) := by
        rw [Finset.mem_Icc]
        exact ⟨Int.neg_nonpos_of_nonneg (Nat.cast_nonneg k_g), Nat.cast_nonneg k_g⟩
      have hcard_D : D_g.card = 2 * k_g := by
        dsimp [D_g]
        rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc,
          show (k_g : ℤ) + 1 - -(k_g : ℤ) = ((2 * k_g + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast, Nat.add_sub_cancel]
      have hk_le : (k_g : ℝ) ≤ 4 * (Q : ℝ) / (g : ℝ) := by
        rw [le_div_iff₀ hg_pos]
        exact_mod_cast Nat.div_mul_le_self (4 * Q) g
      calc
        (D_g.card : ℝ) = 2 * (k_g : ℝ) := by exact_mod_cast hcard_D
        _ ≤ 2 * (4 * (Q : ℝ) / (g : ℝ)) := by linarith
        _ = 8 * (Q : ℝ) / (g : ℝ) := by ring
    have hsum_fib :
        (OffDiag_g.card : ℝ) ≤
          (H_g.card : ℝ) * (D_g.card : ℝ) * (2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ)) := by
      rw [hfib_hd]
      push_cast
      have h1 :
          (∑ q ∈ H_g ×ˢ D_g,
              ((OffDiag_g.filter (fun p ↦
                ((p.1.1, p.2.1),
                  ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)) / (g : ℤ)) = q)).card : ℝ)) ≤
            ∑ q ∈ H_g ×ˢ D_g, ((Sol q.1 q.2).card : ℝ) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        exact_mod_cast hcard_fiber_le q hq
      have h2 :
          ∑ q ∈ H_g ×ˢ D_g, ((Sol q.1 q.2).card : ℝ) ≤
            ∑ q ∈ H_g ×ˢ D_g, (2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ)) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_product] at hq
        exact hSol_le q.1 hq.1 q.2 hq.2
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul] at h2
      calc
        (∑ q ∈ H_g ×ˢ D_g,
            ((OffDiag_g.filter (fun p ↦
              ((p.1.1, p.2.1),
                ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)) / (g : ℤ)) = q)).card : ℝ))
            ≤ ((H_g.card : ℝ) * (D_g.card : ℝ)) * (2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ)) := h1.trans h2
        _ = (H_g.card : ℝ) * (D_g.card : ℝ) * (2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ)) := by ring
    have hH₀_pos_R : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
    calc
      (OffDiag_g.card : ℝ)
          ≤ (4 * (H₀ : ℝ) ^ 2 / (g : ℝ) ^ 2) * (8 * (Q : ℝ) / (g : ℝ)) *
              (2 * (g : ℝ) * (R : ℝ) / (H₀ : ℝ)) := by
            refine hsum_fib.trans ?_
            gcongr
      _ = 64 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) * ((1 : ℝ) / (g : ℝ) ^ 2) := by
            field_simp [hg_pos.ne', hH₀_pos_R.ne']
            ring
  have htotal : (OffDiag.card : ℝ) ≤
      ∑ g ∈ Finset.Icc 1 (4 * Q),
        64 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) * ((1 : ℝ) / (g : ℝ) ^ 2) := by
    rw [hfib_g]
    push_cast
    exact Finset.sum_le_sum hg_bound
  have hinv_sq := sum_Icc_inv_sq_le_two_t116 (4 * Q)
  calc
    (OffDiag.card : ℝ)
        ≤ 64 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) *
            ∑ g ∈ Finset.Icc 1 (4 * Q), (1 : ℝ) / (g : ℝ) ^ 2 := by
          simpa [← Finset.mul_sum] using htotal
    _ ≤ 64 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) * 2 := by
          gcongr
    _ = 128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) := by ring

/-- **T116.4 (Divisor-Free, Log-Free Off-Diagonal `1 ≤ |h₁ r₂ - h₂ r₁| ≤ 4 Q` Count Bound)**:
Counts off-diagonal determinant collisions in `(Ico H₀ (2 H₀) ×ˢ Ico R (2 R))^2` with zero divisor or log loss. -/
theorem card_offdiag_mul_sub_Ico_le {H₀ R Q : ℕ} (hH₀ : 1 ≤ H₀) (hR : 1 ≤ R) (hQ : 1 ≤ Q) :
    ((((Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)) ×ˢ
        (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))).filter
      (fun p ↦
        1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
        ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)).card : ℝ) ≤
      128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) := by
  by_cases hHR : H₀ ≤ R
  · exact card_offdiag_le_of_le_t116 hH₀ hR hQ hHR
  · have hRH : R ≤ H₀ := by omega
    have hcard_swap :
        (((Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)) ×ˢ
            (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))).filter
          (fun p ↦
            1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
            ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)).card ≤
          (((Finset.Ico R (2 * R) ×ˢ Finset.Ico H₀ (2 * H₀)) ×ˢ
              (Finset.Ico R (2 * R) ×ˢ Finset.Ico H₀ (2 * H₀))).filter
            (fun p ↦
              1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
              ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ ((p.2.2, p.2.1), (p.1.2, p.1.1))) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product] at hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product]
        have hdet :
            ((p.2.2 : ℤ) * (p.1.1 : ℤ) - (p.1.2 : ℤ) * (p.2.1 : ℤ)).natAbs =
              ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs := by
          ring_nf
        refine ⟨⟨⟨hp.1.2.2, hp.1.2.1⟩, ⟨hp.1.1.2, hp.1.1.1⟩⟩, ?_⟩
        rw [hdet]
        exact hp.2
      · intro p hp q hq heq
        have h11 : p.1.1 = q.1.1 := congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.2.2) heq
        have h12 : p.1.2 = q.1.2 := congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.2.1) heq
        have h21 : p.2.1 = q.2.1 := congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.1.2) heq
        have h22 : p.2.2 = q.2.2 := congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.1.1) heq
        ext <;> simp [h11, h12, h21, h22]
    have hcard_R :
        ((((Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)) ×ˢ
            (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))).filter
          (fun p ↦
            1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
            ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)).card : ℝ) ≤
          ((((Finset.Ico R (2 * R) ×ˢ Finset.Ico H₀ (2 * H₀)) ×ˢ
              (Finset.Ico R (2 * R) ×ˢ Finset.Ico H₀ (2 * H₀))).filter
            (fun p ↦
              1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
              ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)).card : ℝ) := by
      exact_mod_cast hcard_swap
    exact hcard_R.trans ((card_offdiag_le_of_le_t116 hR hH₀ hQ hRH).trans_eq (by ring))

private lemma filter_Ico_mul_bounds_t116 {M₁ M₂ K₁ K₂ r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    (Finset.Ico M₁ M₂).filter (fun m ↦ (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂)) =
      Finset.Ico (max M₁ (max (K₁ / r₁ + 1) (K₁ / r₂ + 1)))
        (min M₂ (min (K₂ / r₁ + 1) (K₂ / r₂ + 1))) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico]
  have h1a : K₁ < m * r₁ ↔ K₁ / r₁ + 1 ≤ m := by
    rw [← Nat.div_lt_iff_lt_mul hr₁]
    omega
  have h1b : m * r₁ ≤ K₂ ↔ m < K₂ / r₁ + 1 := by
    rw [← Nat.le_div_iff_mul_le hr₁]
    omega
  have h2a : K₁ < m * r₂ ↔ K₁ / r₂ + 1 ≤ m := by
    rw [← Nat.div_lt_iff_lt_mul hr₂]
    omega
  have h2b : m * r₂ ≤ K₂ ↔ m < K₂ / r₂ + 1 := by
    rw [← Nat.le_div_iff_mul_le hr₂]
    omega
  omega

private lemma norm_sum_dispersed_pair_all_pos_le_t116
    {M₁ M₂ R K₁ K₂ Q h₁ r₁ h₂ r₂ : ℕ} {X : ℝ}
    (hM₁ : 5 ≤ M₁) (hM₂ : M₂ ≤ 2 * M₁)
    (hR : 1 ≤ R) (hX : 0 < X)
    (hr₁_bd : R ≤ r₁ ∧ r₁ < 2 * R) (hr₂_bd : R ≤ r₂ ∧ r₂ < 2 * R)
    (hne : h₁ * r₂ ≠ h₂ * r₁)
    (hd_le : ((h₁ : ℤ) * (r₂ : ℤ) - (h₂ : ℤ) * (r₁ : ℤ)).natAbs ≤ 4 * Q) :
    ‖∑ m ∈ (Finset.Ico M₁ M₂).filter
        (fun m ↦ (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂)),
        Andrica.Vendor.e
          (X * (h₁ : ℝ) / ((m * r₁ : ℕ) : ℝ) - X * (h₂ : ℝ) / ((m * r₂ : ℕ) : ℝ))‖ ≤
      32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
        64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
        800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
  have hX_nn : 0 ≤ X := hX.le
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hr₁_1 : 1 ≤ r₁ := hR.trans hr₁_bd.1
  have hr₂_1 : 1 ≤ r₂ := hR.trans hr₂_bd.1
  rw [filter_Ico_mul_bounds_t116 hr₁_1 hr₂_1]
  set A' : ℕ := max M₁ (max (K₁ / r₁ + 1) (K₁ / r₂ + 1))
  set B' : ℕ := min M₂ (min (K₂ / r₁ + 1) (K₂ / r₂ + 1))
  by_cases hBA : B' ≤ A'
  · rw [Finset.Ico_eq_empty_of_le hBA, Finset.sum_empty, norm_zero]
    positivity
  · have hAB' : A' < B' := Nat.lt_of_not_ge hBA
    set d_abs : ℕ := ((h₁ : ℤ) * (r₂ : ℤ) - (h₂ : ℤ) * (r₁ : ℤ)).natAbs
    have hd_pos : 1 ≤ d_abs := by
      dsimp [d_abs]
      by_contra h0
      have h0' : ((h₁ : ℤ) * (r₂ : ℤ) - (h₂ : ℤ) * (r₁ : ℤ)).natAbs = 0 := by omega
      rw [Int.natAbs_eq_zero, sub_eq_zero] at h0'
      have hnat : h₁ * r₂ = h₂ * r₁ := by exact_mod_cast h0'
      exact hne hnat
    set Y : ℝ := X * (d_abs : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))
    have hr₁_R : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (by omega : 0 < r₁)
    have hr₂_R : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast (by omega : 0 < r₂)
    have hnorm_Y :
        ‖∑ m ∈ Finset.Ico A' B',
          Andrica.Vendor.e
            (X * (h₁ : ℝ) / ((m * r₁ : ℕ) : ℝ) - X * (h₂ : ℝ) / ((m * r₂ : ℕ) : ℝ))‖ =
          ‖∑ m ∈ Finset.Ico A' B', Andrica.Vendor.e (Y / (m : ℝ))‖ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd_eq : (d_abs : ℝ) = (h₂ : ℝ) * (r₁ : ℝ) - (h₁ : ℝ) * (r₂ : ℝ) := by
          dsimp [d_abs]
          have hsub : ((h₁ : ℤ) * (r₂ : ℤ) - (h₂ : ℤ) * (r₁ : ℤ)) =
              -(((h₂ * r₁ - h₁ * r₂ : ℕ) : ℤ)) := by
            omega
          rw [hsub, Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_sub hlt.le]
          push_cast
          ring
        have hsum_conj :
            (∑ m ∈ Finset.Ico A' B',
              Andrica.Vendor.e
                (X * (h₁ : ℝ) / ((m * r₁ : ℕ) : ℝ) - X * (h₂ : ℝ) / ((m * r₂ : ℕ) : ℝ))) =
              starRingEnd ℂ (∑ m ∈ Finset.Ico A' B', Andrica.Vendor.e (Y / (m : ℝ))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          rw [Andrica.Vendor.conj_e]
          congr 1
          dsimp [Y]
          simp_rw [Nat.cast_mul]
          rw [hd_eq]
          field_simp [hm_pos.ne', hr₁_R.ne', hr₂_R.ne']
          ring
        rw [hsum_conj, Complex.norm_conj]
      · have hd_eq : (d_abs : ℝ) = (h₁ : ℝ) * (r₂ : ℝ) - (h₂ : ℝ) * (r₁ : ℝ) := by
          dsimp [d_abs]
          have hsub : ((h₁ : ℤ) * (r₂ : ℤ) - (h₂ : ℤ) * (r₁ : ℤ)) =
              ((h₁ * r₂ - h₂ * r₁ : ℕ) : ℤ) := by
            omega
          rw [hsub, Int.natAbs_natCast, Nat.cast_sub hgt.le]
          push_cast
          ring
        refine congrArg norm (Finset.sum_congr rfl fun m hm ↦ ?_)
        rw [Finset.mem_Ico] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        congr 1
        dsimp [Y]
        simp_rw [Nat.cast_mul]
        rw [hd_eq]
        field_simp [hm_pos.ne', hr₁_R.ne', hr₂_R.ne']
    have hA'_5 : 5 ≤ A' := le_trans hM₁ (le_max_left _ _)
    have hB'_2A' : B' ≤ 2 * A' := by
      have h1 : B' ≤ M₂ := min_le_left _ _
      have h2 : M₁ ≤ A' := le_max_left _ _
      omega
    have hA'_le_M₂ : (A' : ℝ) ≤ (M₂ : ℝ) := by
      have : A' ≤ M₂ := le_trans hAB'.le (min_le_left _ _)
      exact_mod_cast this
    have hr_prod_le : (r₁ : ℝ) * (r₂ : ℝ) ≤ (2 * (R : ℝ)) ^ 2 := by
      have hr₁_le : (r₁ : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hr₁_bd.2.le
      have hr₂_le : (r₂ : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hr₂_bd.2.le
      nlinarith
    have hd_ge1 : (1 : ℝ) ≤ (d_abs : ℝ) := by exact_mod_cast hd_pos
    have hY_pos : 0 < Y := by
      dsimp [Y]
      positivity
    have hdy := norm_sum_e_div_dyadic_all_pos_le hA'_5 hAB'.le hB'_2A' hY_pos
    rw [hnorm_Y]
    have hterm0 : (A' : ℝ) ^ 2 / Y ≤ ((M₂ : ℝ) ^ 2 * (2 * (R : ℝ)) ^ 2) / X := by
      have hY_eq : (A' : ℝ) ^ 2 / Y = ((A' : ℝ) ^ 2 * ((r₁ : ℝ) * (r₂ : ℝ))) / (X * (d_abs : ℝ)) := by
        dsimp [Y]
        field_simp [hr₁_R.ne', hr₂_R.ne', hX.ne', (by linarith : (d_abs : ℝ) ≠ 0)]
      rw [hY_eq]
      have hnum : (A' : ℝ) ^ 2 * ((r₁ : ℝ) * (r₂ : ℝ)) ≤ (M₂ : ℝ) ^ 2 * (2 * (R : ℝ)) ^ 2 := by
        have hA2 : (A' : ℝ) ^ 2 ≤ (M₂ : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hA2 hr_prod_le (by positivity) (by positivity)
      have hden : X ≤ X * (d_abs : ℝ) := le_mul_of_one_le_right hX_nn hd_ge1
      exact div_le_div₀ (by positivity) hnum hX hden
    have hY_upper : Y ≤ 4 * X * (Q : ℝ) / (R : ℝ) ^ 2 := by
      dsimp [Y]
      have hd_le_R : (d_abs : ℝ) ≤ 4 * (Q : ℝ) := by exact_mod_cast hd_le
      have hRR : (R : ℝ) ^ 2 ≤ (r₁ : ℝ) * (r₂ : ℝ) := by
        have hr₁_ge : (R : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁_bd.1
        have hr₂_ge : (R : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast hr₂_bd.1
        nlinarith
      calc
        X * (d_abs : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))
            ≤ X * (4 * (Q : ℝ)) / (R : ℝ) ^ 2 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd_le_R hX_nn) (by positivity) hRR
        _ = 4 * X * (Q : ℝ) / (R : ℝ) ^ 2 := by ring
    have hM₁_le_A' : (M₁ : ℝ) ≤ (A' : ℝ) := by exact_mod_cast (le_max_left M₁ _)
    have hterm1 : Y / (A' : ℝ) ^ 2 ≤ 4 * X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
      have hMA2 : (M₁ : ℝ) ^ 2 ≤ (A' : ℝ) ^ 2 := by nlinarith
      calc
        Y / (A' : ℝ) ^ 2 ≤ (4 * X * (Q : ℝ) / (R : ℝ) ^ 2) / (M₁ : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hY_upper (by positivity) hMA2
        _ = 4 * X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) := by ring
    have hterm2 : Y / (A' : ℝ) ≤ 4 * (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
      calc
        Y / (A' : ℝ) ≤ (4 * X * (Q : ℝ) / (R : ℝ) ^ 2) / (M₁ : ℝ) :=
          div_le_div₀ (by positivity) hY_upper hM₁_pos hM₁_le_A'
        _ = 4 * (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by ring
    have hterm2_sqrt :
        Real.sqrt (Y / (A' : ℝ)) ≤ 2 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
      have hsq := Real.sqrt_le_sqrt hterm2
      have h4 : Real.sqrt (4 * (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) =
          2 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      exact hsq.trans_eq h4
    have hE_step :
        8 * ((A' : ℝ) ^ 2 / Y) + 16 * (Y / (A' : ℝ) ^ 2) + 400 * Real.sqrt (Y / (A' : ℝ)) ≤
          32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
            64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
            800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
      calc
        8 * ((A' : ℝ) ^ 2 / Y) + 16 * (Y / (A' : ℝ) ^ 2) + 400 * Real.sqrt (Y / (A' : ℝ))
            ≤ 8 * (((M₂ : ℝ) ^ 2 * (2 * (R : ℝ)) ^ 2) / X) +
                16 * (4 * X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                400 * (2 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) := by
              gcongr
        _ = 32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
              64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
              800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
            ring
    exact hdy.trans hE_step

private def dispersedBkt_t116 (R Q : ℕ) (hr : ℕ × ℕ) : ℕ :=
  (hr.1 * R ^ 2) / (hr.2 * Q)

private def dispersedMInt_t116 (M₁ M₂ K₁ K₂ r₁ r₂ : ℕ) : Finset ℕ :=
  (Finset.Ico M₁ M₂).filter (fun m ↦ (K₁ < m * r₁ ∧ m * r₁ ≤ K₂) ∧ (K₁ < m * r₂ ∧ m * r₂ ≤ K₂))

private noncomputable def dispersedPairTerm_t116
    (M₁ M₂ K₁ K₂ : ℕ) (X : ℝ) (η : ℕ → ℂ) (β : ℕ → ℝ) (p₁ p₂ : ℕ × ℕ) : ℝ :=
  (η p₁.1 * starRingEnd ℂ (η p₂.1) * ((β p₁.2 * β p₂.2 : ℝ) : ℂ) *
    ∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
      Andrica.Vendor.e
        (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
          X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))).re

private lemma dispersedBkt_lt_t116
    {H₀ R Q : ℕ} (hQ₁ : 1 ≤ Q)
    {hr : ℕ × ℕ} (hhr : hr ∈ Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)) :
    dispersedBkt_t116 R Q hr < (2 * H₀ * R) / Q + 1 := by
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hhr
  have hr_pos : 0 < hr.2 := by omega
  have hrQ_pos : 0 < hr.2 * Q := Nat.mul_pos hr_pos (by omega)
  have h1 : 2 * H₀ * R < ((2 * H₀ * R) / Q + 1) * Q :=
    (Nat.lt_mul_div_succ (2 * H₀ * R) (by omega : 0 < Q)).trans_eq (mul_comm _ _)
  have hR2_pos : 0 < R ^ 2 := by
    have hR_pos : 0 < R := by omega
    positivity
  have h2 : hr.1 * R ^ 2 < 2 * H₀ * R ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hhr.1.2 hR2_pos
  have h3 : 2 * H₀ * R ^ 2 ≤ 2 * H₀ * R * hr.2 := by
    calc
      2 * H₀ * R ^ 2 = (2 * H₀ * R) * R := by ring
      _ ≤ (2 * H₀ * R) * hr.2 := Nat.mul_le_mul_left _ hhr.2.1
      _ = 2 * H₀ * R * hr.2 := by ring
  have h4 : 2 * H₀ * R * hr.2 < ((2 * H₀ * R) / Q + 1) * (hr.2 * Q) := by
    calc
      2 * H₀ * R * hr.2 < (((2 * H₀ * R) / Q + 1) * Q) * hr.2 :=
        Nat.mul_lt_mul_of_pos_right h1 hr_pos
      _ = ((2 * H₀ * R) / Q + 1) * (hr.2 * Q) := by ring
  dsimp [dispersedBkt_t116]
  exact (Nat.div_lt_iff_lt_mul hrQ_pos).mpr ((h2.trans_le h3).trans h4)

private lemma dispersedBkt_cross_le_t116
    {H₀ R Q b : ℕ} (hQ₁ : 1 ≤ Q)
    {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)).filter (fun hr ↦ dispersedBkt_t116 R Q hr = b))
    (hp₂ : p₂ ∈ (Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)).filter (fun hr ↦ dispersedBkt_t116 R Q hr = b)) :
    ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)).natAbs ≤ 4 * Q := by
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp₁ hp₂
  have hr₁_pos : 0 < p₁.2 := by omega
  have hr₂_pos : 0 < p₂.2 := by omega
  have hr₁Q_pos : 0 < p₁.2 * Q := Nat.mul_pos hr₁_pos (by omega)
  have hr₂Q_pos : 0 < p₂.2 * Q := Nat.mul_pos hr₂_pos (by omega)
  have hb₁_lo : b * (p₁.2 * Q) ≤ p₁.1 * R ^ 2 := by
    rw [← hp₁.2]
    exact Nat.div_mul_le_self _ _
  have hb₁_hi : p₁.1 * R ^ 2 < (b + 1) * (p₁.2 * Q) := by
    rw [← hp₁.2]
    exact (Nat.lt_mul_div_succ _ hr₁Q_pos).trans_eq (mul_comm _ _)
  have hb₂_lo : b * (p₂.2 * Q) ≤ p₂.1 * R ^ 2 := by
    rw [← hp₂.2]
    exact Nat.div_mul_le_self _ _
  have hb₂_hi : p₂.1 * R ^ 2 < (b + 1) * (p₂.2 * Q) := by
    rw [← hp₂.2]
    exact (Nat.lt_mul_div_succ _ hr₂Q_pos).trans_eq (mul_comm _ _)
  have hL₁ : b * (p₁.2 * p₂.2 * Q) ≤ p₁.1 * p₂.2 * R ^ 2 := by
    have := Nat.mul_le_mul_right p₂.2 hb₁_lo
    nlinarith only [this]
  have hU₁ : p₁.1 * p₂.2 * R ^ 2 < b * (p₁.2 * p₂.2 * Q) + p₁.2 * p₂.2 * Q := by
    have := Nat.mul_lt_mul_of_pos_right hb₁_hi hr₂_pos
    nlinarith only [this]
  have hL₂ : b * (p₁.2 * p₂.2 * Q) ≤ p₂.1 * p₁.2 * R ^ 2 := by
    have := Nat.mul_le_mul_right p₁.2 hb₂_lo
    nlinarith only [this]
  have hU₂ : p₂.1 * p₁.2 * R ^ 2 < b * (p₁.2 * p₂.2 * Q) + p₁.2 * p₂.2 * Q := by
    have := Nat.mul_lt_mul_of_pos_right hb₂_hi hr₁_pos
    nlinarith only [this]
  have h1 : (((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)).natAbs * R ^ 2 : ℕ) <
      p₁.2 * p₂.2 * Q := by
    zify
    have hlt1 : (p₁.1 : ℤ) * p₂.2 * R ^ 2 - p₂.1 * p₁.2 * R ^ 2 < p₁.2 * p₂.2 * Q := by
      zify at hL₂ hU₁
      linarith only [hL₂, hU₁]
    have hlt2 : (p₂.1 : ℤ) * p₁.2 * R ^ 2 - p₁.1 * p₂.2 * R ^ 2 < p₁.2 * p₂.2 * Q := by
      zify at hL₁ hU₂
      linarith only [hL₁, hU₂]
    have h_eq :
        |(p₁.1 : ℤ) * p₂.2 - p₂.1 * p₁.2| * (R : ℤ) ^ 2 =
          |(p₁.1 : ℤ) * p₂.2 * R ^ 2 - p₂.1 * p₁.2 * R ^ 2| := by
      rw [show (p₁.1 : ℤ) * p₂.2 * R ^ 2 - p₂.1 * p₁.2 * R ^ 2 =
          ((p₁.1 : ℤ) * p₂.2 - p₂.1 * p₁.2) * (R : ℤ) ^ 2 by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (R : ℤ) ^ 2)]
    rw [h_eq]
    exact abs_lt.mpr ⟨by linarith only [hlt2], by linarith only [hlt1]⟩
  have h2 : p₁.2 * p₂.2 * Q < 4 * Q * R ^ 2 := by
    have hprod : p₁.2 * p₂.2 < (2 * R) * (2 * R) :=
      Nat.mul_lt_mul'' hp₁.1.2.2 hp₂.1.2.2
    have hmul := Nat.mul_lt_mul_of_pos_right hprod (by omega : 0 < Q)
    linarith only [hmul]
  have hlt_4Q : ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)).natAbs < 4 * Q :=
    Nat.lt_of_mul_lt_mul_right (h1.trans h2)
  exact hlt_4Q.le

private lemma dispersedPairTerm_le_t116
    {H₀ M₁ M₂ R K₁ K₂ : ℕ} {X B_max : ℝ} (η : ℕ → ℂ) (β : ℕ → ℝ)
    (hB_nn : 0 ≤ B_max)
    (hη : ∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1)
    (hβ : ∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max)
    {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))
    (hp₂ : p₂ ∈ Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)) :
    dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p₁ p₂ ≤
      B_max ^ 2 *
        ‖∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
          Andrica.Vendor.e
            (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
              X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))‖ := by
  rw [Finset.mem_product] at hp₁ hp₂
  dsimp [dispersedPairTerm_t116]
  have hre :
      (η p₁.1 * starRingEnd ℂ (η p₂.1) * ((β p₁.2 * β p₂.2 : ℝ) : ℂ) *
        ∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
          Andrica.Vendor.e
            (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
              X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))).re ≤
        ‖η p₁.1 * starRingEnd ℂ (η p₂.1) * ((β p₁.2 * β p₂.2 : ℝ) : ℂ) *
          ∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
            Andrica.Vendor.e
              (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
                X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hnorm :
      ‖η p₁.1 * starRingEnd ℂ (η p₂.1) * ((β p₁.2 * β p₂.2 : ℝ) : ℂ) *
        ∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
          Andrica.Vendor.e
            (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
              X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))‖ =
        ‖η p₁.1‖ * ‖η p₂.1‖ * (|β p₁.2| * |β p₂.2|) *
          ‖∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
            Andrica.Vendor.e
              (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
                X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_mul]
  have h12 : ‖η p₁.1‖ * ‖η p₂.1‖ ≤ 1 := by
    calc
      ‖η p₁.1‖ * ‖η p₂.1‖ ≤ 1 * 1 :=
        mul_le_mul (hη p₁.1 hp₁.1) (hη p₂.1 hp₂.1) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hβ12 : |β p₁.2| * |β p₂.2| ≤ B_max ^ 2 := by
    calc
      |β p₁.2| * |β p₂.2| ≤ B_max * B_max :=
        mul_le_mul (hβ p₁.2 hp₁.2) (hβ p₂.2 hp₂.2) (abs_nonneg _) hB_nn
      _ = B_max ^ 2 := by ring
  have hcoeff : ‖η p₁.1‖ * ‖η p₂.1‖ * (|β p₁.2| * |β p₂.2|) ≤ B_max ^ 2 := by
    calc
      ‖η p₁.1‖ * ‖η p₂.1‖ * (|β p₁.2| * |β p₂.2|)
          ≤ 1 * B_max ^ 2 := mul_le_mul h12 hβ12 (by positivity) (by norm_num)
      _ = B_max ^ 2 := by ring
  exact hre.trans (hnorm ▸ mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

private lemma dispersedPairTerm_diag_le_t116
    {H₀ M₁ M₂ R K₁ K₂ : ℕ} {X B_max : ℝ} (η : ℕ → ℂ) (β : ℕ → ℝ)
    (hM₁ : 5 ≤ M₁) (hB_nn : 0 ≤ B_max)
    (hη : ∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1)
    (hβ : ∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max)
    {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))
    (hp₂ : p₂ ∈ Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))
    (hdiag : p₁.1 * p₂.2 = p₂.1 * p₁.2) :
    dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p₁ p₂ ≤ ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 := by
  have hp₁R := Finset.mem_Ico.mp (Finset.mem_product.mp hp₁).2
  have hp₂R := Finset.mem_Ico.mp (Finset.mem_product.mp hp₂).2
  have hphase0 :
      (∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
        Andrica.Vendor.e
          (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
            X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))) =
        ((dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2).card : ℂ) := by
    have he1 :
        (∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
          Andrica.Vendor.e
            (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
              X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))) =
          ∑ _m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      dsimp [dispersedMInt_t116] at hm
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hr1_pos : (0 : ℝ) < (p₁.2 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.2)
      have hr2_pos : (0 : ℝ) < (p₂.2 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.2)
      have harg0 :
          X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
            X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ) = 0 := by
        have hcross_R : (p₁.1 : ℝ) * (p₂.2 : ℝ) = (p₂.1 : ℝ) * (p₁.2 : ℝ) := by
          exact_mod_cast hdiag
        rw [Nat.cast_mul, Nat.cast_mul, sub_eq_zero,
          div_eq_div_iff (mul_ne_zero hm_pos.ne' hr1_pos.ne')
            (mul_ne_zero hm_pos.ne' hr2_pos.ne')]
        calc
          X * (p₁.1 : ℝ) * ((m : ℝ) * (p₂.2 : ℝ))
              = X * (m : ℝ) * ((p₁.1 : ℝ) * (p₂.2 : ℝ)) := by ring
          _ = X * (m : ℝ) * ((p₂.1 : ℝ) * (p₁.2 : ℝ)) := by rw [hcross_R]
          _ = X * (p₂.1 : ℝ) * ((m : ℝ) * (p₁.2 : ℝ)) := by ring
      rw [harg0, Andrica.Vendor.e_zero]
    rw [he1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnorm_card :
      ‖∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
        Andrica.Vendor.e
          (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
            X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))‖ ≤ ((M₂ - M₁ : ℕ) : ℝ) := by
    rw [hphase0, Complex.norm_natCast]
    have hc : (dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2).card ≤ M₂ - M₁ :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Nat.card_Ico M₁ M₂)
    exact_mod_cast hc
  exact (dispersedPairTerm_le_t116 η β hB_nn hη hβ hp₁ hp₂).trans
    (by
      rw [mul_comm ((M₂ - M₁ : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left hnorm_card (by positivity))

private lemma dispersedPairTerm_offdiag_le_t116
    {H₀ M₁ M₂ R K₁ K₂ Q : ℕ} {X B_max : ℝ} (η : ℕ → ℂ) (β : ℕ → ℝ)
    (hM₁ : 5 ≤ M₁) (hM₂ : M₂ ≤ 2 * M₁) (hR : 1 ≤ R) (hX : 0 < X) (hB_nn : 0 ≤ B_max)
    (hη : ∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1)
    (hβ : ∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max)
    {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))
    (hp₂ : p₂ ∈ Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R))
    (hne : p₁.1 * p₂.2 ≠ p₂.1 * p₁.2)
    (hd_le : ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)).natAbs ≤ 4 * Q) :
    dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p₁ p₂ ≤
      B_max ^ 2 *
        (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
          64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
          800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) := by
  have hp₁R := Finset.mem_Ico.mp (Finset.mem_product.mp hp₁).2
  have hp₂R := Finset.mem_Ico.mp (Finset.mem_product.mp hp₂).2
  have hdisp :
      ‖∑ m ∈ dispersedMInt_t116 M₁ M₂ K₁ K₂ p₁.2 p₂.2,
        Andrica.Vendor.e
          (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
            X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))‖ ≤
        32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
          64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
          800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) :=
    norm_sum_dispersed_pair_all_pos_le_t116 (K₁ := K₁) (K₂ := K₂)
      hM₁ hM₂ hR hX hp₁R hp₂R hne hd_le
  exact (dispersedPairTerm_le_t116 η β hB_nn hη hβ hp₁ hp₂).trans
    (mul_le_mul_of_nonneg_left hdisp (by positivity))

/-- **T116.5 (All-Scale Bucketed `(h, r)`-Dispersed Type-II Hyperbolic Exponential-Sum Inequality)**:
Eliminates `H₀` from the inner phase `X * Q / R^2` while cancelling `Q` in the off-diagonal prefactor `H₀^2 * R^2`. -/
theorem norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
    {H₀ M₁ M₂ R K₁ K₂ Q : ℕ} {X B_max : ℝ} (α : ℕ → ℝ) (η : ℕ → ℂ) (β : ℕ → ℝ)
    (hH₀ : 1 ≤ H₀) (hM₁ : 5 ≤ M₁) (hM : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * M₁)
    (hR : 1 ≤ R) (hQ₁ : 1 ≤ Q) (hQ_hi : Q ≤ 2 * H₀ * R)
    (hX : 0 < X) (hB_nn : 0 ≤ B_max)
    (hη : ∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1)
    (hβ : ∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max) :
    ‖∑ m ∈ Finset.Ico M₁ M₂,
        (α m : ℂ) *
          ∑ h ∈ Finset.Ico H₀ (2 * H₀),
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              η h * (β r : ℂ) *
                Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
      (4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) * B_max ^ 2 *
        (8 * ((M₂ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
          128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) *
            (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
              64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
              800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) := by
  have _ := hM
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  set B_cnt : ℕ := (2 * H₀ * R) / Q + 1
  have hB_cnt_R : (B_cnt : ℝ) ≤ 4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ) := by
    have h1 : (2 * H₀ * R) / Q * Q ≤ 2 * H₀ * R := Nat.div_mul_le_self _ _
    have h2 : B_cnt * Q ≤ 4 * H₀ * R := by
      dsimp [B_cnt]
      nlinarith
    have h2R : (B_cnt : ℝ) * (Q : ℝ) ≤ 4 * (H₀ : ℝ) * (R : ℝ) := by exact_mod_cast h2
    rwa [le_div_iff₀ hQ_pos]
  let Box : Finset (ℕ × ℕ) := Finset.Ico H₀ (2 * H₀) ×ˢ Finset.Ico R (2 * R)
  let P_bkt : ℕ → Finset (ℕ × ℕ) := fun b ↦ Box.filter (fun hr ↦ dispersedBkt_t116 R Q hr = b)
  let Z : ℕ → ℕ → ℂ := fun b m ↦
    ∑ hr ∈ (P_bkt b).filter (fun hr ↦ K₁ < m * hr.2 ∧ m * hr.2 ≤ K₂),
      η hr.1 * (β hr.2 : ℂ) * Andrica.Vendor.e (X * (hr.1 : ℝ) / ((m * hr.2 : ℕ) : ℝ))
  have hsum_eq :
      (∑ m ∈ Finset.Ico M₁ M₂,
        (α m : ℂ) *
          ∑ h ∈ Finset.Ico H₀ (2 * H₀),
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              η h * (β r : ℂ) * Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
        ∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, (α p.2 : ℂ) * Z p.1 p.2 := by
    have h1 :
        (∑ m ∈ Finset.Ico M₁ M₂,
          (α m : ℂ) *
            ∑ h ∈ Finset.Ico H₀ (2 * H₀),
              ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                η h * (β r : ℂ) * Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Ico M₁ M₂, ∑ b ∈ Finset.range B_cnt, (α m : ℂ) * Z b m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hinner :
          (∑ h ∈ Finset.Ico H₀ (2 * H₀),
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              η h * (β r : ℂ) * Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
            ∑ hr ∈ Box,
              if K₁ < m * hr.2 ∧ m * hr.2 ≤ K₂ then
                η hr.1 * (β hr.2 : ℂ) * Andrica.Vendor.e (X * (hr.1 : ℝ) / ((m * hr.2 : ℕ) : ℝ))
              else 0 := by
        dsimp [Box]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_filter]
      rw [hinner]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Box) (t := Finset.range B_cnt)
        (fun hr hhr ↦ Finset.mem_range.mpr (dispersedBkt_lt_t116 hQ₁ hhr))
        (fun hr ↦ if K₁ < m * hr.2 ∧ m * hr.2 ≤ K₂ then
          η hr.1 * (β hr.2 : ℂ) * Andrica.Vendor.e (X * (hr.1 : ℝ) / ((m * hr.2 : ℕ) : ℝ))
        else 0)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp [Z, P_bkt]
      rw [← Finset.sum_filter]
    rw [h1, Finset.sum_comm, Finset.sum_product]
  have hCS :
      ‖∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, (α p.2 : ℂ) * Z p.1 p.2‖ ^ 2 ≤
        ((B_cnt : ℝ) * ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          ∑ b ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z b m‖ ^ 2 := by
    have h1 :
        ‖∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, (α p.2 : ℂ) * Z p.1 p.2‖ ^ 2 ≤
          (∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, |α p.2| * ‖Z p.1 p.2‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂)
      (fun p ↦ |α p.2|) (fun p ↦ ‖Z p.1 p.2‖)
    have hα_sq :
        ∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, |α p.2| ^ 2 =
          (B_cnt : ℝ) * ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [sq_abs]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hZ_sq :
        ∑ p ∈ Finset.range B_cnt ×ˢ Finset.Ico M₁ M₂, ‖Z p.1 p.2‖ ^ 2 =
          ∑ b ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z b m‖ ^ 2 := by
      rw [Finset.sum_product]
    rw [hα_sq, hZ_sq] at h2
    exact h1.trans h2
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    intro z
    have hre := congrArg Complex.re (Complex.mul_conj' z)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre.symm
  have hexpand : ∀ b : ℕ,
      ∑ m ∈ Finset.Ico M₁ M₂, ‖Z b m‖ ^ 2 =
        ∑ p₁ ∈ P_bkt b, ∑ p₂ ∈ P_bkt b, dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p₁ p₂ := by
    intro b
    have hterm : ∀ m ∈ Finset.Ico M₁ M₂,
        ‖Z b m‖ ^ 2 =
          ∑ p₁ ∈ P_bkt b, ∑ p₂ ∈ P_bkt b,
            if (K₁ < m * p₁.2 ∧ m * p₁.2 ≤ K₂) ∧ (K₁ < m * p₂.2 ∧ m * p₂.2 ≤ K₂) then
              (η p₁.1 * starRingEnd ℂ (η p₂.1) * ((β p₁.2 * β p₂.2 : ℝ) : ℂ) *
                Andrica.Vendor.e
                  (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
                    X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ))).re
            else 0 := by
      intro m _
      rw [hnorm_re]
      dsimp [Z]
      rw [Finset.sum_filter, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
      by_cases h1 : K₁ < m * p₁.2 ∧ m * p₁.2 ≤ K₂ <;> by_cases h2 : K₁ < m * p₂.2 ∧ m * p₂.2 ≤ K₂
      · simp only [h1, h2, and_self, ↓reduceIte]
        rw [map_mul, map_mul, Complex.conj_ofReal, Andrica.Vendor.conj_e]
        have hmul :
            (η p₁.1 * (β p₁.2 : ℂ) * Andrica.Vendor.e (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ))) *
                (starRingEnd ℂ (η p₂.1) * (β p₂.2 : ℂ) *
                  Andrica.Vendor.e (-(X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ)))) =
              η p₁.1 * starRingEnd ℂ (η p₂.1) * ((β p₁.2 * β p₂.2 : ℝ) : ℂ) *
                Andrica.Vendor.e
                  (X * (p₁.1 : ℝ) / ((m * p₁.2 : ℕ) : ℝ) -
                    X * (p₂.1 : ℝ) / ((m * p₂.2 : ℕ) : ℝ)) := by
          rw [sub_eq_add_neg, Andrica.Vendor.e_add]
          push_cast
          ring
        rw [hmul]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.Ico M₁ M₂) (t := P_bkt b)]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    dsimp [dispersedPairTerm_t116, dispersedMInt_t116]
    rw [Finset.sum_filter, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  set E_disp : ℝ :=
    32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / X) +
      64 * (X * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
      800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))
  have hE_disp_nn : 0 ≤ E_disp := by positivity
  let Diag : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Box ×ˢ Box).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)
  let OffDiag : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Box ×ˢ Box).filter (fun p ↦
      1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ∧
      ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs ≤ 4 * Q)
  have hsplit_b : ∀ b : ℕ,
      ∑ p₁ ∈ P_bkt b, ∑ p₂ ∈ P_bkt b, dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p₁ p₂ =
        (∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
          dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) +
        (∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
          dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) := by
    intro b
    rw [← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not (P_bkt b ×ˢ P_bkt b)
      (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)
      (fun p ↦ dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2)).symm
  have hdiag_b : ∀ b : ℕ,
      (∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
        dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) ≤
        ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 *
          (((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℝ) := by
    intro b
    calc
      (∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
          dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2)
          ≤ ∑ _p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
              ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [Finset.mem_filter, Finset.mem_product] at hp
            exact dispersedPairTerm_diag_le_t116 η β hM₁ hB_nn hη hβ
              (Finset.mem_filter.mp hp.1.1).1 (Finset.mem_filter.mp hp.1.2).1 hp.2
      _ = ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 *
            (((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hoff_b : ∀ b : ℕ,
      (∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
        dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) ≤
        B_max ^ 2 * E_disp *
          (((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2)).card : ℝ) := by
    intro b
    calc
      (∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
          dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2)
          ≤ ∑ _p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
              B_max ^ 2 * E_disp := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [Finset.mem_filter, Finset.mem_product] at hp
            exact dispersedPairTerm_offdiag_le_t116 η β hM₁ hM₂ hR hX hB_nn hη hβ
              (Finset.mem_filter.mp hp.1.1).1 (Finset.mem_filter.mp hp.1.2).1 hp.2
              (dispersedBkt_cross_le_t116 hQ₁ hp.1.1 hp.1.2)
      _ = B_max ^ 2 * E_disp *
            (((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdiag_cards :
      (∑ b ∈ Finset.range B_cnt,
          ((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card) ≤ Diag.card := by
    have hdisj :
        (Finset.range B_cnt : Set ℕ).PairwiseDisjoint
          (fun b ↦ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)) := by
      intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hb₁ : dispersedBkt_t116 R Q p.1 = b₁ := (Finset.mem_filter.mp hp₁.1.1).2
      have hb₂ : dispersedBkt_t116 R Q p.1 = b₂ := (Finset.mem_filter.mp hp₂.1.1).2
      exact hne (hb₁.symm.trans hb₂)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card ?_
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨b, _, hp⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    dsimp [Diag]
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(Finset.mem_filter.mp hp.1.1).1, (Finset.mem_filter.mp hp.1.2).1⟩, hp.2⟩
  have hoff_cards :
      (∑ b ∈ Finset.range B_cnt,
          ((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2)).card) ≤
        OffDiag.card := by
    have hdisj :
        (Finset.range B_cnt : Set ℕ).PairwiseDisjoint
          (fun b ↦ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2)) := by
      intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hb₁ : dispersedBkt_t116 R Q p.1 = b₁ := (Finset.mem_filter.mp hp₁.1.1).2
      have hb₂ : dispersedBkt_t116 R Q p.1 = b₂ := (Finset.mem_filter.mp hp₂.1.1).2
      exact hne (hb₁.symm.trans hb₂)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card ?_
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨b, _, hp⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    dsimp [OffDiag]
    rw [Finset.mem_filter, Finset.mem_product]
    have hd_le := dispersedBkt_cross_le_t116 hQ₁ hp.1.1 hp.1.2
    have hd_pos : 1 ≤ ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs := by
      by_contra h0
      have h0' : ((p.1.1 : ℤ) * (p.2.2 : ℤ) - (p.2.1 : ℤ) * (p.1.2 : ℤ)).natAbs = 0 := by omega
      rw [Int.natAbs_eq_zero, sub_eq_zero] at h0'
      have hnat : p.1.1 * p.2.2 = p.2.1 * p.1.2 := by exact_mod_cast h0'
      exact hp.2 hnat
    exact ⟨⟨(Finset.mem_filter.mp hp.1.1).1, (Finset.mem_filter.mp hp.1.2).1⟩, hd_pos, hd_le⟩
  have hdiag_total :
      (∑ b ∈ Finset.range B_cnt,
          ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
            dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) ≤
        ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 *
          (8 * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ)))) := by
    have h1 :
        (∑ b ∈ Finset.range B_cnt,
            ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
              dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) ≤
          ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 * (Diag.card : ℝ) := by
      calc
        (∑ b ∈ Finset.range B_cnt,
            ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
              dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2)
            ≤ ∑ b ∈ Finset.range B_cnt,
                ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 *
                  (((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ hdiag_b b
        _ = ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 *
              ((∑ b ∈ Finset.range B_cnt,
                ((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2)).card : ℕ) : ℝ) := by
              rw [← Finset.mul_sum]
              push_cast
              rfl
        _ ≤ ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 * (Diag.card : ℝ) := by
              gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left (card_diag_mul_eq_Ico_le hH₀ hR) (by positivity))
  have hoff_total :
      (∑ b ∈ Finset.range B_cnt,
          ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
            dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) ≤
        B_max ^ 2 * E_disp * (128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ)) := by
    have h1 :
        (∑ b ∈ Finset.range B_cnt,
            ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
              dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) ≤
          B_max ^ 2 * E_disp * (OffDiag.card : ℝ) := by
      calc
        (∑ b ∈ Finset.range B_cnt,
            ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
              dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2)
            ≤ ∑ b ∈ Finset.range B_cnt,
                B_max ^ 2 * E_disp *
                  (((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2)).card : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ hoff_b b
        _ = B_max ^ 2 * E_disp *
              ((∑ b ∈ Finset.range B_cnt,
                ((P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2)).card : ℕ) : ℝ) := by
              rw [← Finset.mul_sum]
              push_cast
              rfl
        _ ≤ B_max ^ 2 * E_disp * (OffDiag.card : ℝ) := by
              gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left (card_offdiag_mul_sub_Ico_le hH₀ hR hQ₁) (by positivity))
  have hsum_blocks :
      (∑ b ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z b m‖ ^ 2) ≤
        B_max ^ 2 *
          (8 * ((M₂ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
            128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) * E_disp) := by
    calc
      ∑ b ∈ Finset.range B_cnt, ∑ m ∈ Finset.Ico M₁ M₂, ‖Z b m‖ ^ 2
          = ∑ b ∈ Finset.range B_cnt,
              ((∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
                dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) +
               (∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
                dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2)) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hexpand b, hsplit_b b]
      _ = (∑ b ∈ Finset.range B_cnt,
            ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 = p.2.1 * p.1.2),
              dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) +
          (∑ b ∈ Finset.range B_cnt,
            ∑ p ∈ (P_bkt b ×ˢ P_bkt b).filter (fun p ↦ p.1.1 * p.2.2 ≠ p.2.1 * p.1.2),
              dispersedPairTerm_t116 M₁ M₂ K₁ K₂ X η β p.1 p.2) := Finset.sum_add_distrib
      _ ≤ ((M₂ - M₁ : ℕ) : ℝ) * B_max ^ 2 *
            (8 * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ)))) +
          B_max ^ 2 * E_disp * (128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ)) :=
          add_le_add hdiag_total hoff_total
      _ = B_max ^ 2 *
            (8 * ((M₂ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
              128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) * E_disp) := by ring
  have hB_factor :
      (B_cnt : ℝ) * ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 ≤
        (4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) :=
    mul_le_mul_of_nonneg_right hB_cnt_R (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_rhs_nn :
      0 ≤ (4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) :=
    mul_nonneg (div_nonneg (by positivity) hQ_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsum_eq]
  exact (hCS.trans (mul_le_mul hB_factor hsum_blocks
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB_rhs_nn)).trans_eq
    (by ring)

end Andrica
