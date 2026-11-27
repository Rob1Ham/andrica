import Andrica.VaughanIdentityAndL2
import Andrica.BilinearHyperbolicExpSum
import Andrica.UnconditionalMertensGateway
import Andrica.JacksonFejerSawtoothMajorant
import Andrica.HyperbolicKusminLandauDivisor

/-!
# Task `T99` — Unconditional `O(p_n^{49/100})` `andricaVonMangoldtFracSum` Bound & Single-Inequality GRH-Free `Gateway 3P` (`0.95 * H`)

Isolated Neon proof task (`Andrica/Tasks/T99_VonMangoldtFracAndSingleGateway.lean`).
Read `Andrica/UnconditionalMertensGateway.lean` (`T91.3`: `exists_unconditional_sharp_centered_cofactor_gateway`
and lines `620–858`), `Andrica/JacksonFejerSawtoothMajorant.lean` (`T92.2`: `abs_sum_mul_fract_sub_half_le_trig_sum`),
and `Andrica/HyperbolicKusminLandauDivisor.lean` (`T93.1`: `norm_sum_e_div_dyadic_le`) first!

Takes the exact finite Vaughan decomposition (`proved in parallel T97`) and Type-I / Type-II hyperbolic
exponential-sum bounds (`proved in parallel T98`) as clean hypotheses so `T99` compiles in parallel with zero
`.olean` contention, establishing:
1. `exists_abs_andricaVonMangoldtFracSum_le_rpow_forty_nine_hundredths_of_vaughan`:
   Unconditional power-saving `|andricaVonMangoldtFracSum n| ≤ C * (nthPrime n : ℝ) ^ (49 / 100 : ℝ)` (`= o(H)`)!
2. `exists_unconditional_single_centered_cofactor_gateway_of_frac_littleO`:
   **100%-GRH-Free Single-Inequality Endgame Gateway 3P (`(19 / 20) * H = 0.95 * H`)**: drops the
   `andricaVonMangoldtFracSum n` hypothesis completely from `Gateway 3P` (`T91.3`), leaving ONLY the single
   centered cofactor inequality `C_cent(n) ≤ (19 / 20) * H`!

Complete Proof Guide:
### Part B FIRST (`T99.2` — ~90 lines, very fast!):
- Adapt lines `628–858` of `Andrica/UnconditionalMertensGateway.lean` (`exists_unconditional_sharp_centered_cofactor_gateway`)!
- In `T91.3`, `-(1 / 20) * H ≤ F_Λ(n)` and `C_cent(n) ≤ (9 / 10) * H` left a `1 / 20 - 1 / 100 = 1 / 25` margin in `H`.
- Now we have `|andricaVonMangoldtFracSum n| ≤ C_F * p ^ (49 / 100)` (`where p ^ (49 / 100) / √p = p ^ (-1 / 100) → 0`!).
- Choose `D₁` from `tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni` at `ε = 1 / 400`, `D₀ := max D₁ 400`
  (so `Mertens + Harmonic ≤ 2 * log D - 1 + 1 / 200`), and choose `P₀` large enough that:
  1. `C_F * p ^ (49 / 100) ≤ (1 / 100) * H` (since `H > 2 * p ^ (1 / 2)`, this holds whenever `C_F ≤ (2 / 100) * p ^ (1 / 100)`,
     i.e. `p ≥ (50 * C_F) ^ 100`!),
  2. `3 * (log U)^2 + 6 ≤ (1 / 100) * H` (same `log U ≤ 2 * p ^ (1 / 8)` bound from `SharpCenteredFractionalGateway.lean` / `UnconditionalMertensGateway.lean`!).
- Then under `¬ AndricaAt n` and `C_cent(n) ≤ (19 / 20) * H`:
  `(1 - 1 / 200 - 1 / 100 - 1 / 100) * H ≤ (19 / 20) * H`, i.e., `(195 / 200) * H ≤ (190 / 200) * H`, contradiction (`H > 0`)!

### Part A (`T99.1` — `exists_abs_andricaVonMangoldtFracSum_le_rpow_forty_nine_hundredths_of_vaughan`):
- Observe `andricaVonMangoldtFracSum n = S_Λ U_n D - S_Λ p_n D` where `D := Nat.sqrt U_n` and
  `S_Λ (X S_max : ℕ) := ∑ k ∈ Finset.Icc 2 S_max, ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / k) - 1 / 2)`
  (via `Int.fract_div_natCast_eq_div_natCast_mod`).
- Set fixed threshold `X₀ : ℕ := 2 ^ 192`.
  * **Small `p < X₀`**: `|andricaVonMangoldtFracSum n| ≤ ∑ k ∈ Icc 2 D, Λ(k) = Chebyshev.psi (D : ℝ) ≤ 6 * (D : ℝ) ≤ 12 * √p ≤ (12 * (X₀ : ℝ) ^ (1 / 100 : ℝ)) * (p : ℝ) ^ (49 / 100 : ℝ)`!
  * **Large `X ≥ X₀` with `S_max ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ)`** (note for `p ≥ 2 ^ 192`, `D = Nat.sqrt U_n ≤ √(p + 2√p + 1) = √p + 1 ≤ (9 / 8) * √p ≤ (9 / 8) * √U_n`!):
    Prove a helper `abs_sum_vonMangoldt_fract_le`: `|S_Λ X S_max| ≤ C₁ * (X : ℝ) ^ (49 / 100 : ℝ)`!
    1. Set `K₀ : ℕ := Nat.floor ((X : ℝ) ^ (47 / 96 : ℝ))`, `J : ℕ := Nat.floor ((X : ℝ) ^ (1 / 96 : ℝ))`,
       `V : ℕ := Nat.floor ((X : ℝ) ^ (1 / 12 : ℝ))`, `Q : ℕ := Nat.floor ((X : ℝ) ^ (1 / 32 : ℝ))`.
       Since `X ≥ 2 ^ 192`, `(X : ℝ) ^ (1 / 192 : ℝ) ≥ 2`, so `J ≥ 4`, `Q ≥ 64`, `V ≥ 2 ^ 16`, `K₀ ≥ 2 ^ 94`, and `V < K₀`!
    2. Split `Finset.Icc 2 S_max` at `K₀`:
       - `k ≤ K₀`: `|∑_{k ∈ Icc 2 (min S_max K₀)} Λ(k) * (fract - 1/2)| ≤ Chebyshev.psi (K₀ : ℝ) ≤ 6 * (K₀ : ℝ) ≤ 6 * X ^ (47 / 96) ≤ 6 * X ^ (49 / 100)`!
       - `k ∈ S_hi := Finset.Ioc K₀ S_max`: apply `T92.2` (`abs_sum_mul_fract_sub_half_le_trig_sum S_hi vonMangoldt ... hJ`):
         * Main error `200 * ((∑_{k ∈ S_hi} Λ k) / J) ≤ 200 * (6 * S_max) / ((1/2) * X ^ (1/96)) ≤ 2700 * X ^ (47 / 96) ≤ 2700 * X ^ (49 / 100)`!
         * Exponential sum for each `h ∈ Finset.Icc 1 (2 * J)` (`set y := (h : ℝ) * (X : ℝ)`, note `X ≤ y ≤ 2 * X ^ (97 / 96)`):
           Substitute `hvaughan` (`V < k` for all `k ∈ S_hi`) to split `∑_{k ∈ S_hi} Λ(k) * e(y / k)` into 3 sums (`Term I_1`, `Term I_2`, `Term II`):
           - **Term `I_1`**: biject `(k, (a, b))` (`k ∈ Ioc K₀ S_max`, `a * b = k`, `a ≤ V`) with `a ∈ Finset.Icc 1 V` and `b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1)`.
             For each `a ∈ Icc 1 V`, split `Ico (K₀ / a + 1) (S_max / a + 1)` into dyadic blocks `Ico D' B'` (`≤ log_2 X + 2` blocks; note `(D' : ℝ)^2 / 4 ≤ (S_max / a)^2 / 4 ≤ (81 / 256) * X / a^2 ≤ y / a`!).
             Apply `htypeI` (`w b := Real.log (b : ℝ)` on `b ≥ K₀ / a + 1 ≥ 2`) on each dyadic block, giving per `a` at most `O((log X)^2 * (y * a / K₀^2 + √(y / K₀)))`, and summed over `a ≤ V` at most `O((log X)^2 * (y * V^2 / K₀^2 + V * √(y / K₀))) ≪ X ^ (42 / 96) * (log X)^2 ≪ X ^ (49 / 100)`!
           - **Term `I_2`**: biject `(k, (m, b))` with `m ∈ Finset.Icc 1 (V ^ 2)` and `b ∈ Finset.Ico (K₀ / m + 1) (S_max / m + 1)`.
             Pull `|c₁ V m| ≤ Real.log (m : ℝ) ≤ Real.log X` (`hc1`) outside, split `b` dyadically, and apply `T93.1` (`norm_sum_e_div_dyadic_le` at `y / m`; note `(D' : ℝ)^2 / 4 ≤ (81 / 256) * X / m^2 ≤ y / m`!).
             Summed over `m ≤ V ^ 2`, gives `O((log X)^2 * (y * V^4 / K₀^2 + V^2 * √(y / K₀))) ≪ X ^ (42 / 96) * (log X)^2 ≪ X ^ (49 / 100)`!
           - **Term `II`**: biject `(k, (m, r))` with `(m, r) ∈ Ico (V + 1) (S_max + 1) ×ˢ Ico (V + 1) (S_max + 1)` filtered by `K₀ < m * r ∧ m * r ≤ S_max`.
             Cover `[V + 1, S_max + 1)` by unclipped quarter-dyadic intervals: for each dyadic `N = (V + 1) * 2^j` (`j ≤ Nat.log 2 S_max`, so `N ≥ V + 1 ≥ 2 ^ 16`), split `[N, 2 * N)` into the 4 intervals
             `[N, N + N/4)`, `[N + N/4, N + N/2)`, `[N + N/2, N + 3*(N/4))`, `[N + 3*(N/4), 2*N)`!
             Every such interval `Ico A B` satisfies `A ≥ 2 ^ 16`, `B - A ≥ A / 5`, and `(B : ℝ) ≤ (4 / 3 : ℝ) * (A : ℝ)` (`and B ≤ 2 * A`)!
             There are at most `4 * (Nat.log 2 X + 1)` such intervals, hence `≤ 16 * (log_2 X + 1)^2` pairs `(Ico M₁ M₂, Ico R₁ R₂)`.
             If `M₁ * R₁ > S_max`, the filtered sum on `K₀ < m * r ≤ S_max` is **empty (`= 0`)**!
             If `M₁ * R₁ ≤ S_max`: then `(M₂ : ℝ) * (R₂ : ℝ) ≤ (16 / 9) * M₁ * R₁ ≤ (16 / 9) * (9 / 8) * √X = 2 * √X`, so `((M₂ : ℝ)^2 * (R₂ : ℝ)^2) / 4 ≤ X ≤ y`!
             Moreover, if the filtered sum is nonempty (`∃ m ∈ Ico M₁ M₂, ∃ r ∈ Ico R₁ R₂, K₀ < m * r`), then `M₂ * R₂ > K₀`, so `max M₁ R₁ ≥ (3 / 4) * √K₀ ≥ Q * 5`, hence `max (M₂ - M₁) (R₂ - R₁) ≥ Q`!
             * If `M₁ ≤ R₁`: `R₂ - R₁ ≥ R₁ / 5 ≥ Q`; apply `htypeII` directly (`α := c₂ V`, `β := vonMangoldt`)!
               Note `∑_{m ∈ Ico M₁ M₂} (c₂ V m)^2 ≤ ∑_{m ∈ Ico M₁ (2 * M₁)} (c₂ V m)^2 ≤ 4 * M₁ * (1 + log V)^3 + V^2 ≤ 5 * M₁ * (1 + log X)^3` (`hc2`, since `M₁ ≥ V + 1 → V^2 ≤ M₁ * V`? Careful: `M₁ ≥ V + 1` gives `V ≤ M₁`, NOT `V^2 ≤ M₁`! Check `(V : ℝ)^2` when `M₁ = V + 1`: `V^2` IS `≤ M₁^2`! Wait: in `hc2`, `4 * M₁ * (1 + log V)^3 + V^2 ≤ 5 * M₁^2`? Let's check what `V^2` gives in `htypeII` when `M₁ ≈ V = X^{1/12}`!!
               CHECK THIS RIGHT NOW: when `M₁ ≈ V = X^{1/12}` and `R₁ ≈ K / V ≤ X^{5/12}`, replacing `M₁` by `V^2 = X^{1/6}` in `∑ α^2` multiplies `∑ α^2` by `V = X^{1/12}`:
               - Diag: `(R / Q) * V^2 * R * M = V^2 * M * R^2 / Q ≤ X^{2/12 + 1/12 + 10/12 - 1/32}?` WAIT: `M * R ≤ 2 * X^{1/2}`, so if `M ≈ X^{1/12}`, `R ≤ 2 * X^{5/12}`, and `V^2 * R^2 * M / Q ≈ X^{2/12 + 10/12 + 1/12 - 1/32} > X^1`!!
               AHA!! WHY DID `hc2` HAVE `+ V^2`?! ONLY because we wrote `#{m ∈ Ico M (2*M) : L ∣ m} ≤ M / L + 1` and summed `+ 1` up to `L = a₁ * a₂ ≤ V^2` EVEN WHEN `L > 2 * M` (`WHERE NO POSITIVE m < 2 * M CAN BE DIVISIBLE BY L > 2 * M`!!)!!
               LOOK AT `vaughanTypeIICoeff V m` FOR `m ∈ Ico M₁ (2 * M₁)`:
               EVERY divisor `a` of `m < 2 * M₁` satisfies `a ≤ m < 2 * M₁`, SO `vaughanTypeIICoeff V m = vaughanTypeIICoeff (min V (2 * M₁)) m`!!
               AND WITH `V' := min V (2 * M₁)`, `(V' : ℝ) ^ 2 ≤ 4 * (M₁ : ℝ) ^ 2`... STILL `M₁^2`!
               EVEN BETTER (`5 LINES, ZERO V^2 TERM AT ALL`!!):
               Look at `|vaughanTypeIICoeff V m| ≤ m.divisors.card` (`τ(m)`): what is `∑_{m=1}^{2M} τ(m)^2`? Or in `sum_sq_vaughanTypeIICoeff_Ico_le`, why was there `+ 1` in `#{m ∈ Ico M (2 * M) : L ∣ m}`?!
               When `L > 2 * M`, `#{m ∈ Ico M (2 * M) : L ∣ m} = 0` (`ZERO`, NOT `1`!!), AND when `1 ≤ L ≤ 2 * M`, **`1 ≤ 2 * (M : ℝ) / (L : ℝ)`**, SO `#{m ∈ Ico M (2 * M) : L ∣ m} ≤ M / L + 1 ≤ 3 * (M : ℝ) / (L : ℝ)` WITH **ZERO `+ V^2` ADDITIVE TERM AT ALL** (`PURE ≤ 4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3`!!)!!)
             * If `R₁ < M₁`: swap `(m, r) ↔ (r, m)` (`Finset.sum_comm`) and apply `htypeII` with `α := vonMangoldt`, `β := c₂ V`!
           - Bound `Real.log X ≤ 192 * X ^ (1 / 192)` (`via Real.log_le_sub_one_of_pos`) so every `(log X)^k` factor (`k ≤ 6`) is bounded by a constant times `X ^ (6 / 192)` — wait: `47 / 96 + 6 / 192 = 100 / 192 > 1/2`, so use `X ^ (1 / 3840)`: `Real.log X = 3840 * Real.log (X ^ (1 / 3840)) ≤ 3840 * X ^ (1 / 3840)`, so `(1 + log X)^6 ≤ (7680)^6 * X ^ (6 / 3840) = C * X ^ (1 / 640)`, and `47 / 96 + 1 / 640 = 943 / 1920 = 0.4911`? Check `47 / 96 = 0.4895833`: we need `0.4895833 + 6 * δ ≤ 0.490000`, so `6 * δ ≤ 0.000416`, i.e. `δ = 1 / 20000` (`Real.log X ≤ 20000 * X ^ (1 / 20000)` holds for ALL `X ≥ 1`!!)!
             EVEN SIMPLER: `∀ ε > 0, ∀ X ≥ 1, Real.log X ≤ (1 / ε) * X ^ ε` (`3 lines`: `Real.log (X ^ ε) ≤ X ^ ε - 1 ≤ X ^ ε` via `Real.log_rpow` + `Real.log_le_sub_one_of_pos`!), so setting `ε = 1 / 30000` bounds `(1 + Real.log X)^8 ≤ (60000)^8 * X ^ (8 / 30000)` FOR ALL `X ≥ 1`, and `47 / 96 + 8 / 30000 = 23493 / 48000 < 23520 / 48000 = 49 / 100` (`by norm_num`!!)!!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma one_add_log_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 60000 * x ^ (1 / 30000 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ (1 / 30000 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hpow_ge1 : 1 ≤ x ^ (1 / 30000 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog : Real.log x = 30000 * Real.log (x ^ (1 / 30000 : ℝ)) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlog_le : Real.log (x ^ (1 / 30000 : ℝ)) ≤ x ^ (1 / 30000 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  linarith

private lemma sum_vonMangoldt_Icc_two_le (S : ℕ) :
    ∑ k ∈ Finset.Icc 2 S, ArithmeticFunction.vonMangoldt k ≤ 6 * (S : ℝ) := by
  have hpsi_eq : ∑ k ∈ Finset.Icc 2 S, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (S : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rcases eq_or_ne S 0 with rfl | hS
    · simp
    · have hIoc : Finset.Ioc 0 S = insert 1 (Finset.Icc 2 S) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 S := by simp
      rw [hIoc, Finset.sum_insert hnot, ArithmeticFunction.vonMangoldt_apply_one, zero_add]
  rw [hpsi_eq]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg S)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  nlinarith

private lemma sum_inv_Icc_one_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log (N : ℝ) := by
  have h1 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (by norm_num : 1 ≤ 1)
  have hγ : Real.eulerMascheroniConstant ≤ 2 := by
    have h1' : |(1 : ℝ) - Real.log (1 : ℝ) - Real.eulerMascheroniConstant| ≤ 1 := by
      simpa using h1
    rw [Real.log_one] at h1'
    linarith [(abs_le.mp h1').1]
  have hN_bound := (abs_le.mp (abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hN)).2
  have hinv_le : 1 / (N : ℝ) ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_self (by norm_num) hN1
  linarith

private lemma nat_log_two_le_two_mul_log {B : ℕ} (hB : 1 ≤ B) :
    (Nat.log 2 B : ℝ) ≤ 2 * Real.log (B : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hpow_R : (2 : ℝ) ^ (Nat.log 2 B : ℕ) ≤ (B : ℝ) := by exact_mod_cast hpow
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hlog : (Nat.log 2 B : ℝ) * Real.log 2 ≤ Real.log (B : ℝ) := by
    have := Real.log_le_log (by positivity) hpow_R
    rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn_nn : (0 : ℝ) ≤ (Nat.log 2 B : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma sum_Ico_dyadic_prefix_complex (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top)
    (g : ℕ → ℂ) (k : ℕ) :
    ∑ d ∈ Finset.Ico D₀ (min B_top (2 ^ k * D₀)), g d =
      ∑ m ∈ Finset.range k,
        ∑ d ∈ Finset.Ico (min B_top (2 ^ m * D₀)) (min B_top (2 ^ (m + 1) * D₀)), g d := by
  induction k with
  | zero => simp [min_eq_right hDB]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : D₀ ≤ min B_top (2 ^ k * D₀) :=
      le_min hDB (Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) k))
    have h2 : min B_top (2 ^ k * D₀) ≤ min B_top (2 ^ (k + 1) * D₀) :=
      min_le_min_left B_top (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
    exact (Finset.sum_Ico_consecutive g h1 h2).symm

private lemma norm_sum_Ico_dyadic_typeI
    (htypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      1 ≤ D → D ≤ B → B ≤ 2 * D → (D : ℝ) ^ 2 / 4 ≤ y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B * (16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))))
    (w : ℕ → ℝ) (hw_nn : ∀ b : ℕ, 1 ≤ b → 0 ≤ w b)
    (hw_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → w i ≤ w j)
    {A B_top X : ℕ} {y_a K_num : ℝ}
    (hA1 : 1 ≤ A) (hAB : A < B_top) (hX2 : 2 ≤ X) (hB_le : B_top ≤ 2 * X)
    (hK_pos : 0 < K_num) (hKA : K_num ≤ (A : ℝ))
    (hy_pos : 0 < y_a)
    (hB_sq : ∀ {D' : ℕ}, D' < B_top → (D' : ℝ) ^ 2 / 4 ≤ y_a) :
    ‖∑ b ∈ Finset.Ico A B_top, (w b : ℂ) * Andrica.Vendor.e (y_a / (b : ℝ))‖ ≤
      4 * (1 + Real.log (X : ℝ)) * w B_top *
        (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num)) := by
  have hB1 : 1 ≤ B_top := by omega
  have hwB_nn : 0 ≤ w B_top := hw_nn B_top hB1
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  set m_top : ℕ := Nat.log 2 B_top + 1
  have hm_pow : B_top < 2 ^ m_top * A := by
    have h1 : B_top < 2 ^ m_top := Nat.lt_pow_succ_log_self (by norm_num) B_top
    have h2 : 2 ^ m_top ≤ 2 ^ m_top * A := Nat.le_mul_of_pos_right _ hA1
    omega
  have hmin_eq : min B_top (2 ^ m_top * A) = B_top := min_eq_left hm_pow.le
  let g : ℕ → ℂ := fun b ↦ (w b : ℂ) * Andrica.Vendor.e (y_a / (b : ℝ))
  have hsplit := sum_Ico_dyadic_prefix_complex A B_top hAB.le g m_top
  rw [hmin_eq] at hsplit
  rw [hsplit]
  have hnorm_sum : ‖∑ m ∈ Finset.range m_top,
      ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      ∑ m ∈ Finset.range m_top,
        ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ :=
    norm_sum_le _ _
  have hblock : ∀ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
        2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num)) := by
    intro m _
    set D' : ℕ := min B_top (2 ^ m * A)
    set B' : ℕ := min B_top (2 ^ (m + 1) * A)
    by_cases hDB : D' < B'
    · have hD_lt_Btop : D' < B_top := lt_of_lt_of_le hDB (min_le_left _ _)
      have hD_eq : D' = 2 ^ m * A := by
        dsimp [D'] at hD_lt_Btop ⊢
        rcases min_cases B_top (2 ^ m * A) with ⟨h, hlt⟩ | ⟨h, _⟩
        · omega
        · exact h
      have hA_le_D : A ≤ D' := by
        rw [hD_eq]
        exact Nat.le_mul_of_pos_left A (pow_pos (by norm_num) m)
      have hD1 : 1 ≤ D' := le_trans hA1 hA_le_D
      have hB2 : B' ≤ 2 * D' := by
        calc B' ≤ 2 ^ (m + 1) * A := min_le_right _ _
          _ = 2 * (2 ^ m * A) := by ring
          _ = 2 * D' := by rw [hD_eq]
      have hy_D : (D' : ℝ) ^ 2 / 4 ≤ y_a := hB_sq hD_lt_Btop
      have htype := htypeI w hD1 hDB.le hB2 hy_D
        (fun b hb ↦ hw_nn b (le_trans hD1 (Finset.mem_Ico.mp hb).1))
        (hw_nn B' (le_trans hD1 hDB.le))
        (fun i j hi hij hjB ↦ hw_mono (le_trans hD1 hi) hij)
      have hwB'_le : w B' ≤ w B_top := hw_mono (le_trans hD1 hDB.le) (min_le_left _ _)
      have hKD : K_num ≤ (D' : ℝ) := hKA.trans (by exact_mod_cast hA_le_D)
      have hD_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast hD1
      have hfrac1 : y_a / (D' : ℝ) ^ 2 ≤ y_a / K_num ^ 2 := by
        gcongr
      have hfrac2 : Real.sqrt (y_a / (D' : ℝ)) ≤ Real.sqrt (y_a / K_num) := by
        apply Real.sqrt_le_sqrt
        gcongr
      have hbracket : 16 * (y_a / (D' : ℝ) ^ 2) + 400 * Real.sqrt (y_a / (D' : ℝ)) ≤
          16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num) := by
        gcongr
      calc ‖∑ b ∈ Finset.Ico D' B', g b‖
          ≤ 2 * w B' * (16 * (y_a / (D' : ℝ) ^ 2) + 400 * Real.sqrt (y_a / (D' : ℝ))) := htype
        _ ≤ 2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num)) := by
            apply mul_le_mul (by gcongr) hbracket (by positivity) (by positivity)
    · have hIco : Finset.Ico D' B' = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hDB)
      rw [hIco, Finset.sum_empty, norm_zero]
      positivity
  have hsum_le : ∑ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      (m_top : ℝ) * (2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num))) := by
    calc ∑ m ∈ Finset.range m_top,
          ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
        ≤ ∑ _m ∈ Finset.range m_top,
            (2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num))) :=
          Finset.sum_le_sum hblock
      _ = (m_top : ℝ) * (2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_le : (m_top : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have hlog_mono : Nat.log 2 B_top ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hB_le
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hm_nat : m_top ≤ Nat.log 2 X + 2 := by dsimp [m_top]; omega
    have hm_R : (m_top : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hm_nat
    have hnat_log := nat_log_two_le_two_mul_log (by omega : 1 ≤ X)
    linarith
  have hRHS_nn : 0 ≤ 2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num)) := by
    positivity
  calc ‖∑ m ∈ Finset.range m_top,
        ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
      ≤ (m_top : ℝ) * (2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num))) :=
        hnorm_sum.trans hsum_le
    _ ≤ (2 * (1 + Real.log (X : ℝ))) *
          (2 * w B_top * (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num))) :=
        mul_le_mul_of_nonneg_right hm_le hRHS_nn
    _ = 4 * (1 + Real.log (X : ℝ)) * w B_top *
          (16 * (y_a / K_num ^ 2) + 400 * Real.sqrt (y_a / K_num)) := by ring

private lemma two_le_rpow_192 {X : ℕ} (hX : 2 ^ 192 ≤ X) :
    2 ≤ (X : ℝ) ^ (1 / 192 : ℝ) := by
  have h2 : (2 : ℝ) ^ 192 ≤ (X : ℝ) := by exact_mod_cast hX
  have h1 : ((2 : ℝ) ^ 192) ^ (1 / 192 : ℝ) ≤ (X : ℝ) ^ (1 / 192 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have h0 : ((2 : ℝ) ^ 192) ^ (1 / 192 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

private lemma rpow_div_rpow_eq {x : ℝ} (hx : 0 < x) (a b c : ℝ) :
    x ^ a * x ^ b / x ^ c = x ^ (a + b - c) := by
  rw [← Real.rpow_add hx, ← Real.rpow_sub hx]

private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma typeI_tail_bound {M K₀ : ℕ} {X y α : ℝ}
    (hX1 : 1 ≤ X) (_hy_pos : 0 < y) (hy_hi : y ≤ 2 * X ^ (97 / 96 : ℝ))
    (hK₀_lo : X ^ (47 / 96 : ℝ) / 2 ≤ (K₀ : ℝ))
    (hM_hi : (M : ℝ) ≤ X ^ α) (_hα0 : 0 ≤ α) (hα : α ≤ 1 / 6) :
    16 * (y * (M : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) + 400 * (M : ℝ) * Real.sqrt (y / (K₀ : ℝ)) ≤
      1000 * X ^ (47 / 96 : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hK₀_pos : 0 < (K₀ : ℝ) := lt_of_lt_of_le (by positivity) hK₀_lo
  have hK₀_sq : X ^ (47 / 48 : ℝ) / 4 ≤ (K₀ : ℝ) ^ 2 := by
    have h1 : (X ^ (47 / 96 : ℝ) / 2) ^ 2 ≤ (K₀ : ℝ) ^ 2 := by gcongr
    have h2 : (X ^ (47 / 96 : ℝ) / 2) ^ 2 = X ^ (47 / 48 : ℝ) / 4 := by
      rw [div_pow, rpow_sq_eq hX_pos.le]
      norm_num
    linarith only [h1, h2]
  have hM2 : (M : ℝ) ^ 2 ≤ X ^ (2 * α) := by
    have h1 : (M : ℝ) ^ 2 ≤ (X ^ α) ^ 2 := by gcongr
    rwa [rpow_sq_eq hX_pos.le] at h1
  have hnum : y * (M : ℝ) ^ 2 ≤ (2 * X ^ (97 / 96 : ℝ)) * X ^ (2 * α) :=
    mul_le_mul hy_hi hM2 (sq_nonneg _) (by positivity)
  have hdiv : y * (M : ℝ) ^ 2 / (K₀ : ℝ) ^ 2 ≤
      ((2 * X ^ (97 / 96 : ℝ)) * X ^ (2 * α)) / (X ^ (47 / 48 : ℝ) / 4) := by
    refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hK₀_sq
  have hEq1 : ((2 * X ^ (97 / 96 : ℝ)) * X ^ (2 * α)) / (X ^ (47 / 48 : ℝ) / 4) =
      8 * X ^ (97 / 96 + 2 * α - 47 / 48 : ℝ) := by
    rw [show ((2 * X ^ (97 / 96 : ℝ)) * X ^ (2 * α)) / (X ^ (47 / 48 : ℝ) / 4) =
        8 * (X ^ (97 / 96 : ℝ) * X ^ (2 * α) / X ^ (47 / 48 : ℝ)) by ring,
      rpow_div_rpow_eq hX_pos]
  have hpow1 : X ^ (97 / 96 + 2 * α - 47 / 48 : ℝ) ≤ X ^ (47 / 96 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hterm1 : 16 * (y * (M : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) ≤ 128 * X ^ (47 / 96 : ℝ) := by
    linarith only [hdiv, hEq1, hpow1]
  have hy_K : y / (K₀ : ℝ) ≤ (2 * X ^ (25 / 96 : ℝ)) ^ 2 := by
    have h1 : y / (K₀ : ℝ) ≤ (2 * X ^ (97 / 96 : ℝ)) / (X ^ (47 / 96 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hy_hi hK₀_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hK₀_lo)
    have h2 : (2 * X ^ (97 / 96 : ℝ)) / (X ^ (47 / 96 : ℝ) / 2) = (2 * X ^ (25 / 96 : ℝ)) ^ 2 := by
      rw [show (2 * X ^ (97 / 96 : ℝ)) / (X ^ (47 / 96 : ℝ) / 2) =
          4 * (X ^ (97 / 96 : ℝ) / X ^ (47 / 96 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos, mul_pow, rpow_sq_eq hX_pos.le]
      norm_num
    exact h1.trans h2.le
  have hsqrt_le : Real.sqrt (y / (K₀ : ℝ)) ≤ 2 * X ^ (25 / 96 : ℝ) := by
    calc Real.sqrt (y / (K₀ : ℝ))
        ≤ Real.sqrt ((2 * X ^ (25 / 96 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hy_K
      _ = 2 * X ^ (25 / 96 : ℝ) := Real.sqrt_sq (by positivity)
  have hmul : (M : ℝ) * Real.sqrt (y / (K₀ : ℝ)) ≤ X ^ α * (2 * X ^ (25 / 96 : ℝ)) :=
    mul_le_mul hM_hi hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hEq2 : X ^ α * (2 * X ^ (25 / 96 : ℝ)) = 2 * X ^ (α + 25 / 96 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hX_pos]
  have hpow2 : X ^ (α + 25 / 96 : ℝ) ≤ X ^ (47 / 96 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hterm2 : 400 * (M : ℝ) * Real.sqrt (y / (K₀ : ℝ)) ≤ 800 * X ^ (47 / 96 : ℝ) := by
    linarith only [hmul, hEq2, hpow2]
  have hrpow_nn : 0 ≤ X ^ (47 / 96 : ℝ) := Real.rpow_nonneg hX_pos.le _
  linarith only [hterm1, hterm2, hrpow_nn]

private lemma sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma
    (K₀ S_max M : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ M), f ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1), f a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
    (fun y _ ↦ ⟨y.1 * y.2, (y.1, y.2)⟩)
    (fun x hx ↦ ?_)
    (fun y hy ↦ ?_)
    (fun x hx ↦ ?_)
    (fun y hy ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
      Nat.mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨⟨hK, hS⟩, ⟨hmul, _⟩, haM⟩
    have ha_pos : 0 < x.2.1 := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hmul; omega)
    have hK_lt : K₀ < x.2.1 * x.2.2 := by rw [hmul]; exact hK
    have hS_le : x.2.1 * x.2.2 ≤ S_max := by rw [hmul]; exact hS
    have h1 : K₀ / x.2.1 + 1 ≤ x.2.2 :=
      Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul ha_pos).mpr (by rw [mul_comm]; exact hK_lt))
    have h2 : x.2.2 < S_max / x.2.1 + 1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hS_le))
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨⟨ha_pos, haM⟩, ⟨h1, h2⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hy
    rcases hy with ⟨⟨ha1, haM⟩, ⟨hb1, hb2⟩⟩
    have hK_lt : K₀ < y.1 * y.2 := by
      have h1 : K₀ / y.1 < y.2 := by omega
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul ha1).mp h1
    have hS_le : y.1 * y.2 ≤ S_max := by
      have h2 : y.2 ≤ S_max / y.1 := by omega
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha1).mp h2
    have hne : y.1 * y.2 ≠ 0 := by omega
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
      Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hK_lt, hS_le⟩, ⟨by simp [hne], haM⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    ext <;> simp [hx.2.1.1]
  · simp

private lemma norm_sum_I_one_le
    (htypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      1 ≤ D → D ≤ B → B ≤ 2 * D → (D : ℝ) ^ 2 / 4 ≤ y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B * (16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))))
    {X S_max K₀ V : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X)
    (hS : (S_max : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ))
    (hK₀_lo : (X : ℝ) ^ (47 / 96 : ℝ) / 2 ≤ (K₀ : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ))
    (hV1 : 1 ≤ V) (hK₀_pos : 1 ≤ K₀)
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (97 / 96 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
        (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      4000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have heq : (∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
        (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ a ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius a : ℂ) *
        ∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1),
          (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K₀ S_max,
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
          (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
            (ArithmeticFunction.moebius ab.1 : ℂ) *
              ((Real.log (ab.2 : ℝ) : ℂ) *
                Andrica.Vendor.e ((y / (ab.1 : ℝ)) / (ab.2 : ℝ))) := by
      intro k _
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hmul : ab.1 * ab.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hab).1).1
      rw [← hmul]
      push_cast
      rw [div_div]
      ring
    rw [Finset.sum_congr rfl hf,
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma K₀ S_max V
        (fun a b ↦ (ArithmeticFunction.moebius a : ℂ) *
          ((Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hS_add1_le_2X : S_max + 1 ≤ 2 * X := by
    have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      have := Real.sqrt_le_sqrt (le_self_pow₀ h1 (by norm_num : 2 ≠ 0))
      simpa [Real.sqrt_sq hX_pos.le] using this
    have h1 : (S_max : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      nlinarith only [hS, hsq, this]
    exact_mod_cast h1
  have htri : ‖∑ a ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius a : ℂ) *
      ∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1),
        (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
      ∑ a ∈ Finset.Icc 1 V,
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hK₀_pos_R : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_pos
    have hmu : ‖(ArithmeticFunction.moebius a : ℂ)‖ ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := a)
      have hR : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by exact_mod_cast h
      rwa [← Complex.norm_intCast] at hR
    rw [norm_mul]
    have hmul1 : ‖(ArithmeticFunction.moebius a : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1),
          (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
        1 * ‖∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1),
          (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
    rw [one_mul] at hmul1
    refine hmul1.trans ?_
    by_cases hAB : K₀ / a + 1 < S_max / a + 1
    · have hB_le_2X : S_max / a + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self S_max a)).trans hS_add1_le_2X
      have hKA : (K₀ : ℝ) / (a : ℝ) ≤ ((K₀ / a + 1 : ℕ) : ℝ) := by
        have hlt : K₀ < a * (K₀ / a + 1) := Nat.lt_mul_div_succ K₀ ha1
        have hltR : (K₀ : ℝ) < (a : ℝ) * ((K₀ / a + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        exact (div_le_iff₀ ha_pos).mpr (by rw [mul_comm]; exact hltR.le)
      have hK_pos : 0 < (K₀ : ℝ) / (a : ℝ) := div_pos hK₀_pos_R ha_pos
      have hy_a_pos : 0 < y / (a : ℝ) := div_pos hy_pos ha_pos
      have hB_sq : ∀ {D' : ℕ}, D' < S_max / a + 1 → (D' : ℝ) ^ 2 / 4 ≤ y / (a : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ S_max / a := by omega
        have hDa : D' * a ≤ S_max := (Nat.le_div_iff_mul_le ha1).mp hD_le
        have hDaR : (D' : ℝ) * (a : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ) :=
          (by exact_mod_cast hDa : (D' : ℝ) * (a : ℝ) ≤ (S_max : ℝ)).trans hS
        have hD_sq_a : ((D' : ℝ) * (a : ℝ)) ^ 2 ≤ ((9 / 8 : ℝ) * Real.sqrt (X : ℝ)) ^ 2 := by
          gcongr
        rw [mul_pow, mul_pow, Real.sq_sqrt hX_pos.le] at hD_sq_a
        have ha_sq_ge : (a : ℝ) ≤ (a : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
          nlinarith only [this]
        have hD_div : (D' : ℝ) ^ 2 / 4 ≤ (X : ℝ) / (a : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) ha_pos]
          have hDa_le : (D' : ℝ) ^ 2 * (a : ℝ) ≤ (D' : ℝ) ^ 2 * (a : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left ha_sq_ge (sq_nonneg _)
          linarith only [hDa_le, hD_sq_a, hX_pos]
        exact hD_div.trans (div_le_div_of_nonneg_right hy_lo ha_pos.le)
      have htype := norm_sum_Ico_dyadic_typeI htypeI (fun b ↦ Real.log (b : ℝ))
        (fun b hb ↦ Real.log_nonneg (by exact_mod_cast hb))
        (fun i j hi hij ↦ Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij))
        (Nat.succ_pos (K₀ / a)) hAB hX2 hB_le_2X hK_pos hKA hy_a_pos hB_sq
      have hwB_le : Real.log ((S_max / a + 1 : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        have hB_pos : (0 : ℝ) < ((S_max / a + 1 : ℕ) : ℝ) := by positivity
        have hle1 : Real.log ((S_max / a + 1 : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hB_pos (by exact_mod_cast hB_le_2X)
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        linarith only [hle1, hlog2, Real.log_two_lt_d9]
      have heq1 : (y / (a : ℝ)) / ((K₀ : ℝ) / (a : ℝ)) ^ 2 = y * (a : ℝ) / (K₀ : ℝ) ^ 2 := by
        field_simp [ha_pos.ne']
      have heq2 : (y / (a : ℝ)) / ((K₀ : ℝ) / (a : ℝ)) = y / (K₀ : ℝ) := by
        field_simp [ha_pos.ne']
      rw [heq1, heq2] at htype
      have hbr_nn : 0 ≤ 16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ)) :=
        add_nonneg (by positivity) (by positivity)
      calc ‖∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1),
            (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖
          ≤ 4 * (1 + Real.log (X : ℝ)) * Real.log ((S_max / a + 1 : ℕ) : ℝ) *
              (16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ))) := htype
        _ ≤ 4 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) *
              (16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ))) := by
            gcongr
        _ = 4 * (1 + Real.log (X : ℝ)) ^ 2 *
              (16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ))) := by ring
    · have hIco : Finset.Ico (K₀ / a + 1) (S_max / a + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by positivity) (add_nonneg (by positivity) (by positivity))
  have hsum_a_le : ∑ a ∈ Finset.Icc 1 V, (a : ℝ) ≤ (V : ℝ) ^ 2 := by
    calc ∑ a ∈ Finset.Icc 1 V, (a : ℝ)
        ≤ ∑ _a ∈ Finset.Icc 1 V, (V : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          exact_mod_cast (Finset.mem_Icc.mp ha).2
      _ = (V : ℝ) * (V : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : V + 1 - 1 = V := by omega
          rw [this]
      _ = (V : ℝ) ^ 2 := by ring
  have hsum_split :
      (∑ a ∈ Finset.Icc 1 V,
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ)))) ≤
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (V : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) + 400 * (V : ℝ) * Real.sqrt (y / (K₀ : ℝ))) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ a ∈ Finset.Icc 1 V, 16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) ≤
        16 * (y * (V : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) := by
      have hfactor : ∀ a : ℕ, 16 * (y * (a : ℝ) / (K₀ : ℝ) ^ 2) =
          (16 * y / (K₀ : ℝ) ^ 2) * (a : ℝ) := fun a ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hy0 : 0 ≤ 16 * y / (K₀ : ℝ) ^ 2 := by positivity
      calc (16 * y / (K₀ : ℝ) ^ 2) * ∑ a ∈ Finset.Icc 1 V, (a : ℝ)
          ≤ (16 * y / (K₀ : ℝ) ^ 2) * (V : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum_a_le hy0
        _ = 16 * (y * (V : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) := by ring
    have hs2 : ∑ _a ∈ Finset.Icc 1 V, 400 * Real.sqrt (y / (K₀ : ℝ)) ≤
        400 * (V : ℝ) * Real.sqrt (y / (K₀ : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V + 1 - 1 = V := by omega
      rw [this]
      linarith only
    exact add_le_add hs1 hs2
  have hsum_terms :
      16 * (y * (V : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) + 400 * (V : ℝ) * Real.sqrt (y / (K₀ : ℝ)) ≤
        1000 * (X : ℝ) ^ (47 / 96 : ℝ) :=
    typeI_tail_bound hX1 hy_pos hy_hi hK₀_lo hV_hi (by norm_num) (by norm_num)
  have hfinal : 4 * (1 + Real.log (X : ℝ)) ^ 2 *
      (16 * (y * (V : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) + 400 * (V : ℝ) * Real.sqrt (y / (K₀ : ℝ))) ≤
      4000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) := by
    calc 4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (V : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) + 400 * (V : ℝ) * Real.sqrt (y / (K₀ : ℝ)))
        ≤ 4 * (1 + Real.log (X : ℝ)) ^ 2 * (1000 * (X : ℝ) ^ (47 / 96 : ℝ)) := by gcongr
      _ = 4000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) := by ring
  exact htri.trans (hsum_split.trans hfinal)

private lemma norm_sum_I_two_le
    (c₁ : ℕ → ℕ → ℝ) (hc1 : ∀ V m : ℕ, |c₁ V m| ≤ Real.log (m : ℝ))
    (htypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      1 ≤ D → D ≤ B → B ≤ 2 * D → (D : ℝ) ^ 2 / 4 ≤ y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B * (16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))))
    {X S_max K₀ V : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X)
    (hS : (S_max : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ))
    (hK₀_lo : (X : ℝ) ^ (47 / 96 : ℝ) / 2 ≤ (K₀ : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ))
    (hV1 : 1 ≤ V) (hK₀_pos : 1 ≤ K₀)
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (97 / 96 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
        ((c₁ V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      4000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have heq : (∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
        ((c₁ V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ m ∈ Finset.Icc 1 (V ^ 2), (c₁ V m : ℂ) *
        ∑ b ∈ Finset.Ico (K₀ / m + 1) (S_max / m + 1),
          ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K₀ S_max,
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
          ((c₁ V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
            (c₁ V mb.1 : ℂ) *
              (((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (mb.1 : ℝ)) / (mb.2 : ℝ))) := by
      intro k _
      refine Finset.sum_congr rfl fun mb hmb ↦ ?_
      have hmul : mb.1 * mb.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmb).1).1
      rw [← hmul]
      push_cast
      rw [div_div, one_mul]
    rw [Finset.sum_congr rfl hf,
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma K₀ S_max (V ^ 2)
        (fun m b ↦ (c₁ V m : ℂ) * (((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hV2_le_X : V ^ 2 ≤ X := by
    have h1 : (V : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
      have hsq : (V : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 12 : ℝ)) ^ 2 := by gcongr
      rw [rpow_sq_eq hX_pos.le] at hsq
      norm_num at hsq
      exact hsq
    have h2 : (X : ℝ) ^ (1 / 6 : ℝ) ≤ (X : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 6 : ℝ) ≤ 1)
      simpa using h
    have h3 : ((V ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith only [h1, h2]
    exact_mod_cast h3
  have hS_add1_le_2X : S_max + 1 ≤ 2 * X := by
    have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      have h0 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      have := Real.sqrt_le_sqrt (le_self_pow₀ h0 (by norm_num : 2 ≠ 0))
      simpa [Real.sqrt_sq hX_pos.le] using this
    have h1 : (S_max : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      nlinarith only [hS, hsq, this]
    exact_mod_cast h1
  have htri : ‖∑ m ∈ Finset.Icc 1 (V ^ 2), (c₁ V m : ℂ) *
      ∑ b ∈ Finset.Ico (K₀ / m + 1) (S_max / m + 1),
        ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
      ∑ m ∈ Finset.Icc 1 (V ^ 2),
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (m : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmV2 : m ≤ V ^ 2 := (Finset.mem_Icc.mp hm).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hK₀_pos_R : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_pos
    have hc1_le : ‖(c₁ V m : ℂ)‖ ≤ 1 + Real.log (X : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (hmV2.trans hV2_le_X))
      linarith only [hc1 V m, hlogm]
    rw [norm_mul]
    have hmul1 : ‖(c₁ V m : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K₀ / m + 1) (S_max / m + 1),
          ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
        (1 + Real.log (X : ℝ)) *
          ‖∑ b ∈ Finset.Ico (K₀ / m + 1) (S_max / m + 1),
            ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hc1_le (norm_nonneg _)
    refine hmul1.trans ?_
    by_cases hAB : K₀ / m + 1 < S_max / m + 1
    · have hB_le_2X : S_max / m + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self S_max m)).trans hS_add1_le_2X
      have hKA : (K₀ : ℝ) / (m : ℝ) ≤ ((K₀ / m + 1 : ℕ) : ℝ) := by
        have hlt : K₀ < m * (K₀ / m + 1) := Nat.lt_mul_div_succ K₀ hm1
        have hltR : (K₀ : ℝ) < (m : ℝ) * ((K₀ / m + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        exact (div_le_iff₀ hm_pos).mpr (by rw [mul_comm]; exact hltR.le)
      have hK_pos : 0 < (K₀ : ℝ) / (m : ℝ) := div_pos hK₀_pos_R hm_pos
      have hy_m_pos : 0 < y / (m : ℝ) := div_pos hy_pos hm_pos
      have hB_sq : ∀ {D' : ℕ}, D' < S_max / m + 1 → (D' : ℝ) ^ 2 / 4 ≤ y / (m : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ S_max / m := by omega
        have hDm : D' * m ≤ S_max := (Nat.le_div_iff_mul_le hm1).mp hD_le
        have hDmR : (D' : ℝ) * (m : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ) :=
          (by exact_mod_cast hDm : (D' : ℝ) * (m : ℝ) ≤ (S_max : ℝ)).trans hS
        have hD_sq_m : ((D' : ℝ) * (m : ℝ)) ^ 2 ≤ ((9 / 8 : ℝ) * Real.sqrt (X : ℝ)) ^ 2 := by
          gcongr
        rw [mul_pow, mul_pow, Real.sq_sqrt hX_pos.le] at hD_sq_m
        have hm_sq_ge : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith only [this]
        have hD_div : (D' : ℝ) ^ 2 / 4 ≤ (X : ℝ) / (m : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hm_pos]
          have hDm_le : (D' : ℝ) ^ 2 * (m : ℝ) ≤ (D' : ℝ) ^ 2 * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hm_sq_ge (sq_nonneg _)
          linarith only [hDm_le, hD_sq_m, hX_pos]
        exact hD_div.trans (div_le_div_of_nonneg_right hy_lo hm_pos.le)
      have htype := norm_sum_Ico_dyadic_typeI htypeI (fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ le_rfl)
        (Nat.succ_pos (K₀ / m)) hAB hX2 hB_le_2X hK_pos hKA hy_m_pos hB_sq
      have heq1 : (y / (m : ℝ)) / ((K₀ : ℝ) / (m : ℝ)) ^ 2 = y * (m : ℝ) / (K₀ : ℝ) ^ 2 := by
        field_simp [hm_pos.ne']
      have heq2 : (y / (m : ℝ)) / ((K₀ : ℝ) / (m : ℝ)) = y / (K₀ : ℝ) := by
        field_simp [hm_pos.ne']
      rw [heq1, heq2, mul_one] at htype
      calc (1 + Real.log (X : ℝ)) *
            ‖∑ b ∈ Finset.Ico (K₀ / m + 1) (S_max / m + 1),
              ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖
          ≤ (1 + Real.log (X : ℝ)) * (4 * (1 + Real.log (X : ℝ)) *
              (16 * (y * (m : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_left htype (by positivity)
        _ = 4 * (1 + Real.log (X : ℝ)) ^ 2 *
              (16 * (y * (m : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ))) := by ring
    · have hIco : Finset.Ico (K₀ / m + 1) (S_max / m + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (add_nonneg (by positivity) (by positivity))
  have hsum_m_le : ∑ m ∈ Finset.Icc 1 (V ^ 2), (m : ℝ) ≤ (V : ℝ) ^ 4 := by
    have hV2_pos : 1 ≤ V ^ 2 := Nat.one_le_pow 2 V hV1
    calc ∑ m ∈ Finset.Icc 1 (V ^ 2), (m : ℝ)
        ≤ ∑ _m ∈ Finset.Icc 1 (V ^ 2), ((V ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          exact_mod_cast (Finset.mem_Icc.mp hm).2
      _ = ((V ^ 2 : ℕ) : ℝ) * ((V ^ 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : V ^ 2 + 1 - 1 = V ^ 2 := by omega
          rw [this]
      _ = (V : ℝ) ^ 4 := by push_cast; ring
  have hsum_split :
      (∑ m ∈ Finset.Icc 1 (V ^ 2),
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (m : ℝ) / (K₀ : ℝ) ^ 2) + 400 * Real.sqrt (y / (K₀ : ℝ)))) ≤
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (V : ℝ) ^ 4 / (K₀ : ℝ) ^ 2) +
            400 * (V : ℝ) ^ 2 * Real.sqrt (y / (K₀ : ℝ))) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ m ∈ Finset.Icc 1 (V ^ 2), 16 * (y * (m : ℝ) / (K₀ : ℝ) ^ 2) ≤
        16 * (y * (V : ℝ) ^ 4 / (K₀ : ℝ) ^ 2) := by
      have hfactor : ∀ m : ℕ, 16 * (y * (m : ℝ) / (K₀ : ℝ) ^ 2) =
          (16 * y / (K₀ : ℝ) ^ 2) * (m : ℝ) := fun m ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have hy0 : 0 ≤ 16 * y / (K₀ : ℝ) ^ 2 := by positivity
      calc (16 * y / (K₀ : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 (V ^ 2), (m : ℝ)
          ≤ (16 * y / (K₀ : ℝ) ^ 2) * (V : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hsum_m_le hy0
        _ = 16 * (y * (V : ℝ) ^ 4 / (K₀ : ℝ) ^ 2) := by ring
    have hs2 : ∑ _m ∈ Finset.Icc 1 (V ^ 2), 400 * Real.sqrt (y / (K₀ : ℝ)) ≤
        400 * (V : ℝ) ^ 2 * Real.sqrt (y / (K₀ : ℝ)) := by
      have hV2_pos : 1 ≤ V ^ 2 := Nat.one_le_pow 2 V hV1
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V ^ 2 + 1 - 1 = V ^ 2 := by omega
      rw [this]; push_cast
      linarith only
    exact add_le_add hs1 hs2
  have hV2_le_rpow : ((V ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : (V : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 12 : ℝ)) ^ 2 := by gcongr
    rw [rpow_sq_eq hX_pos.le] at h1
    norm_num at h1
    push_cast
    exact h1
  have hsum_terms :
      16 * (y * ((V ^ 2 : ℕ) : ℝ) ^ 2 / (K₀ : ℝ) ^ 2) +
        400 * ((V ^ 2 : ℕ) : ℝ) * Real.sqrt (y / (K₀ : ℝ)) ≤
        1000 * (X : ℝ) ^ (47 / 96 : ℝ) :=
    typeI_tail_bound hX1 hy_pos hy_hi hK₀_lo hV2_le_rpow (by norm_num) (by norm_num)
  push_cast at hsum_terms
  have hfinal : 4 * (1 + Real.log (X : ℝ)) ^ 2 *
      (16 * (y * (V : ℝ) ^ 4 / (K₀ : ℝ) ^ 2) + 400 * (V : ℝ) ^ 2 * Real.sqrt (y / (K₀ : ℝ))) ≤
      4000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) := by
    have hpow4 : ((V : ℝ) ^ 2) ^ 2 = (V : ℝ) ^ 4 := by ring
    rw [hpow4] at hsum_terms
    calc 4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (16 * (y * (V : ℝ) ^ 4 / (K₀ : ℝ) ^ 2) + 400 * (V : ℝ) ^ 2 * Real.sqrt (y / (K₀ : ℝ)))
        ≤ 4 * (1 + Real.log (X : ℝ)) ^ 2 * (1000 * (X : ℝ) ^ (47 / 96 : ℝ)) := by gcongr
      _ = 4000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) := by ring
  exact htri.trans (hsum_split.trans hfinal)

private def quarterBlocks (N : ℕ) : List (ℕ × ℕ) :=
  [(N, N + N / 4), (N + N / 4, N + N / 2),
   (N + N / 2, N + 3 * (N / 4)), (N + 3 * (N / 4), 2 * N)]

private def allQuarterBlocks (A₀ L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap (fun j ↦ quarterBlocks (2 ^ j * A₀))

private lemma sum_quarterBlocks {N : ℕ} (hN : 16 ≤ N) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.Ico N (2 * N), f x =
      ((quarterBlocks N).map (fun p ↦ ∑ x ∈ Finset.Ico p.1 p.2, f x)).sum := by
  simp only [quarterBlocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : N ≤ N + N / 4 := by omega
  have h2 : N + N / 4 ≤ N + N / 2 := by omega
  have h3 : N + N / 2 ≤ N + 3 * (N / 4) := by omega
  have h4 : N + 3 * (N / 4) ≤ 2 * N := by omega
  have ha := (Finset.sum_Ico_consecutive f h1 h2).symm
  have hb := (Finset.sum_Ico_consecutive f (h1.trans h2) h3).symm
  have hc := (Finset.sum_Ico_consecutive f ((h1.trans h2).trans h3) h4).symm
  rw [ha] at hb
  rw [hb] at hc
  rw [hc, add_assoc, add_assoc]

private lemma sum_allQuarterBlocks {A₀ : ℕ} (hA₀ : 16 ≤ A₀) (L : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.Ico A₀ (2 ^ L * A₀), f x =
      ((allQuarterBlocks A₀ L).map (fun p ↦ ∑ x ∈ Finset.Ico p.1 p.2, f x)).sum := by
  induction L with
  | zero =>
    simp [allQuarterBlocks]
  | succ L ih =>
    simp only [allQuarterBlocks, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_append, List.sum_append]
    have h1 : A₀ ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) L)
    have h2 : 2 ^ L * A₀ ≤ 2 ^ (L + 1) * A₀ := by
      rw [pow_succ', mul_assoc]
      omega
    have hcons := (Finset.sum_Ico_consecutive f h1 h2).symm
    rw [hcons, ih]
    congr 1
    rw [show 2 ^ (L + 1) * A₀ = 2 * (2 ^ L * A₀) by ring]
    exact sum_quarterBlocks (hA₀.trans h1) f

private lemma allQuarterBlocks_length (A₀ L : ℕ) :
    (allQuarterBlocks A₀ L).length = 4 * L := by
  induction L with
  | zero => simp [allQuarterBlocks]
  | succ L ih =>
    simp only [allQuarterBlocks, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, quarterBlocks, List.length_cons, List.length_nil] at ih ⊢
    omega

private lemma mem_allQuarterBlocks_spec {A₀ L M₁ M₂ : ℕ} (hA₀ : 16 ≤ A₀)
    (hmem : (M₁, M₂) ∈ allQuarterBlocks A₀ L) :
    A₀ ≤ M₁ ∧ M₁ ≤ M₂ ∧ M₂ ≤ 2 * M₁ ∧ 3 * M₂ ≤ 4 * M₁ ∧ M₁ ≤ 10 * (M₂ - M₁) := by
  simp only [allQuarterBlocks, List.mem_flatMap, List.mem_range, quarterBlocks, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨j, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hA_le : A₀ ≤ 2 ^ j * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) j)
    have hN : 16 ≤ 2 ^ j * A₀ := hA₀.trans hA_le
    omega
  · have hA_le : A₀ ≤ 2 ^ j * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) j)
    have hN : 16 ≤ 2 ^ j * A₀ := hA₀.trans hA_le
    omega
  · have hA_le : A₀ ≤ 2 ^ j * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) j)
    have hN : 16 ≤ 2 ^ j * A₀ := hA₀.trans hA_le
    omega
  · have hA_le : A₀ ≤ 2 ^ j * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) j)
    have hN : 16 ≤ 2 ^ j * A₀ := hA₀.trans hA_le
    omega

private lemma norm_list_sum_le {α : Type*} (L : List α) (f : α → ℂ) {U : ℝ}
    (_hU : 0 ≤ U) (hf : ∀ x ∈ L, ‖f x‖ ≤ U) :
    ‖(L.map f).sum‖ ≤ (L.length : ℝ) * U := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : ‖f a‖ ≤ U := hf a (by simp)
    have ht : ‖(t.map f).sum‖ ≤ (t.length : ℝ) * U :=
      ih (fun x hx ↦ hf x (by simp [hx]))
    calc ‖f a + (t.map f).sum‖
        ≤ ‖f a‖ + ‖(t.map f).sum‖ := norm_add_le _ _
      _ ≤ U + (t.length : ℝ) * U := add_le_add ha ht
      _ = ((t.length : ℝ) + 1) * U := by ring

private lemma norm_double_list_sum_le {α β : Type*} (L₁ : List α) (L₂ : List β)
    (F : α → β → ℂ) {U : ℝ} (hU : 0 ≤ U) (hF : ∀ x ∈ L₁, ∀ y ∈ L₂, ‖F x y‖ ≤ U) :
    ‖(L₁.map (fun x ↦ (L₂.map (fun y ↦ F x y)).sum)).sum‖ ≤
      (L₁.length : ℝ) * (L₂.length : ℝ) * U := by
  have h1 := norm_list_sum_le L₁ (fun x ↦ (L₂.map (fun y ↦ F x y)).sum)
    (mul_nonneg (Nat.cast_nonneg _) hU)
    (fun x hx ↦ norm_list_sum_le L₂ (F x) hU (fun y hy ↦ hF x hx y hy))
  linarith only [h1, show (L₁.length : ℝ) * ((L₂.length : ℝ) * U) =
    (L₁.length : ℝ) * (L₂.length : ℝ) * U by ring]

private noncomputable def vaughanG (c₂ : ℕ → ℕ → ℝ) (K₀ S_max V : ℕ) (y : ℝ) (m r : ℕ) : ℂ :=
  if K₀ < m * r ∧ m * r ≤ S_max then
    ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
      Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))
  else 0

private lemma norm_sum_typeII_ordered_le
    (htypeII : ∀ {M₁ M₂ R₁ R₂ K₁ K₂ Q : ℕ} {y : ℝ} (α β : ℕ → ℝ),
      1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R₁ → R₁ ≤ R₂ →
      1 ≤ Q → Q ≤ R₂ - R₁ →
      ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y →
      ‖∑ m ∈ Finset.Ico M₁ M₂,
          ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
            ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
            2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
              (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))))
    {M₁ M₂ R₁ R₂ K₀ S_max Q V X : ℕ} {y : ℝ} (α β : ℕ → ℝ)
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hV1 : 1 ≤ V) (hV_lo : (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (V : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (1 / 32 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ))
    (hM1 : V + 1 ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M₁) (hM_ratio : 3 * M₂ ≤ 4 * M₁)
    (hR1 : V + 1 ≤ R₁) (hR12 : R₁ ≤ R₂) (hR2 : R₂ ≤ 2 * R₁) (hR_ratio : 3 * R₂ ≤ 4 * R₁)
    (hQR : Q ≤ R₂ - R₁)
    (hMR_S : M₁ * R₁ ≤ S_max)
    (hS : (S_max : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ))
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (97 / 96 : ℝ))
    (hα : ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 ≤ 12 * (1 + Real.log (X : ℝ)) ^ 3 * (M₁ : ℝ))
    (hβ : ∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2 ≤ 12 * (1 + Real.log (X : ℝ)) ^ 3 * (R₁ : ℝ)) :
    ‖∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
          ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ≤
      1000 * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (47 / 96 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hM1_1 : 1 ≤ M₁ := by omega
  have hR1_1 : 1 ≤ R₁ := by omega
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM1_1
  have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast hR1_1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hMR_prod : (M₁ : ℝ) * (R₁ : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ) :=
    (by exact_mod_cast hMR_S : (M₁ : ℝ) * (R₁ : ℝ) ≤ (S_max : ℝ)).trans hS
  have hM2R2_prod : (M₂ : ℝ) * (R₂ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    have hM_R : (M₂ : ℝ) ≤ (4 / 3 : ℝ) * (M₁ : ℝ) := by
      have : 3 * (M₂ : ℝ) ≤ 4 * (M₁ : ℝ) := by exact_mod_cast hM_ratio
      linarith
    have hR_R : (R₂ : ℝ) ≤ (4 / 3 : ℝ) * (R₁ : ℝ) := by
      have : 3 * (R₂ : ℝ) ≤ 4 * (R₁ : ℝ) := by exact_mod_cast hR_ratio
      linarith
    calc (M₂ : ℝ) * (R₂ : ℝ)
        ≤ ((4 / 3 : ℝ) * (M₁ : ℝ)) * ((4 / 3 : ℝ) * (R₁ : ℝ)) :=
          mul_le_mul hM_R hR_R (by positivity) (by positivity)
      _ = (16 / 9 : ℝ) * ((M₁ : ℝ) * (R₁ : ℝ)) := by ring
      _ ≤ (16 / 9 : ℝ) * ((9 / 8 : ℝ) * Real.sqrt (X : ℝ)) := by gcongr
      _ = 2 * Real.sqrt (X : ℝ) := by ring
  have hy_M2R2 : ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y := by
    have hsq : ((M₂ : ℝ) * (R₂ : ℝ)) ^ 2 ≤ (2 * Real.sqrt (X : ℝ)) ^ 2 := by
      gcongr
    rw [mul_pow, mul_pow, Real.sq_sqrt hX_pos.le] at hsq
    linarith only [hsq, hy_lo]
  have hII := @htypeII M₁ M₂ R₁ R₂ K₀ S_max Q y α β hM1_1 hM12 hM2 hR1_1 hR12 hQ1 hQR hy_M2R2
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hL1_pos : 0 < L1 := by dsimp [L1]; linarith
  have hA_nn : 0 ≤ ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR_span : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast (by omega : R₂ - R₁ ≤ R₁)
  have hM_span : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : M₂ - M₁ ≤ M₁)
  have hMR_prod2 : (M₁ : ℝ) * (R₁ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    nlinarith only [hMR_prod, Real.sqrt_nonneg (X : ℝ)]
  have hM1_lo : (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (M₁ : ℝ) := by
    have : (V : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : V ≤ M₁)
    linarith only [hV_lo, this]
  have hterm1 : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (Q : ℝ) ≤ 8 * (X : ℝ) ^ (47 / 48 : ℝ) := by
    have hsq : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
      calc ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2
          ≤ (2 * Real.sqrt (X : ℝ)) ^ 2 := by gcongr
        _ = 4 * (X : ℝ) := by rw [mul_pow, Real.sq_sqrt hX_pos.le]; norm_num
    have hdiv : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (Q : ℝ) ≤
        (4 * (X : ℝ)) / ((X : ℝ) ^ (1 / 32 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hsq hQ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo)
    have hEq : (4 * (X : ℝ)) / ((X : ℝ) ^ (1 / 32 : ℝ) / 2) = 8 * (X : ℝ) ^ (31 / 32 : ℝ) := by
      rw [show (4 * (X : ℝ)) / ((X : ℝ) ^ (1 / 32 : ℝ) / 2) =
          8 * ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 32 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have hpow : (X : ℝ) ^ (31 / 32 : ℝ) ≤ (X : ℝ) ^ (47 / 48 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hdiv, hEq, hpow]
  have hterm2 : 32 * y * (Q : ℝ) / (M₁ : ℝ) ≤ 128 * (X : ℝ) ^ (47 / 48 : ℝ) := by
    have hnum : 32 * y * (Q : ℝ) ≤ 64 * (X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ) := by
      have h1 : 32 * y * (Q : ℝ) ≤ 32 * (2 * (X : ℝ) ^ (97 / 96 : ℝ)) * (X : ℝ) ^ (1 / 32 : ℝ) := by
        gcongr
      linarith only [h1, show 32 * (2 * (X : ℝ) ^ (97 / 96 : ℝ)) * (X : ℝ) ^ (1 / 32 : ℝ) =
        64 * (X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ) by ring]
    have hdiv : 32 * y * (Q : ℝ) / (M₁ : ℝ) ≤
        (64 * (X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hnum hM1_pos.le).trans
        (div_le_div_of_nonneg_left
          (by positivity : 0 ≤ 64 * (X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ))
          (by positivity) hM1_lo)
    have hEq : (64 * (X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) =
        128 * (X : ℝ) ^ (92 / 96 : ℝ) := by
      rw [show (64 * (X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) =
          128 * ((X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ) / (X : ℝ) ^ (1 / 12 : ℝ)) by ring,
        rpow_div_rpow_eq hX_pos]
      norm_num
    have hpow : (X : ℝ) ^ (92 / 96 : ℝ) ≤ (X : ℝ) ^ (47 / 48 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hdiv, hEq, hpow]
  have hterm3 : 800 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) *
      Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) ≤ 3200 * (X : ℝ) ^ (47 / 48 : ℝ) := by
    set W : ℝ := (M₁ : ℝ) * (R₁ : ℝ) ^ 2
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hW_mul_sqrt : W * Real.sqrt (y * (Q : ℝ) / W) = Real.sqrt (W * (y * (Q : ℝ))) := by
      calc W * Real.sqrt (y * (Q : ℝ) / W)
          = Real.sqrt (W ^ 2) * Real.sqrt (y * (Q : ℝ) / W) := by
            rw [Real.sqrt_sq hW_pos.le]
        _ = Real.sqrt (W ^ 2 * (y * (Q : ℝ) / W)) := (Real.sqrt_mul (sq_nonneg W) _).symm
        _ = Real.sqrt (W * (y * (Q : ℝ))) := by
            congr 1
            field_simp [hW_pos.ne']
    have hW_le : W ≤ 8 * (X : ℝ) ^ (11 / 12 : ℝ) := by
      have hR1_le : (R₁ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) / (M₁ : ℝ) :=
        (le_div_iff₀ hM1_pos).mpr (by rw [mul_comm]; exact hMR_prod2)
      have hW_eq : W = ((M₁ : ℝ) * (R₁ : ℝ)) * (R₁ : ℝ) := by dsimp [W]; ring
      have hW_1 : W ≤ (2 * Real.sqrt (X : ℝ)) * (2 * Real.sqrt (X : ℝ) / (M₁ : ℝ)) := by
        rw [hW_eq]
        exact mul_le_mul hMR_prod2 hR1_le hR1_pos.le (by positivity)
      have hW_2 : (2 * Real.sqrt (X : ℝ)) * (2 * Real.sqrt (X : ℝ) / (M₁ : ℝ)) =
          4 * (X : ℝ) / (M₁ : ℝ) := by
        have : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
        field_simp [hM1_pos.ne']
        nlinarith only [this]
      have hW_3 : 4 * (X : ℝ) / (M₁ : ℝ) ≤ (4 * (X : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_lo
      have hW_4 : (4 * (X : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) = 8 * (X : ℝ) ^ (11 / 12 : ℝ) := by
        rw [show (4 * (X : ℝ)) / ((X : ℝ) ^ (1 / 12 : ℝ) / 2) =
            8 * ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 12 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hX_pos]
        norm_num
      exact (hW_1.trans hW_2.le).trans (hW_3.trans hW_4.le)
    have hprod_le : W * (y * (Q : ℝ)) ≤ (4 * (X : ℝ) ^ (47 / 48 : ℝ)) ^ 2 := by
      have h1 : W * (y * (Q : ℝ)) ≤
          (8 * (X : ℝ) ^ (11 / 12 : ℝ)) * ((2 * (X : ℝ) ^ (97 / 96 : ℝ)) * (X : ℝ) ^ (1 / 32 : ℝ)) := by
        apply mul_le_mul hW_le (mul_le_mul hy_hi hQ_hi hQ_pos.le (by positivity))
          (mul_nonneg hy_pos.le hQ_pos.le) (by positivity)
      have h2 : (8 * (X : ℝ) ^ (11 / 12 : ℝ)) *
            ((2 * (X : ℝ) ^ (97 / 96 : ℝ)) * (X : ℝ) ^ (1 / 32 : ℝ)) =
          (4 * (X : ℝ) ^ (47 / 48 : ℝ)) ^ 2 := by
        rw [show (8 * (X : ℝ) ^ (11 / 12 : ℝ)) *
              ((2 * (X : ℝ) ^ (97 / 96 : ℝ)) * (X : ℝ) ^ (1 / 32 : ℝ)) =
            16 * ((X : ℝ) ^ (11 / 12 : ℝ) * (X : ℝ) ^ (97 / 96 : ℝ) * (X : ℝ) ^ (1 / 32 : ℝ)) by ring,
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, mul_pow, rpow_sq_eq hX_pos.le]
        norm_num
      exact h1.trans h2.le
    have hsqrt_le : Real.sqrt (W * (y * (Q : ℝ))) ≤ 4 * (X : ℝ) ^ (47 / 48 : ℝ) := by
      calc Real.sqrt (W * (y * (Q : ℝ)))
          ≤ Real.sqrt ((4 * (X : ℝ) ^ (47 / 48 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = 4 * (X : ℝ) ^ (47 / 48 : ℝ) := Real.sqrt_sq (by positivity)
    rw [mul_assoc, hW_mul_sqrt]
    linarith only [hsqrt_le]
  have h_eq_rhs :
      (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
        (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
          2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
            (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
              400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) =
      (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
        (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
          (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) := by
    ring
  have hpref : (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
      (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) ≤
      288 * L1 ^ 6 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) := by
    have h1 : 2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ) ≤ 2 * (R₁ : ℝ) / (Q : ℝ) := by gcongr
    have h2 : (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) ≤
        (2 * (R₁ : ℝ) / (Q : ℝ)) * (12 * L1 ^ 3 * (M₁ : ℝ)) * (12 * L1 ^ 3 * (R₁ : ℝ)) := by
      exact mul_le_mul (mul_le_mul h1 hα hA_nn (by positivity)) hβ hB_nn (by positivity)
    linarith only [h2, show (2 * (R₁ : ℝ) / (Q : ℝ)) * (12 * L1 ^ 3 * (M₁ : ℝ)) *
        (12 * L1 ^ 3 * (R₁ : ℝ)) = 288 * L1 ^ 6 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) by ring]
  have hbr_le :
      ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
        (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
          800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) ≤
      3336 * (X : ℝ) ^ (47 / 48 : ℝ) := by
    have hbr1 : ((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
        800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) ≤
      (M₁ : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
        800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
      linarith only [hM_span]
    have hmul : ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) ≤
        ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          ((M₁ : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left hbr1 (by positivity)
    have hid :
        ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          ((M₁ : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) =
        ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (Q : ℝ) + 32 * y * (Q : ℝ) / (M₁ : ℝ) +
          800 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) *
            Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
      field_simp [hQ_pos.ne', hM1_pos.ne', hR1_pos.ne']
    rw [hid] at hmul
    linarith only [hmul, hterm1, hterm2, hterm3]
  have hbr_nn : 0 ≤ ((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
      800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
    positivity
  have hsq_le : ‖∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
          ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
      (1000 * L1 ^ 3 * (X : ℝ) ^ (47 / 96 : ℝ)) ^ 2 := by
    have hcomb :
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
            (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
              800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) ≤
        (288 * L1 ^ 6 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ))) *
            (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
              800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right hpref hbr_nn
    have hcomb2 :
        288 * L1 ^ 6 * (((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) ≤
        288 * L1 ^ 6 * (3336 * (X : ℝ) ^ (47 / 48 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbr_le (by positivity)
    have h960768 : 288 * L1 ^ 6 * (3336 * (X : ℝ) ^ (47 / 48 : ℝ)) ≤
        (1000 * L1 ^ 3 * (X : ℝ) ^ (47 / 96 : ℝ)) ^ 2 := by
      have hsq_rhs : (1000 * L1 ^ 3 * (X : ℝ) ^ (47 / 96 : ℝ)) ^ 2 =
          1000000 * L1 ^ 6 * (X : ℝ) ^ (47 / 48 : ℝ) := by
        rw [mul_pow, mul_pow, ← pow_mul, rpow_sq_eq hX_pos.le]
        norm_num
      rw [hsq_rhs]
      have hL6_nn : 0 ≤ L1 ^ 6 := pow_nonneg hL1_pos.le 6
      have hX47_nn : 0 ≤ (X : ℝ) ^ (47 / 48 : ℝ) := Real.rpow_nonneg hX_pos.le _
      have hprod_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (47 / 48 : ℝ) := mul_nonneg hL6_nn hX47_nn
      have hring2 : 288 * L1 ^ 6 * (3336 * (X : ℝ) ^ (47 / 48 : ℝ)) =
          960768 * (L1 ^ 6 * (X : ℝ) ^ (47 / 48 : ℝ)) := by ring
      have hring3 : 1000000 * L1 ^ 6 * (X : ℝ) ^ (47 / 48 : ℝ) =
          1000000 * (L1 ^ 6 * (X : ℝ) ^ (47 / 48 : ℝ)) := by ring
      linarith only [hprod_nn, hring2, hring3]
    rw [h_eq_rhs] at hII
    have hring : (288 * L1 ^ 6 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ))) *
          (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) =
        288 * L1 ^ 6 * (((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          (((M₂ - M₁ : ℕ) : ℝ) + 32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) := by ring
    exact hII.trans (hcomb.trans (by rw [hring]; exact hcomb2.trans h960768))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_le

private lemma norm_sum_typeII_block_le
    (c₂ : ℕ → ℕ → ℝ)
    (hc2 : ∀ {V M : ℕ}, 1 ≤ V → 1 ≤ M →
      ∑ m ∈ Finset.Ico M (2 * M), (c₂ V m) ^ 2 ≤
        4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3)
    (htypeII : ∀ {M₁ M₂ R₁ R₂ K₁ K₂ Q : ℕ} {y : ℝ} (α β : ℕ → ℝ),
      1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R₁ → R₁ ≤ R₂ →
      1 ≤ Q → Q ≤ R₂ - R₁ →
      ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y →
      ‖∑ m ∈ Finset.Ico M₁ M₂,
          ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
            ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
            2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
              (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))))
    {M₁ M₂ R₁ R₂ K₀ S_max Q V X : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hX_41 : (400 : ℝ) ≤ (X : ℝ) ^ (41 / 96 : ℝ))
    (hV1 : 1 ≤ V) (hV_lo : (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (V : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ))
    (hK₀_lo : (X : ℝ) ^ (47 / 96 : ℝ) / 2 ≤ (K₀ : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (1 / 32 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ))
    (hM1 : V + 1 ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M₁)
    (hM_ratio : 3 * M₂ ≤ 4 * M₁) (hM_span : M₁ ≤ 10 * (M₂ - M₁))
    (hR1 : V + 1 ≤ R₁) (hR12 : R₁ ≤ R₂) (hR2 : R₂ ≤ 2 * R₁)
    (hR_ratio : 3 * R₂ ≤ 4 * R₁) (hR_span : R₁ ≤ 10 * (R₂ - R₁))
    (hS : (S_max : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ))
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (97 / 96 : ℝ)) :
    ‖∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
          ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ≤
      1000 * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (47 / 96 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  by_cases hne : ∃ m ∈ Finset.Ico M₁ M₂, ∃ r ∈ Finset.Ico R₁ R₂, K₀ < m * r ∧ m * r ≤ S_max
  · rcases hne with ⟨m₀, hm₀, r₀, hr₀, hK₀_lt, hmr_le⟩
    have hm₀_mem := Finset.mem_Ico.mp hm₀
    have hr₀_mem := Finset.mem_Ico.mp hr₀
    have hMR_S : M₁ * R₁ ≤ S_max := (Nat.mul_le_mul hm₀_mem.1 hr₀_mem.1).trans hmr_le
    have hK₀_M2R2 : K₀ < M₂ * R₂ :=
      hK₀_lt.trans (mul_lt_mul'' hm₀_mem.2 hr₀_mem.2 (by omega) (by omega))
    have hV_le_X : V ≤ X := by
      have h1 : (V : ℝ) ≤ (X : ℝ) := hV_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 12 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hS_le_2X : S_max ≤ X := by
      have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        have := Real.sqrt_le_sqrt (le_self_pow₀ hX1 (by norm_num : 2 ≠ 0))
        simpa [Real.sqrt_sq hX_pos.le] using this
      have h1 : (S_max : ℝ) ≤ (9 / 8 : ℝ) * (X : ℝ) := hS.trans (by linarith)
      have h2 : (9 / 8 : ℝ) * (X : ℝ) ≤ 2 * (X : ℝ) := by linarith
      -- Actually S_max ≤ 2 * X suffices for log (2 * X), let's check!
      have h3 : (S_max : ℝ) ≤ 2 * (X : ℝ) := h1.trans h2
      have h4 : S_max ≤ 2 * X := by exact_mod_cast h3
      -- Wait: if M₁ ≤ S_max ≤ 2 * X, then M₂ ≤ 4 * X, still fine! Or (9/8)*X ≤ 2*X!
      -- Wait: better to check M₁ * R₁ ≤ S_max -> R₁ ≤ S_max -> 2 * R₁ ≤ 4 * X -> log(4X) ≤ 2 + log X?
      -- Wait: in S_max ≤ (9 / 8) * √X, since 2^192 ≤ X, (9/8)*√X ≤ X! Let's prove (9/8)*√X ≤ X from hX_41!
      have hX_ge_16 : (16 : ℝ) ≤ (X : ℝ) := by
        have h1 : (400 : ℝ) ≤ (X : ℝ) ^ (41 / 96 : ℝ) := hX_41
        have h2 : (X : ℝ) ^ (41 / 96 : ℝ) ≤ (X : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (41 / 96 : ℝ) ≤ 1)).trans
            (by rw [Real.rpow_one])
        linarith
      have hsq_4 : 4 ≤ Real.sqrt (X : ℝ) := by
        have : (4 : ℝ) ^ 2 ≤ (X : ℝ) := by linarith
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt this
      have h98 : (9 / 8 : ℝ) * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        nlinarith only [hsq_4, Real.sq_sqrt hX_pos.le]
      exact_mod_cast hS.trans h98
    have hM1_le_X : M₁ ≤ X :=
      (Nat.le_mul_of_pos_right M₁ (by omega : 0 < R₁)).trans (hMR_S.trans hS_le_2X)
    have hR1_le_X : R₁ ≤ X :=
      (Nat.le_mul_of_pos_left R₁ (by omega : 0 < M₁)).trans (hMR_S.trans hS_le_2X)
    have hc2_bound : ∀ {A B : ℕ}, 1 ≤ A → B ≤ 2 * A →
        ∑ a ∈ Finset.Ico A B, (c₂ V a) ^ 2 ≤ 12 * (1 + Real.log (X : ℝ)) ^ 3 * (A : ℝ) := by
      intro A B hA1 hB2
      have hsub : Finset.Ico A B ⊆ Finset.Ico A (2 * A) := Finset.Ico_subset_Ico_right hB2
      have h1 : ∑ a ∈ Finset.Ico A B, (c₂ V a) ^ 2 ≤ ∑ a ∈ Finset.Ico A (2 * A), (c₂ V a) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      have h2 := hc2 hV1 hA1
      have hlogV : 1 + Real.log (V : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV1
        linarith [Real.log_le_log hV_pos (by exact_mod_cast hV_le_X : (V : ℝ) ≤ (X : ℝ))]
      have hlogV_nn : 0 ≤ 1 + Real.log (V : ℝ) := by
        have : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV1)
        linarith
      have hcube : (1 + Real.log (V : ℝ)) ^ 3 ≤ (1 + Real.log (X : ℝ)) ^ 3 := by gcongr
      have h3 : 4 * (A : ℝ) * (1 + Real.log (V : ℝ)) ^ 3 ≤
          12 * (1 + Real.log (X : ℝ)) ^ 3 * (A : ℝ) := by
        have hA_nn : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
        have hL_nn : 0 ≤ (1 + Real.log (X : ℝ)) ^ 3 := pow_nonneg (by linarith) 3
        nlinarith only [hcube, hA_nn, hL_nn]
      exact h1.trans (h2.trans h3)
    have hΛ_bound : ∀ {A B : ℕ}, 2 ≤ A → A ≤ B → B ≤ 2 * A → A ≤ X →
        ∑ a ∈ Finset.Ico A B, (ArithmeticFunction.vonMangoldt a) ^ 2 ≤
          12 * (1 + Real.log (X : ℝ)) ^ 3 * (A : ℝ) := by
      intro A B hA2 hAB hB2 hAX
      have hB_le_2X : B ≤ 2 * X := hB2.trans (Nat.mul_le_mul_left 2 hAX)
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have hlogB : Real.log (B : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        have h1 : Real.log (B : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hB_pos (by exact_mod_cast hB_le_2X)
        have h2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        linarith only [h1, h2, Real.log_two_lt_d9]
      have hsq_le : ∑ a ∈ Finset.Ico A B, (ArithmeticFunction.vonMangoldt a) ^ 2 ≤
          Real.log (B : ℝ) * ∑ a ∈ Finset.Ico A B, ArithmeticFunction.vonMangoldt a := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_mem := Finset.mem_Ico.mp ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
        have hΛ_le : ArithmeticFunction.vonMangoldt a ≤ Real.log (a : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        have hloga : Real.log (a : ℝ) ≤ Real.log (B : ℝ) :=
          Real.log_le_log ha_pos (by exact_mod_cast ha_mem.2.le)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hΛ_le.trans hloga) hΛ_nn
      have hsub : Finset.Ico A B ⊆ Finset.Icc 2 B := by
        intro a ha
        simp only [Finset.mem_Ico, Finset.mem_Icc] at ha ⊢
        omega
      have hsumΛ : ∑ a ∈ Finset.Ico A B, ArithmeticFunction.vonMangoldt a ≤ 6 * (B : ℝ) := by
        calc ∑ a ∈ Finset.Ico A B, ArithmeticFunction.vonMangoldt a
            ≤ ∑ a ∈ Finset.Icc 2 B, ArithmeticFunction.vonMangoldt a :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
          _ ≤ 6 * (B : ℝ) := sum_vonMangoldt_Icc_two_le B
      have hB_le_2A : 6 * (B : ℝ) ≤ 12 * (A : ℝ) := by
        have : (B : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hB2
        linarith
      have hL1 : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
      have hL_cube : 1 + Real.log (X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 3 :=
        le_self_pow₀ hL1 (by norm_num : 3 ≠ 0)
      have hsumΛ_nn : 0 ≤ ∑ a ∈ Finset.Ico A B, ArithmeticFunction.vonMangoldt a :=
        Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      have hlogB_nn : 0 ≤ Real.log (B : ℝ) := by
        by_cases h1B : 1 ≤ B
        · exact Real.log_nonneg (by exact_mod_cast h1B)
        · have : B = 0 := by omega
          subst this; simp
      calc ∑ a ∈ Finset.Ico A B, (ArithmeticFunction.vonMangoldt a) ^ 2
          ≤ Real.log (B : ℝ) * ∑ a ∈ Finset.Ico A B, ArithmeticFunction.vonMangoldt a := hsq_le
        _ ≤ (1 + Real.log (X : ℝ)) * (12 * (A : ℝ)) :=
            mul_le_mul hlogB (hsumΛ.trans hB_le_2A) hsumΛ_nn (by linarith)
        _ ≤ (1 + Real.log (X : ℝ)) ^ 3 * (12 * (A : ℝ)) := by
            gcongr
        _ = 12 * (1 + Real.log (X : ℝ)) ^ 3 * (A : ℝ) := by ring
    have hQ_span_of_le : ∀ {A₁ A₂ B₁ B₂ : ℕ},
        A₁ ≤ B₁ → 3 * A₂ ≤ 4 * A₁ → 3 * B₂ ≤ 4 * B₁ → B₁ ≤ 10 * (B₂ - B₁) →
        K₀ < A₂ * B₂ → Q ≤ B₂ - B₁ := by
      intro A₁ A₂ B₁ B₂ hAB hA_rat hB_rat hB_sp hK_lt
      have hK_lt_R : (K₀ : ℝ) < (A₂ : ℝ) * (B₂ : ℝ) := by exact_mod_cast hK_lt
      have hA_R : (A₂ : ℝ) ≤ (4 / 3 : ℝ) * (A₁ : ℝ) := by
        have : 3 * (A₂ : ℝ) ≤ 4 * (A₁ : ℝ) := by exact_mod_cast hA_rat
        linarith
      have hB_R : (B₂ : ℝ) ≤ (4 / 3 : ℝ) * (B₁ : ℝ) := by
        have : 3 * (B₂ : ℝ) ≤ 4 * (B₁ : ℝ) := by exact_mod_cast hB_rat
        linarith
      have hAB_R : (A₁ : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hAB
      have hB1_sq : (X : ℝ) ^ (47 / 96 : ℝ) / 4 ≤ (B₁ : ℝ) ^ 2 := by
        have h1 : (X : ℝ) ^ (47 / 96 : ℝ) / 2 < (16 / 9 : ℝ) * (B₁ : ℝ) ^ 2 := by
          calc (X : ℝ) ^ (47 / 96 : ℝ) / 2 ≤ (K₀ : ℝ) := hK₀_lo
            _ < (A₂ : ℝ) * (B₂ : ℝ) := hK_lt_R
            _ ≤ ((4 / 3 : ℝ) * (A₁ : ℝ)) * ((4 / 3 : ℝ) * (B₁ : ℝ)) :=
                mul_le_mul hA_R hB_R (by positivity) (by positivity)
            _ ≤ ((4 / 3 : ℝ) * (B₁ : ℝ)) * ((4 / 3 : ℝ) * (B₁ : ℝ)) := by gcongr
            _ = (16 / 9 : ℝ) * (B₁ : ℝ) ^ 2 := by ring
        have hX47_nn : 0 ≤ (X : ℝ) ^ (47 / 96 : ℝ) := Real.rpow_nonneg hX_pos.le _
        linarith only [h1, hX47_nn]
      have hQ_sq : (10 * (Q : ℝ)) ^ 2 ≤ (B₁ : ℝ) ^ 2 := by
        have hQ2 : (Q : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 16 : ℝ) := by
          have h := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mpr hQ_hi
          have h' : ((X : ℝ) ^ (1 / 32 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 16 : ℝ) := by
            rw [rpow_sq_eq hX_pos.le]; norm_num
          linarith only [h, h']
        have h47 : (X : ℝ) ^ (41 / 96 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) = (X : ℝ) ^ (47 / 96 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have h100 : (10 * (Q : ℝ)) ^ 2 ≤ (X : ℝ) ^ (47 / 96 : ℝ) / 4 := by
          have h1 : 100 * (Q : ℝ) ^ 2 ≤ ((X : ℝ) ^ (41 / 96 : ℝ) / 4) * (X : ℝ) ^ (1 / 16 : ℝ) := by
            have h400 : (100 : ℝ) ≤ (X : ℝ) ^ (41 / 96 : ℝ) / 4 := by linarith
            exact mul_le_mul h400 hQ2 (sq_nonneg _) (by positivity)
          have h2 : ((X : ℝ) ^ (41 / 96 : ℝ) / 4) * (X : ℝ) ^ (1 / 16 : ℝ) =
              (X : ℝ) ^ (47 / 96 : ℝ) / 4 := by
            linarith only [h47, show ((X : ℝ) ^ (41 / 96 : ℝ) / 4) * (X : ℝ) ^ (1 / 16 : ℝ) =
              ((X : ℝ) ^ (41 / 96 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ)) / 4 by ring]
          linarith only [h1, h2, show (10 * (Q : ℝ)) ^ 2 = 100 * (Q : ℝ) ^ 2 by ring]
        exact h100.trans hB1_sq
      have h10Q : 10 * (Q : ℝ) ≤ (B₁ : ℝ) :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hQ_sq
      have h10Q_nat : 10 * Q ≤ B₁ := by exact_mod_cast h10Q
      omega
    by_cases hord : M₁ ≤ R₁
    · have hQR : Q ≤ R₂ - R₁ :=
        hQ_span_of_le hord hM_ratio hR_ratio hR_span hK₀_M2R2
      exact norm_sum_typeII_ordered_le htypeII (c₂ V) ArithmeticFunction.vonMangoldt
        hX1 hV1 hV_lo hQ1 hQ_lo hQ_hi hM1 hM12 hM2 hM_ratio hR1 hR12 hR2 hR_ratio hQR
        hMR_S hS hy_lo hy_hi
        (hc2_bound (by omega) hM2)
        (hΛ_bound (by omega) hR12 hR2 hR1_le_X)
    · have hord' : R₁ ≤ M₁ := by omega
      have hQM : Q ≤ M₂ - M₁ :=
        hQ_span_of_le hord' hR_ratio hM_ratio hM_span (by rw [mul_comm]; exact hK₀_M2R2)
      have hswap :
          (∑ m ∈ Finset.Ico M₁ M₂,
              ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
                ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) =
            ∑ r ∈ Finset.Ico R₁ R₂,
              ∑ m ∈ (Finset.Ico M₁ M₂).filter (fun m ↦ K₀ < r * m ∧ r * m ≤ S_max),
                ((ArithmeticFunction.vonMangoldt r * c₂ V m : ℝ) : ℂ) *
                  Andrica.Vendor.e (y / ((r * m : ℕ) : ℝ)) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_comm r m, mul_comm (c₂ V m) (ArithmeticFunction.vonMangoldt r)]
      rw [hswap]
      exact norm_sum_typeII_ordered_le htypeII ArithmeticFunction.vonMangoldt (c₂ V)
        hX1 hV1 hV_lo hQ1 hQ_lo hQ_hi hR1 hR12 hR2 hR_ratio hM1 hM12 hM2 hM_ratio hQM
        (by rw [mul_comm]; exact hMR_S) hS hy_lo hy_hi
        (hΛ_bound (by omega) hR12 hR2 hR1_le_X)
        (hc2_bound (by omega) hM2)
  · push Not at hne
    have hzero : (∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
          ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hemp : (Finset.Ico R₁ R₂).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr hP
        exact absurd hP.2 (Nat.not_le_of_gt (hne m hm r hr hP.1))
      rw [hemp, Finset.sum_empty]
    rw [hzero, norm_zero]
    positivity

private lemma norm_sum_II_le
    (c₂ : ℕ → ℕ → ℝ)
    (hc2 : ∀ {V M : ℕ}, 1 ≤ V → 1 ≤ M →
      ∑ m ∈ Finset.Ico M (2 * M), (c₂ V m) ^ 2 ≤
        4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3)
    (htypeII : ∀ {M₁ M₂ R₁ R₂ K₁ K₂ Q : ℕ} {y : ℝ} (α β : ℕ → ℝ),
      1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R₁ → R₁ ≤ R₂ →
      1 ≤ Q → Q ≤ R₂ - R₁ →
      ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y →
      ‖∑ m ∈ Finset.Ico M₁ M₂,
          ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
            ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
            2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
              (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))))
    {X S_max K₀ V Q : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hX_41 : (400 : ℝ) ≤ (X : ℝ) ^ (41 / 96 : ℝ))
    (hV15 : 15 ≤ V) (hV_lo : (X : ℝ) ^ (1 / 12 : ℝ) / 2 ≤ (V : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ))
    (hK₀_lo : (X : ℝ) ^ (47 / 96 : ℝ) / 2 ≤ (K₀ : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (1 / 32 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ))
    (hS : (S_max : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ))
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (97 / 96 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
        ((c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      64000 * (1 + Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set A₀ : ℕ := V + 1
  set L : ℕ := Nat.log 2 S_max + 1
  set B_top : ℕ := 2 ^ L * A₀
  have hA₀_16 : 16 ≤ A₀ := by omega
  have hS_lt_Btop : S_max < B_top := by
    have h1 : S_max < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) S_max
    have h2 : 2 ^ L ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hbij :
      (∑ k ∈ Finset.Ioc K₀ S_max,
        ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
          ((c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))) =
        ∑ m ∈ Finset.Ico A₀ B_top,
          ∑ r ∈ (Finset.Ico A₀ B_top).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
            ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
              Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
      (fun z _ ↦ ⟨z.1 * z.2, (z.1, z.2)⟩)
      (fun x hx ↦ ?_)
      (fun z hz ↦ ?_)
      (fun x hx ↦ ?_)
      (fun z hz ↦ ?_)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
        Nat.mem_divisorsAntidiagonal] at hx
      rcases hx with ⟨⟨hK, hS_k⟩, ⟨hmul, _⟩, hV_1, hV_2⟩
      have hm_le_k : x.2.1 ≤ x.1 := by
        rw [← hmul]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hr_le_k : x.2.2 ≤ x.1 := by
        rw [← hmul]
        exact Nat.le_mul_of_pos_left _ (by omega)
      have hK_lt : K₀ < x.2.1 * x.2.2 := by rw [hmul]; exact hK
      have hS_le : x.2.1 * x.2.2 ≤ S_max := by rw [hmul]; exact hS_k
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter]
      exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, hK_lt, hS_le⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hz
      rcases hz with ⟨⟨hmA, _⟩, ⟨⟨hrA, _⟩, hK_lt, hS_le⟩⟩
      have hne : z.1 * z.2 ≠ 0 := by omega
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
        Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨hK_lt, hS_le⟩, ⟨by simp [hne], by omega, by omega⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
      ext <;> simp [hx.2.1.1]
    · simp
    · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
      rw [hx.2.1.1]
  rw [hbij]
  have hG_eq :
      (∑ m ∈ Finset.Ico A₀ B_top,
        ∑ r ∈ (Finset.Ico A₀ B_top).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
          ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) =
        ∑ m ∈ Finset.Ico A₀ B_top, ∑ r ∈ Finset.Ico A₀ B_top, vaughanG c₂ K₀ S_max V y m r := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_filter]
    rfl
  rw [hG_eq]
  have hsplit_outer :
      (∑ m ∈ Finset.Ico A₀ B_top, ∑ r ∈ Finset.Ico A₀ B_top, vaughanG c₂ K₀ S_max V y m r) =
        ((allQuarterBlocks A₀ L).map (fun p ↦
          ((allQuarterBlocks A₀ L).map (fun q ↦
            ∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
              vaughanG c₂ K₀ S_max V y m r)).sum)).sum := by
    dsimp only [B_top]
    rw [sum_allQuarterBlocks hA₀_16 L]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    have hinner : ∀ m : ℕ,
        (∑ r ∈ Finset.Ico A₀ (2 ^ L * A₀), vaughanG c₂ K₀ S_max V y m r) =
          ((allQuarterBlocks A₀ L).map (fun q ↦
            ∑ r ∈ Finset.Ico q.1 q.2, vaughanG c₂ K₀ S_max V y m r)).sum :=
      fun m ↦ sum_allQuarterBlocks hA₀_16 L (vaughanG c₂ K₀ S_max V y m)
    simp_rw [hinner]
    clear hinner
    induction (allQuarterBlocks A₀ L) with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih]
  rw [hsplit_outer]
  set U_II : ℝ := 1000 * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (47 / 96 : ℝ)
  have hU_nn : 0 ≤ U_II := by dsimp [U_II]; positivity
  have hblock : ∀ p ∈ allQuarterBlocks A₀ L, ∀ q ∈ allQuarterBlocks A₀ L,
      ‖∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
        vaughanG c₂ K₀ S_max V y m r‖ ≤ U_II := by
    intro p hp q hq
    have hp_sp := mem_allQuarterBlocks_spec hA₀_16 hp
    have hq_sp := mem_allQuarterBlocks_spec hA₀_16 hq
    have hfilter :
        (∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
          vaughanG c₂ K₀ S_max V y m r) =
          ∑ m ∈ Finset.Ico p.1 p.2,
            ∑ r ∈ (Finset.Ico q.1 q.2).filter (fun r ↦ K₀ < m * r ∧ m * r ≤ S_max),
              ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
      rfl
    rw [hfilter]
    exact norm_sum_typeII_block_le c₂ hc2 htypeII hX2 hX_41 (by omega) hV_lo hV_hi hK₀_lo
      hQ1 hQ_lo hQ_hi hp_sp.1 hp_sp.2.1 hp_sp.2.2.1 hp_sp.2.2.2.1 hp_sp.2.2.2.2
      hq_sp.1 hq_sp.2.1 hq_sp.2.2.1 hq_sp.2.2.2.1 hq_sp.2.2.2.2 hS hy_lo hy_hi
  have hnorm_outer := norm_double_list_sum_le (allQuarterBlocks A₀ L) (allQuarterBlocks A₀ L)
    (fun p q ↦ ∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
      vaughanG c₂ K₀ S_max V y m r)
    hU_nn hblock
  have hlen : ((allQuarterBlocks A₀ L).length : ℝ) = 4 * (L : ℝ) := by
    rw [allQuarterBlocks_length]; push_cast; ring
  have hL_le : (L : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have hS_le_2X : S_max ≤ 2 * X := by
      have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        have := Real.sqrt_le_sqrt (le_self_pow₀ hX1 (by norm_num : 2 ≠ 0))
        simpa [Real.sqrt_sq hX_pos.le] using this
      have h1 : (S_max : ℝ) ≤ (9 / 8 : ℝ) * (X : ℝ) := hS.trans (by linarith)
      have h2 : (S_max : ℝ) ≤ 2 * (X : ℝ) := h1.trans (by linarith)
      exact_mod_cast h2
    have hlog_mono : Nat.log 2 S_max ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hS_le_2X
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hL_nat : L ≤ Nat.log 2 X + 2 := by dsimp [L]; omega
    have hL_R : (L : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hL_nat
    have hnat := nat_log_two_le_two_mul_log (by omega : 1 ≤ X)
    linarith
  have hlen_le : ((allQuarterBlocks A₀ L).length : ℝ) ≤ 8 * (1 + Real.log (X : ℝ)) := by
    linarith
  calc ‖((allQuarterBlocks A₀ L).map (fun p ↦
          ((allQuarterBlocks A₀ L).map (fun q ↦
            ∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
              vaughanG c₂ K₀ S_max V y m r)).sum)).sum‖
      ≤ ((allQuarterBlocks A₀ L).length : ℝ) * ((allQuarterBlocks A₀ L).length : ℝ) * U_II :=
        hnorm_outer
    _ ≤ (8 * (1 + Real.log (X : ℝ))) * (8 * (1 + Real.log (X : ℝ))) * U_II := by gcongr
    _ = 64000 * (1 + Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ) := by
        dsimp [U_II]; ring

private lemma rpow_ge_of_two_pow_192 {X : ℕ} (hX : 2 ^ 192 ≤ X) (α : ℝ) (hα : 0 ≤ α) :
    (2 : ℝ) ^ (192 * α) ≤ (X : ℝ) ^ α := by
  have h2 : (2 : ℝ) ^ 192 ≤ (X : ℝ) := by exact_mod_cast hX
  have h1 : ((2 : ℝ) ^ 192) ^ α ≤ (X : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h2 hα
  have h0 : ((2 : ℝ) ^ 192) ^ α = (2 : ℝ) ^ (192 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith only [h1, h0]

private lemma rpow_bounds_of_two_pow_192 {X : ℕ} (hX : 2 ^ 192 ≤ X) :
    2 ≤ X ∧
    (4 : ℝ) ≤ (X : ℝ) ^ (1 / 96 : ℝ) ∧
    (64 : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ) ∧
    (65536 : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ) ∧
    (400 : ℝ) ≤ (X : ℝ) ^ (41 / 96 : ℝ) ∧
    (4 : ℝ) ≤ (X : ℝ) ^ (39 / 96 : ℝ) := by
  have hX2 : 2 ≤ X := le_trans (by decide : 2 ≤ 2 ^ 192) hX
  have h96 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 96 : ℝ) := by
    have h := rpow_ge_of_two_pow_192 hX (1 / 96 : ℝ) (by norm_num)
    have h2 : (2 : ℝ) ^ (192 * (1 / 96 : ℝ)) = 4 := by norm_num
    linarith only [h, h2]
  have h32 : (64 : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ) := by
    have h := rpow_ge_of_two_pow_192 hX (1 / 32 : ℝ) (by norm_num)
    have h2 : (2 : ℝ) ^ (192 * (1 / 32 : ℝ)) = 64 := by norm_num
    linarith only [h, h2]
  have h12 : (65536 : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ) := by
    have h := rpow_ge_of_two_pow_192 hX (1 / 12 : ℝ) (by norm_num)
    have h2 : (2 : ℝ) ^ (192 * (1 / 12 : ℝ)) = 65536 := by norm_num
    linarith only [h, h2]
  have h41 : (400 : ℝ) ≤ (X : ℝ) ^ (41 / 96 : ℝ) := by
    have h := rpow_ge_of_two_pow_192 hX (41 / 96 : ℝ) (by norm_num)
    have h2 : (400 : ℝ) ≤ (2 : ℝ) ^ (192 * (41 / 96 : ℝ)) := by norm_num
    linarith only [h, h2]
  have h39 : (4 : ℝ) ≤ (X : ℝ) ^ (39 / 96 : ℝ) := by
    have h := rpow_ge_of_two_pow_192 hX (39 / 96 : ℝ) (by norm_num)
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (192 * (39 / 96 : ℝ)) := by norm_num
    linarith only [h, h2]
  exact ⟨hX2, h96, h32, h12, h41, h39⟩

private lemma floor_bounds_of_ge {t : ℝ} (ht : 2 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) ∧ (Nat.floor t : ℝ) ≤ t := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
  exact ⟨by linarith only [ht, h1], h2⟩

private lemma abs_sum_vonMangoldt_fract_le
    (c₁ c₂ : ℕ → ℕ → ℝ)
    (hvaughan : ∀ {V k : ℕ}, 1 ≤ V → V < k →
      ArithmeticFunction.vonMangoldt k =
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
          (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) -
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
          c₁ V mb.1) -
        (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
          c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2))
    (hc1 : ∀ V m : ℕ, |c₁ V m| ≤ Real.log (m : ℝ))
    (hc2 : ∀ {V M : ℕ}, 1 ≤ V → 1 ≤ M →
      ∑ m ∈ Finset.Ico M (2 * M), (c₂ V m) ^ 2 ≤
        4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3)
    (htypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      1 ≤ D → D ≤ B → B ≤ 2 * D → (D : ℝ) ^ 2 / 4 ≤ y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B * (16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))))
    (htypeII : ∀ {M₁ M₂ R₁ R₂ K₁ K₂ Q : ℕ} {y : ℝ} (α β : ℕ → ℝ),
      1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R₁ → R₁ ≤ R₂ →
      1 ≤ Q → Q ≤ R₂ - R₁ →
      ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y →
      ‖∑ m ∈ Finset.Ico M₁ M₂,
          ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
            ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
            2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
              (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))))
    {X S_max : ℕ} (hX : 2 ^ 192 ≤ X)
    (hS : (S_max : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (X : ℝ)) :
    |∑ k ∈ Finset.Icc 2 S_max,
      ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
      350000000 * (60000 : ℝ) ^ 6 * (X : ℝ) ^ (49 / 100 : ℝ) := by
  obtain ⟨hX2, h96, h32, h12, h41, h39⟩ := rpow_bounds_of_two_pow_192 hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set K₀ : ℕ := Nat.floor ((X : ℝ) ^ (47 / 96 : ℝ))
  set J : ℕ := Nat.floor ((X : ℝ) ^ (1 / 96 : ℝ))
  set V : ℕ := Nat.floor ((X : ℝ) ^ (1 / 12 : ℝ))
  set Q : ℕ := Nat.floor ((X : ℝ) ^ (1 / 32 : ℝ))
  have hJ_bd := floor_bounds_of_ge (by linarith : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 96 : ℝ))
  have hJ_ge2 : 2 ≤ J := by
    have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, h96]
    exact_mod_cast h1
  have hQ_bd := floor_bounds_of_ge (by linarith : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ))
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith only [hQ_bd.1, h32]
    exact_mod_cast this
  have hV_bd := floor_bounds_of_ge (by linarith : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ))
  have hV15 : 15 ≤ V := by
    have : (15 : ℝ) ≤ (V : ℝ) := by linarith only [hV_bd.1, h12]
    exact_mod_cast this
  have hX47_ge : (X : ℝ) ^ (1 / 12 : ℝ) * 4 ≤ (X : ℝ) ^ (47 / 96 : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 12 : ℝ) * 4 ≤ (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (39 / 96 : ℝ) :=
      mul_le_mul_of_nonneg_left h39 (Real.rpow_nonneg hX_pos.le _)
    have h2 : (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (39 / 96 : ℝ) = (X : ℝ) ^ (47 / 96 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    linarith only [h1, h2]
  have hK₀_bd := floor_bounds_of_ge (by linarith : (2 : ℝ) ≤ (X : ℝ) ^ (47 / 96 : ℝ))
  have hV_lt_K₀ : V < K₀ := by
    have h1 : (V : ℝ) + 1 ≤ (K₀ : ℝ) := by
      have : (X : ℝ) ^ (1 / 12 : ℝ) ≤ (X : ℝ) ^ (47 / 96 : ℝ) / 4 := by linarith only [hX47_ge]
      have hK_ge : (X : ℝ) ^ (47 / 96 : ℝ) / 2 ≥ 2 * (X : ℝ) ^ (1 / 12 : ℝ) := by linarith only [this]
      linarith only [hV_bd.2, hK₀_bd.1, hK_ge, h12]
    exact_mod_cast (by linarith : (V : ℝ) < (K₀ : ℝ))
  have hK₀_pos : 1 ≤ K₀ := by omega
  set S_lo : Finset ℕ := Finset.Icc 2 (min S_max K₀)
  set S_hi : Finset ℕ := Finset.Ioc K₀ S_max
  have hsplit_set : Finset.Icc 2 S_max = S_lo ∪ S_hi := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, S_lo, S_hi, Finset.mem_Ioc, le_min_iff]
    omega
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S_lo, S_hi, Finset.mem_Icc, Finset.mem_Ioc, le_min_iff] at hk1 hk2
    omega
  have hsum_split :
      (∑ k ∈ Finset.Icc 2 S_max,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)) =
      (∑ k ∈ S_lo,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)) +
      (∑ k ∈ S_hi,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)) := by
    rw [hsplit_set, Finset.sum_union hdisj]
  have hlo_bd :
      |∑ k ∈ S_lo, ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        6 * (X : ℝ) ^ (47 / 96 : ℝ) := by
    have h1 : |∑ k ∈ S_lo, ArithmeticFunction.vonMangoldt k *
          (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        ∑ k ∈ S_lo, ArithmeticFunction.vonMangoldt k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hfr_nn : 0 ≤ Int.fract ((X : ℝ) / (k : ℝ)) := Int.fract_nonneg _
      have hfr_lt : Int.fract ((X : ℝ) / (k : ℝ)) < 1 := Int.fract_lt_one _
      have habs : |Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg habs
    have hsub : S_lo ⊆ Finset.Icc 2 K₀ := by
      intro k hk
      simp only [S_lo, Finset.mem_Icc, le_min_iff] at hk ⊢
      exact ⟨hk.1, hk.2.2⟩
    have h2 : ∑ k ∈ S_lo, ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ Finset.Icc 2 K₀, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    have h3 := sum_vonMangoldt_Icc_two_le K₀
    linarith only [h1, h2, h3, hK₀_bd.2]
  have hsaw := abs_sum_mul_fract_sub_half_le_trig_sum S_hi ArithmeticFunction.vonMangoldt
    (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (fun k ↦ (X : ℝ) / (k : ℝ)) hJ_ge2
  have hmain_err :
      200 * ((∑ k ∈ S_hi, ArithmeticFunction.vonMangoldt k) / (J : ℝ)) ≤
        2700 * (X : ℝ) ^ (47 / 96 : ℝ) := by
    have hsub : S_hi ⊆ Finset.Icc 2 S_max := by
      intro k hk
      simp only [S_hi, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      omega
    have hsumΛ : ∑ k ∈ S_hi, ArithmeticFunction.vonMangoldt k ≤ 6 * (S_max : ℝ) := by
      calc ∑ k ∈ S_hi, ArithmeticFunction.vonMangoldt k
          ≤ ∑ k ∈ Finset.Icc 2 S_max, ArithmeticFunction.vonMangoldt k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ 6 * (S_max : ℝ) := sum_vonMangoldt_Icc_two_le S_max
    have hS_6 : ∑ k ∈ S_hi, ArithmeticFunction.vonMangoldt k ≤ (27 / 4 : ℝ) * Real.sqrt (X : ℝ) := by
      linarith only [hsumΛ, hS]
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    have hdiv : (∑ k ∈ S_hi, ArithmeticFunction.vonMangoldt k) / (J : ℝ) ≤
        ((27 / 4 : ℝ) * Real.sqrt (X : ℝ)) / ((X : ℝ) ^ (1 / 96 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hS_6 hJ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_bd.1)
    have hEq : ((27 / 4 : ℝ) * Real.sqrt (X : ℝ)) / ((X : ℝ) ^ (1 / 96 : ℝ) / 2) =
        (27 / 2 : ℝ) * (X : ℝ) ^ (47 / 96 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show ((27 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) /
          ((X : ℝ) ^ (1 / 96 : ℝ) / 2) =
          (27 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (1 / 96 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    linarith only [hdiv, hEq]
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have htrig_term : ∀ h ∈ Finset.Icc 1 (2 * J),
      ‖∑ k ∈ S_hi, (ArithmeticFunction.vonMangoldt k : ℂ) *
        Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
        72000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ) := by
    intro h hh
    have hh_mem := Finset.mem_Icc.mp hh
    set y : ℝ := (h : ℝ) * (X : ℝ)
    have hy_lo : (X : ℝ) ≤ y := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
      dsimp [y]
      nlinarith only [hh1, hX_pos]
    have hy_hi : y ≤ 2 * (X : ℝ) ^ (97 / 96 : ℝ) := by
      have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
      have h1 : (h : ℝ) * (X : ℝ) ≤ (2 * (X : ℝ) ^ (1 / 96 : ℝ)) * (X : ℝ) := by
        have : (h : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 96 : ℝ) := hh2.trans (by linarith only [hJ_bd.2])
        exact mul_le_mul_of_nonneg_right this hX_pos.le
      have h2 : (2 * (X : ℝ) ^ (1 / 96 : ℝ)) * (X : ℝ) = 2 * (X : ℝ) ^ (97 / 96 : ℝ) := by
        rw [mul_assoc, show (X : ℝ) ^ (1 / 96 : ℝ) * (X : ℝ) =
          (X : ℝ) ^ (1 / 96 : ℝ) * (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos]
        norm_num
      exact h1.trans h2.le
    have hv_sum :
        (∑ k ∈ S_hi, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))) =
          (∑ k ∈ S_hi,
            ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
              (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_hi,
            ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
              ((c₁ V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_hi,
            ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
              ((c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_gt : V < k := lt_trans hV_lt_K₀ (Finset.mem_Ioc.mp hk).1
      have hk_v := hvaughan (by omega : 1 ≤ V) hk_gt
      have hk_C : (ArithmeticFunction.vonMangoldt k : ℂ) =
          ((∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
            (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) -
          ((∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
            c₁ V mb.1 : ℝ) : ℂ) -
          ((∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
            c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) := by
        rw [hk_v]
        push_cast
        rfl
      rw [hk_C, show (h : ℝ) * ((X : ℝ) / (k : ℝ)) = y / (k : ℝ) by dsimp [y]; ring]
      simp_rw [sub_mul, Complex.ofReal_sum, Finset.sum_mul]
    rw [hv_sum]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    have hI1 := norm_sum_I_one_le htypeI hX2 hS hK₀_bd.1 hV_bd.2 (by omega) hK₀_pos hy_lo hy_hi
    have hI2 := norm_sum_I_two_le c₁ hc1 htypeI hX2 hS hK₀_bd.1 hV_bd.2 (by omega) hK₀_pos hy_lo hy_hi
    have hII := norm_sum_II_le c₂ hc2 htypeII hX2 h41 hV15 hV_bd.1 hV_bd.2 hK₀_bd.1
      hQ1 hQ_bd.1 hQ_bd.2 hS hy_lo hy_hi
    have hL1_2_le_5 : L1 ^ 2 ≤ L1 ^ 5 := pow_le_pow_right₀ hL1_ge1 (by omega)
    have hX47_nn : 0 ≤ (X : ℝ) ^ (47 / 96 : ℝ) := Real.rpow_nonneg hX_pos.le _
    have hI1' :
        ‖∑ k ∈ S_hi, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
          (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))‖ ≤ 4000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ) := by
      refine hI1.trans ?_
      change 4000 * L1 ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) ≤ 4000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ)
      gcongr
    have hI2' :
        ‖∑ k ∈ S_hi, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
          ((c₁ V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))‖ ≤
          4000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ) := by
      refine hI2.trans ?_
      change 4000 * L1 ^ 2 * (X : ℝ) ^ (47 / 96 : ℝ) ≤ 4000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ)
      gcongr
    linarith only [hI1', hI2', hII]
  have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
    have h1 := sum_inv_Icc_one_le (by omega : 1 ≤ 2 * J)
    have hJ_le_X : (2 * J : ℕ) ≤ 2 * X := by
      have hJ_le_rpow : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 96 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      have : J ≤ X := by exact_mod_cast hJ_le_rpow
      omega
    have h2 : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) (by exact_mod_cast hJ_le_X)
    have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) hX_pos.ne'
    have h1' : ∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log ((2 * J : ℕ) : ℝ) := h1
    linarith only [h1', h2, hlog2, Real.log_two_lt_d9, hL1_ge1]
  have htrig_sum :
      1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ k ∈ S_hi, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
        345600000 * L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ) := by
    have h1 :
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ k ∈ S_hi, (ArithmeticFunction.vonMangoldt k : ℂ) *
            Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * (72000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ)) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      exact mul_le_mul_of_nonneg_left (htrig_term h hh) (by positivity)
    rw [← Finset.sum_mul] at h1
    have h2 : (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (72000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ)) ≤
        (4 * L1) * (72000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ)) :=
      mul_le_mul_of_nonneg_right hharm (by positivity)
    linarith only [h1, h2, show (1200 : ℝ) * ((4 * L1) * (72000 * L1 ^ 5 * (X : ℝ) ^ (47 / 96 : ℝ))) =
      345600000 * L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ) by ring]
  have hL1_6_le : L1 ^ 6 ≤ (60000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 5000 : ℝ) := by
    have hlog := one_add_log_le_rpow hX1
    have h6 : L1 ^ 6 ≤ (60000 * (X : ℝ) ^ (1 / 30000 : ℝ)) ^ 6 := by
      change (1 + Real.log (X : ℝ)) ^ 6 ≤ _
      gcongr
    have hpow : (60000 * (X : ℝ) ^ (1 / 30000 : ℝ)) ^ 6 =
        (60000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 5000 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 30000 : ℝ)), ← Real.rpow_mul hX_pos.le]
      norm_num
    linarith only [h6, hpow]
  have htot_L1 :
      |∑ k ∈ Finset.Icc 2 S_max,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        350000000 * L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ) := by
    have htri_tot :
        |∑ k ∈ Finset.Icc 2 S_max,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        6 * (X : ℝ) ^ (47 / 96 : ℝ) +
          (2700 * (X : ℝ) ^ (47 / 96 : ℝ) + 345600000 * L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ)) := by
      rw [hsum_split]
      exact (abs_add_le _ _).trans (add_le_add hlo_bd (hsaw.trans (add_le_add hmain_err htrig_sum)))
    have hX47_nn : 0 ≤ (X : ℝ) ^ (47 / 96 : ℝ) := Real.rpow_nonneg hX_pos.le _
    have h1_le_L6 : 1 ≤ L1 ^ 6 := one_le_pow₀ hL1_ge1
    have hX_le_L6 : (X : ℝ) ^ (47 / 96 : ℝ) ≤ L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ) :=
      le_mul_of_one_le_left hX47_nn h1_le_L6
    have hL6_X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ) := mul_nonneg (by linarith) hX47_nn
    linarith only [htri_tot, hX_le_L6, hL6_X_nn]
  have hrpow_combine :
      350000000 * L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ) ≤
        350000000 * (60000 : ℝ) ^ 6 * (X : ℝ) ^ (49 / 100 : ℝ) := by
    have hX47_nn : 0 ≤ (X : ℝ) ^ (47 / 96 : ℝ) := Real.rpow_nonneg hX_pos.le _
    have h1 : 350000000 * L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ) ≤
        350000000 * ((60000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 5000 : ℝ)) * (X : ℝ) ^ (47 / 96 : ℝ) := by
      gcongr
    have h2 : (X : ℝ) ^ (1 / 5000 : ℝ) * (X : ℝ) ^ (47 / 96 : ℝ) =
        (X : ℝ) ^ (1 / 5000 + 47 / 96 : ℝ) := (Real.rpow_add hX_pos _ _).symm
    have h3 : (X : ℝ) ^ (1 / 5000 + 47 / 96 : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hprod : (X : ℝ) ^ (1 / 5000 : ℝ) * (X : ℝ) ^ (47 / 96 : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) :=
      h2.le.trans h3
    calc 350000000 * L1 ^ 6 * (X : ℝ) ^ (47 / 96 : ℝ)
        ≤ 350000000 * ((60000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 5000 : ℝ)) * (X : ℝ) ^ (47 / 96 : ℝ) := h1
      _ = 350000000 * (60000 : ℝ) ^ 6 * ((X : ℝ) ^ (1 / 5000 : ℝ) * (X : ℝ) ^ (47 / 96 : ℝ)) := by ring
      _ ≤ 350000000 * (60000 : ℝ) ^ 6 * (X : ℝ) ^ (49 / 100 : ℝ) := by gcongr
  exact htot_L1.trans hrpow_combine

/-- **T99.1 (Unconditional `O(p_n^{49/100})` Power-Saving Bound on `andricaVonMangoldtFracSum` from Vaughan + Bilinear Bounds)**:
Combines the finite Vaughan decomposition (`T97`, with pure `4 * M * (1 + log V)^3` `L^2` bound — note when `L ≥ 2 * M`,
`Ico M (2 * M)` has `0` multiples of `L`, and for `L < 2 * M`, `M / L + 1 ≤ 3 * M / L`!), weighted Jackson–Fejér (`T92.2`),
and Type-I/II hyperbolic exponential-sum bounds (`T98`) to prove `|andricaVonMangoldtFracSum n| ≤ C * p_n ^ (49 / 100)`. -/
theorem exists_abs_andricaVonMangoldtFracSum_le_rpow_forty_nine_hundredths_of_vaughan
    (c₁ c₂ : ℕ → ℕ → ℝ)
    (hvaughan : ∀ {V k : ℕ}, 1 ≤ V → V < k →
      ArithmeticFunction.vonMangoldt k =
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
          (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) -
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
          c₁ V mb.1) -
        (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
          c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2))
    (hc1 : ∀ V m : ℕ, |c₁ V m| ≤ Real.log (m : ℝ))
    (hc2 : ∀ {V M : ℕ}, 1 ≤ V → 1 ≤ M →
      ∑ m ∈ Finset.Ico M (2 * M), (c₂ V m) ^ 2 ≤
        4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3)
    (htypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      1 ≤ D → D ≤ B → B ≤ 2 * D → (D : ℝ) ^ 2 / 4 ≤ y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B * (16 * (y / (D : ℝ) ^ 2) + 400 * Real.sqrt (y / (D : ℝ))))
    (htypeII : ∀ {M₁ M₂ R₁ R₂ K₁ K₂ Q : ℕ} {y : ℝ} (α β : ℕ → ℝ),
      1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R₁ → R₁ ≤ R₂ →
      1 ≤ Q → Q ≤ R₂ - R₁ →
      ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / 4 ≤ y →
      ‖∑ m ∈ Finset.Ico M₁ M₂,
          ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
            ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
            2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
              (16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      |andricaVonMangoldtFracSum n| ≤ C * (nthPrime n : ℝ) ^ (49 / 100 : ℝ) := by
  set C₀ : ℝ := 350000000 * (60000 : ℝ) ^ 6
  refine ⟨3 * C₀, by positivity, fun n hp7 ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set D := Nat.sqrt U
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
  have hp_le_U : p ≤ U := by omega
  have hU_le_2p : U ≤ 2 * p := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := Nat.floor_le (by positivity)
    have hsqrt_le : 2 * Real.sqrt (p : ℝ) + 1 ≤ (p : ℝ) := by
      have hp7R : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]
        nlinarith only [hp7R]
      nlinarith only [hsq, Real.sqrt_nonneg (p : ℝ), hp7R]
    have hU_R : (U : ℝ) = (p : ℝ) + 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hU_eq
    have hU_2p_R : (U : ℝ) ≤ 2 * (p : ℝ) := by linarith only [hU_R, hfl, hsqrt_le]
    exact_mod_cast hU_2p_R
  have hfrac_eq : andricaVonMangoldtFracSum n =
      (∑ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
      (∑ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2)) := by
    unfold andricaVonMangoldtFracSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
    ring
  by_cases hp_big : 2 ^ 192 ≤ p
  · have hU_big : 2 ^ 192 ≤ U := hp_big.trans hp_le_U
    have hp64 : 64 ≤ p := le_trans (by decide : 64 ≤ 2 ^ 192) hp_big
    have hsqrt_ge8 : 8 ≤ Real.sqrt (p : ℝ) := by
      have : (8 : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hp64
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] using Real.sqrt_le_sqrt this
    have hU_le_sq : (U : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
      have hU_nat : U ≤ ⌊(Real.sqrt (p : ℝ) + 1) ^ 2⌋₊ := le_rfl
      exact (Nat.le_floor_iff (by positivity)).mp hU_nat
    have hD_le_p : (D : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (p : ℝ) := by
      have hD2 : (D : ℝ) ^ 2 ≤ (U : ℝ) := by exact_mod_cast Nat.sqrt_le' U
      have hD_sq : (D : ℝ) ^ 2 ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := hD2.trans hU_le_sq
      have hD_le1 : (D : ℝ) ≤ Real.sqrt (p : ℝ) + 1 :=
        (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hD_sq
      linarith only [hD_le1, hsqrt_ge8]
    have hD_le_U : (D : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (U : ℝ) :=
      hD_le_p.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast hp_le_U)) (by norm_num))
    have hbd_U := abs_sum_vonMangoldt_fract_le c₁ c₂ hvaughan hc1 hc2 htypeI htypeII hU_big hD_le_U
    have hbd_p := abs_sum_vonMangoldt_fract_le c₁ c₂ hvaughan hc1 hc2 htypeI htypeII hp_big hD_le_p
    have hU_rpow : (U : ℝ) ^ (49 / 100 : ℝ) ≤ 2 * (p : ℝ) ^ (49 / 100 : ℝ) := by
      calc (U : ℝ) ^ (49 / 100 : ℝ)
          ≤ (2 * (p : ℝ)) ^ (49 / 100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_2p) (by norm_num)
        _ = (2 : ℝ) ^ (49 / 100 : ℝ) * (p : ℝ) ^ (49 / 100 : ℝ) :=
            Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (49 / 100 : ℝ) := by
            have h2_le : (2 : ℝ) ^ (49 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h2_le
            exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hp_pos.le _)
    rw [hfrac_eq]
    calc |(∑ k ∈ Finset.Icc 2 D,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
          (∑ k ∈ Finset.Icc 2 D,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2))|
        ≤ |∑ k ∈ Finset.Icc 2 D,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)| +
          |∑ k ∈ Finset.Icc 2 D,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2)| := abs_sub _ _
      _ ≤ C₀ * (U : ℝ) ^ (49 / 100 : ℝ) + C₀ * (p : ℝ) ^ (49 / 100 : ℝ) := add_le_add hbd_U hbd_p
      _ ≤ C₀ * (2 * (p : ℝ) ^ (49 / 100 : ℝ)) + C₀ * (p : ℝ) ^ (49 / 100 : ℝ) := by
          have hC₀_nn : 0 ≤ C₀ := by positivity
          gcongr
      _ = 3 * C₀ * (p : ℝ) ^ (49 / 100 : ℝ) := by ring
  · have hp_lt : p < 2 ^ 192 := lt_of_not_ge hp_big
    have hD_le_2sqrt : (D : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hD2 : (D : ℝ) ^ 2 ≤ (U : ℝ) := by exact_mod_cast Nat.sqrt_le' U
      have hU2p : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
      have hsq2 : (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]
        linarith only [hD2, hU2p]
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq2
    have hsmall : |andricaVonMangoldtFracSum n| ≤ 12 * Real.sqrt (p : ℝ) := by
      have h1 : |andricaVonMangoldtFracSum n| ≤ ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k := by
        unfold andricaVonMangoldtFracSum
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hUm : ((U % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.mod_lt U (by omega : 0 < k)
        have hpm : ((p % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.mod_lt p (by omega : 0 < k)
        have hdiv_le : |(((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hdiv_le
      have h2 := sum_vonMangoldt_Icc_two_le D
      linarith only [h1, h2, hD_le_2sqrt]
    have hp100 : (p : ℝ) ^ (1 / 100 : ℝ) ≤ 4 := by
      have h1 : (p : ℝ) ≤ (2 : ℝ) ^ 200 := by
        have hp_le : p ≤ 2 ^ 200 := hp_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast hp_le
      have h2 : (p : ℝ) ^ (1 / 100 : ℝ) ≤ ((2 : ℝ) ^ 200) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow hp_pos.le h1 (by norm_num)
      have h3 : ((2 : ℝ) ^ 200) ^ (1 / 100 : ℝ) = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith only [h2, h3]
    have hsqrt_eq : Real.sqrt (p : ℝ) = (p : ℝ) ^ (1 / 100 : ℝ) * (p : ℝ) ^ (49 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
      norm_num
    have h48 : 12 * Real.sqrt (p : ℝ) ≤ 48 * (p : ℝ) ^ (49 / 100 : ℝ) := by
      rw [hsqrt_eq]
      have hp49_nn : 0 ≤ (p : ℝ) ^ (49 / 100 : ℝ) := Real.rpow_nonneg hp_pos.le _
      have := mul_le_mul_of_nonneg_right hp100 hp49_nn
      linarith only [this]
    have h48_le : (48 : ℝ) ≤ 3 * C₀ := by
      dsimp [C₀]; norm_num
    have hp49_nn : 0 ≤ (p : ℝ) ^ (49 / 100 : ℝ) := Real.rpow_nonneg hp_pos.le _
    exact hsmall.trans (h48.trans (mul_le_mul_of_nonneg_right h48_le hp49_nn))

/-- **T99.2 (100%-GRH-Free Single-Inequality Endgame Gateway 3P — `(19 / 20) * H` Centered Cofactor Gateway)**:
Given `|andricaVonMangoldtFracSum n| ≤ C * p_n ^ (49 / 100)`, eliminates the `andricaVonMangoldtFracSum`
hypothesis from `Gateway 3P` (`T91.3`) completely AND sharpens the centered cofactor threshold from
`(9 / 10) * H = 0.90 H` to `(19 / 20) * H = 0.95 H`! -/
private lemma psi_sub_psi_le_three_log_sq_of_not_andricaAt_t99 {n : ℕ} (hnot : ¬ AndricaAt n) :
    Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ) ≤
      3 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hp_le_U1 : p ≤ U - 1 := by omega
  have hU1_le_U : U - 1 ≤ U := Nat.sub_le U 1
  have hU_ge3 : 3 ≤ U := by omega
  have hno_primes_U : Chebyshev.theta (U : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hnot_lt : ¬ Chebyshev.theta (p : ℝ) <
        Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      fun hlt ↦ hnot ((andricaAt_iff_theta_lt_sq n).mpr hlt)
    have hfloor : Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) = Chebyshev.theta (U : ℝ) := by
      rw [Chebyshev.theta_eq_theta_coe_floor]
      rfl
    have hle1 : Chebyshev.theta (U : ℝ) ≤ Chebyshev.theta (p : ℝ) := by
      rw [← hfloor]
      exact not_lt.mp hnot_lt
    have hle2 : Chebyshev.theta (p : ℝ) ≤ Chebyshev.theta (U : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast (by omega : p ≤ U))
    linarith
  have hno_primes_U1 : Chebyshev.theta ((U - 1 : ℕ) : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hle1 : Chebyshev.theta ((U - 1 : ℕ) : ℝ) ≤ Chebyshev.theta (U : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hU1_le_U)
    have hle2 : Chebyshev.theta (p : ℝ) ≤ Chebyshev.theta ((U - 1 : ℕ) : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hp_le_U1)
    linarith
  have hgap : ((U - 1 : ℕ) : ℝ) - (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hU1_sub : ((U - 1 : ℕ) : ℝ) - (p : ℝ) = (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      have hnat : U - 1 = p + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := by
        have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
        omega
      have hreal : ((U - 1 : ℕ) : ℝ) = (p : ℝ) + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hU1_sub]
    exact Nat.floor_le (by positivity)
  have hpsi_U1 :
      Chebyshev.psi ((U - 1 : ℕ) : ℝ) - Chebyshev.psi (p : ℝ) ≤
        2 * (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 :=
    (psi_sub_psi_le_two_log_sq_of_primeFree
      (by exact_mod_cast hp2) (by exact_mod_cast hp_le_U1) hgap hno_primes_U1).2
  have hlog_U1_le : Real.log ((U - 1 : ℕ) : ℝ) ≤ Real.log (U : ℝ) := by
    have hU1_pos : (0 : ℝ) < ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U - 1)
    exact Real.log_le_log hU1_pos (by exact_mod_cast hU1_le_U)
  have hlog_U1_nn : 0 ≤ Real.log ((U - 1 : ℕ) : ℝ) := by
    have hU1_ge1 : (1 : ℝ) ≤ ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ U - 1)
    exact Real.log_nonneg hU1_ge1
  have hlog_sq_mono : (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (U : ℝ)) ^ 2 := by
    gcongr
  have hpsi_step :
      Chebyshev.psi (U : ℝ) - Chebyshev.psi ((U - 1 : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt U := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
    have hsub : Finset.Ioc 0 (U - 1) ⊆ Finset.Ioc 0 U := Finset.Ioc_subset_Ioc_right hU1_le_U
    have hsdiff : Finset.Ioc 0 U \ Finset.Ioc 0 (U - 1) = {U} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
      omega
    have hsum := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
    rw [hsdiff, Finset.sum_singleton] at hsum
    linarith
  have hΛ_le : ArithmeticFunction.vonMangoldt U ≤ Real.log (U : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have h1_le_logU : 1 ≤ Real.log (U : ℝ) := by
    have he_le_3 : Real.exp 1 ≤ (3 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have he_le_U : Real.exp 1 ≤ (U : ℝ) := le_trans he_le_3 (by exact_mod_cast hU_ge3)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (U : ℝ) := Real.log_le_log (Real.exp_pos 1) he_le_U
  have hlogU_le_sq : Real.log (U : ℝ) ≤ (Real.log (U : ℝ)) ^ 2 := by
    nlinarith
  linarith

/-- **T99.2 (100%-GRH-Free Single-Inequality Endgame Gateway 3P — `(19 / 20) * H` Centered Cofactor Gateway)**:
Given `|andricaVonMangoldtFracSum n| ≤ C * p_n ^ (49 / 100)`, eliminates the `andricaVonMangoldtFracSum`
hypothesis from `Gateway 3P` (`T91.3`) completely AND sharpens the centered cofactor threshold from
`(9 / 10) * H = 0.90 H` to `(19 / 20) * H = 0.95 H`! -/
theorem exists_unconditional_single_centered_cofactor_gateway_of_frac_rpow
    (hfrac : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      |andricaVonMangoldtFracSum n| ≤ C * (nthPrime n : ℝ) ^ (49 / 100 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨C_F, hCF_pos, hCF⟩ := hfrac
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (1 / 400 : ℝ) (by norm_num)
  obtain ⟨D₁, hD₁⟩ := hmert_tend
  set D₀ : ℕ := max D₁ 400
  have hMert_uncond : ∀ D : ℕ, D₀ ≤ D →
      (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        2 * Real.log (D : ℝ) - 1 + 1 / 200 := by
    intro D hD
    have hD_ge_D1 : D₁ ≤ D := le_trans (le_max_left _ _) hD
    have hD_ge_400 : 400 ≤ D := le_trans (le_max_right _ _) hD
    have hD_ge1 : 1 ≤ D := by omega
    have h1 := hD₁ D hD_ge_D1
    rw [Real.dist_eq] at h1
    have h1' := (abs_lt.mp h1).2
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD_ge1
    have h2' := (abs_le.mp h2).2
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h400_le : (400 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_400
    have hinv_le : 1 / (D : ℝ) ≤ 1 / 400 := by
      rw [one_div_le_one_div hD_pos (by norm_num)]
      exact h400_le
    have hIcc_split : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 D := by simp
    have hharm : (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ)) =
        1 + ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) := by
      rw [hIcc_split, Finset.sum_insert hnot]
      norm_num
    linarith
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  set P₀ : ℝ := max 100000 (max ((38400 : ℝ) ^ 4) (max ((2 * (D₀ : ℝ)) ^ 2) ((50 * C_F) ^ 100)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hp_atTop.eventually_ge_atTop P₀)
  refine ⟨N₀, fun n hn hcentered ↦ ?_⟩
  by_contra hnot
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set D := Nat.sqrt U
  have hp_ge_P₀ : P₀ ≤ (p : ℝ) := hN₀ n hn
  have hp_ge_100k : (100000 : ℝ) ≤ (p : ℝ) := (le_max_left _ _).trans hp_ge_P₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_p_ge316 : 316 ≤ Real.sqrt (p : ℝ) := by
    have : (316 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316)] using Real.sqrt_le_sqrt this
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hU_le_sq : (U : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    have hU_le_nat : U ≤ ⌊(Real.sqrt (p : ℝ) + 1) ^ 2⌋₊ := le_rfl
    exact (Nat.le_floor_iff (by positivity)).mp hU_le_nat
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
    have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 = (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt hp_pos.le]
      ring
    nlinarith only [hU_le_sq, hsq, hsqrt_p_ge316, Real.sq_sqrt hp_pos.le]
  have hp_le_U : (p : ℝ) ≤ (U : ℝ) := by
    have : p ≤ U := by rw [hU_eq]; omega
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hD_ge_D₀ : D₀ ≤ D := by
    have hp_ge_2D₀ : (2 * (D₀ : ℝ)) ^ 2 ≤ (p : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp_ge_P₀))
    have hsqrt_ge : 2 * (D₀ : ℝ) ≤ Real.sqrt (p : ℝ) := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (D₀ : ℝ))] using Real.sqrt_le_sqrt hp_ge_2D₀
    have h1 : p ≤ U := by rw [hU_eq]; omega
    have h2 : U < (D + 1) ^ 2 := Nat.lt_succ_sqrt' U
    have h3 : (p : ℝ) < ((D : ℝ) + 1) ^ 2 := by exact_mod_cast (lt_of_le_of_lt h1 h2)
    have h4 : Real.sqrt (p : ℝ) < (D : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).mpr h3
    have hD_real : (D₀ : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast hD_real
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 400 ≤ D := le_trans (le_max_right _ _) hD_ge_D₀
    exact_mod_cast (by omega : 0 < D)
  have h2logD_le_logU : 2 * Real.log (D : ℝ) ≤ Real.log (U : ℝ) := by
    have hD2 : (D : ℝ) ^ 2 ≤ (U : ℝ) := by exact_mod_cast Nat.sqrt_le' U
    have h1 : Real.log ((D : ℝ) ^ 2) ≤ Real.log (U : ℝ) := Real.log_le_log (sq_pos_of_pos hD_pos) hD2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log (p : ℝ) + 2 / Real.sqrt (p : ℝ) := by
    have h1 : Real.log (U : ℝ) ≤ Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      Real.log_le_log hU_pos hU_le_sq
    have h2 : Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) = 2 * Real.log (Real.sqrt (p : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    have h3 : Real.sqrt (p : ℝ) + 1 = Real.sqrt (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ)) := by
      field_simp [hsqrt_p_pos.ne']
    have h4 : Real.log (Real.sqrt (p : ℝ) + 1) =
        Real.log (Real.sqrt (p : ℝ)) + Real.log (1 + 1 / Real.sqrt (p : ℝ)) := by
      rw [h3, Real.log_mul hsqrt_p_pos.ne' (by positivity)]
    have h5 : Real.log (1 + 1 / Real.sqrt (p : ℝ)) ≤ 1 / Real.sqrt (p : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Real.sqrt (p : ℝ))
      linarith
    have h6 : 2 * Real.log (Real.sqrt (p : ℝ)) = Real.log (p : ℝ) := by
      rw [Real.log_sqrt hp_pos.le]; ring
    have h2div : 2 * (1 / Real.sqrt (p : ℝ)) = 2 / Real.sqrt (p : ℝ) := by ring
    linarith only [h1, h2, h4, h5, h6, h2div]
  have hH_log_diff : (H : ℝ) * (2 * Real.log (D : ℝ) - Real.log (p : ℝ)) ≤ 5 := by
    have hdiff : 2 * Real.log (D : ℝ) - Real.log (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) := by linarith
    calc (H : ℝ) * (2 * Real.log (D : ℝ) - Real.log (p : ℝ))
        ≤ (H : ℝ) * (2 / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hdiff hH_pos.le
      _ ≤ (2 * Real.sqrt (p : ℝ) + 1) * (2 / Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hH_bounds.2 (by positivity)
      _ = 4 + 2 / Real.sqrt (p : ℝ) := by field_simp [hsqrt_p_pos.ne']; ring
      _ ≤ 5 := by
          have : 2 / Real.sqrt (p : ℝ) ≤ 1 := by
            rw [div_le_one hsqrt_p_pos]; linarith
          linarith
  have hlog_sq_le_64_rpow : ∀ y : ℝ, 1 ≤ y → (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    intro y hy1
    have hy_pos : 0 < y := by linarith
    have hy8_pos : 0 < y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hy_pos _
    have h1 : Real.log y = 8 * Real.log (y ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hy_pos]; ring
    have h2 : Real.log (y ^ (1 / 8 : ℝ)) ≤ y ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hy8_pos
    have h3 : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    calc (Real.log y) ^ 2 ≤ (8 * y ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
      _ = 64 * (y ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 64 * y ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
          norm_num
  have hp14_ge : (38400 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (38400 : ℝ) ^ 4 ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge_P₀
    have h2 : ((38400 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((38400 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 38400 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hpiece1 : 3 * (Real.log (U : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) * (H : ℝ) := by
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
    have hU_14 : (U : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      calc (U : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (p : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hU_pos.le hU_le_2p (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 hp14_pos.le
    have hlogU_sq := hlog_sq_le_64_rpow (U : ℝ) (by linarith)
    have hp12_eq : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    calc 3 * (Real.log (U : ℝ)) ^ 2 ≤ 3 * (64 * (U : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ ≤ 3 * (64 * (2 * (p : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = 384 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
          have : 384 ≤ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith
          calc 384 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right this hp14_pos.le
            _ = _ := by ring
      _ = (1 / 100 : ℝ) * Real.sqrt (p : ℝ) := by rw [mul_assoc, hp12_eq]
      _ ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hpiece4 : (5 : ℝ) ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hfrac_bound : -(1 / 100 : ℝ) * (H : ℝ) ≤ andricaVonMangoldtFracSum n := by
    have hp7 : 7 ≤ p := by
      have : (7 : ℝ) ≤ (p : ℝ) := by linarith
      exact_mod_cast this
    have hCF_le := hCF n hp7
    have hp_ge_cf : (50 * C_F) ^ 100 ≤ (p : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp_ge_P₀))
    have h100 : 50 * C_F ≤ (p : ℝ) ^ (1 / 100 : ℝ) := by
      have h1 : ((50 * C_F) ^ 100) ^ (1 / 100 : ℝ) ≤ (p : ℝ) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_ge_cf (by norm_num)
      have h2 : ((50 * C_F) ^ 100) ^ (1 / 100 : ℝ) = 50 * C_F := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hp49_nn : 0 ≤ (p : ℝ) ^ (49 / 100 : ℝ) := Real.rpow_nonneg hp_pos.le _
    have hmul : 50 * C_F * (p : ℝ) ^ (49 / 100 : ℝ) ≤
        (p : ℝ) ^ (1 / 100 : ℝ) * (p : ℝ) ^ (49 / 100 : ℝ) :=
      mul_le_mul_of_nonneg_right h100 hp49_nn
    have hp_half : (p : ℝ) ^ (1 / 100 : ℝ) * (p : ℝ) ^ (49 / 100 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, show (1 / 100 : ℝ) + (49 / 100 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    have hCF_sqrt : C_F * (p : ℝ) ^ (49 / 100 : ℝ) ≤ (1 / 100 : ℝ) * (H : ℝ) := by
      linarith [hH_bounds.1]
    linarith [(abs_le.mp hCF_le).1]
  have hMert_upper := hMert_uncond D hD_ge_D₀
  have hcof_split :
      (∑ d ∈ Finset.Icc 2 D,
          (Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) =
        (∑ d ∈ Finset.Icc 2 D,
          ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
              Chebyshev.psi ((max D (p / d) : ℕ) : ℝ)) -
            (H : ℝ) / (d : ℝ))) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) := by
    have hid :
        ∑ d ∈ Finset.Icc 2 D,
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max D (p / d) : ℕ) : ℝ)) -
              (H : ℝ) / (d : ℝ)) =
          (∑ d ∈ Finset.Icc 2 D,
              (Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) -
            (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith
  have hcard : (counterexampleInterval n).card = H := by
    rw [card_counterexampleInterval]
    unfold H andricaSpan
    omega
  have hH_nat_pos : 0 < H := by
    unfold H andricaSpan
    omega
  have hne : (counterexampleInterval n).Nonempty := Finset.card_pos.mp (hcard ▸ hH_nat_pos)
  have hsum_gt : (H : ℝ) * Real.log (p : ℝ) <
      ∑ m ∈ counterexampleInterval n, Real.log (m : ℝ) := by
    have hconst : (H : ℝ) * Real.log (p : ℝ) =
        ∑ _m ∈ counterexampleInterval n, Real.log (p : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hne fun m hm ↦ ?_
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    exact Real.log_lt_log hp_pos (by exact_mod_cast hm.1)
  have hpsi_jump : Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) ≤ 3 * (Real.log (U : ℝ)) ^ 2 :=
    psi_sub_psi_le_three_log_sq_of_not_andricaAt_t99 hnot
  have hid := counterexample_dirichlet_hyperbola_exact_frac_psi n
  dsimp only at hid
  have hcomb_mert :
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        (H : ℝ) * (2 * Real.log (D : ℝ)) - (H : ℝ) +
          (1 / 200 : ℝ) * (H : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hMert_upper hH_pos.le
    linarith
  have hcomb_log : (H : ℝ) * (2 * Real.log (D : ℝ)) ≤ (H : ℝ) * Real.log (p : ℝ) + 5 := by
    linarith [hH_log_diff]
  linarith [hsum_gt, hid, hpsi_jump, hcof_split, hcentered, hcomb_mert, hcomb_log,
    hfrac_bound, hpiece1, hpiece4]

/-- **T99.3 (Unconditional `O(p_n^{49/100})` Power-Saving Bound on `andricaVonMangoldtFracSum`)**:
Eliminates all helper hypotheses via `VaughanIdentityAndL2` (`T97`) and `BilinearHyperbolicExpSum` (`T98`),
proving unconditionally that `|andricaVonMangoldtFracSum n| ≤ C * p_n ^ (49 / 100)` (`= o(andricaSpan n)`). -/
theorem exists_abs_andricaVonMangoldtFracSum_le_rpow_forty_nine_hundredths :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 7 ≤ nthPrime n →
      |andricaVonMangoldtFracSum n| ≤ C * (nthPrime n : ℝ) ^ (49 / 100 : ℝ) :=
  exists_abs_andricaVonMangoldtFracSum_le_rpow_forty_nine_hundredths_of_vaughan
    vaughanTypeICoeff vaughanTypeIICoeff
    (fun hV hk ↦ vaughan_vonMangoldt_eq hV hk)
    abs_vaughanTypeICoeff_le
    (fun hV hM ↦ sum_sq_vaughanTypeIICoeff_Ico_le_pure hV hM)
    (fun w hD hDB hB2 hy hwn hwB hwm ↦ norm_sum_typeI_hyperbolic_le w hD hDB hB2 hy hwn hwB hwm)
    (fun α β hM1 hM hM2 hR1 hR hQ1 hQR hy ↦
      norm_sum_typeII_hyperbolic_sq_le α β hM1 hM hM2 hR1 hR hQ1 hQR hy)

/-- **T99.4 (100%-GRH-Free Single-Inequality Endgame Gateway 3P — `(19 / 20) * H` Centered Cofactor Gateway)**:
Unconditionally drops `andricaVonMangoldtFracSum` AND `RiemannHypothesis` / `grh-lean` from `Gateway 3P`:
there exists `N₀ : ℕ` such that for all `n ≥ N₀`, if the centered cofactor sum is at most `(19 / 20) * H`,
then `AndricaAt n` holds! -/
theorem exists_unconditional_single_centered_cofactor_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unconditional_single_centered_cofactor_gateway_of_frac_rpow
    exists_abs_andricaVonMangoldtFracSum_le_rpow_forty_nine_hundredths

end Andrica
