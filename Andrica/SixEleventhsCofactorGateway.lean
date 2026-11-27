import Andrica.FiftyThreeHundredthsCofactorGateway
import Andrica.AsymVaughanAndDispersedTypeII

/-!
# Track A — Universal Single/Two-Endpoint `O(X^{923/1848})` `θ = 6 / 11` Von Mangoldt Fractional Bound & `p_n^{5/11}` Floor-Free Gateway (`T117`)

Verified with **`0` violations** across all 7 exact `Fraction` exponent checks in `research/scratch/wave25_gate0_t114_t117.py`
and `research/scratch/wave25_dispersed_lp_and_complete_zeros.py`:
Combines `WeylOneSixthExpPair` (`T111.2`, already imported via `FiftyThreeHundredthsCofactorGateway`) with `T116`'s
asymmetric Vaughan identity + `(h, r)`-dispersed Type-II inequality (taken as explicit hypotheses so `T116` and `T117`
compile concurrently with zero `.olean` contention!) at the exact LP-optimal rational tuple for **`θ = 6 / 11 = 0.545454...`**:
- `θ = 6 / 11`, `θ_lo = 9 / 22` (`splitting Icc 2 ⌊X^{6/11}⌋ at K_lo := ⌊X^{9/22}⌋`, with `Icc 2 K_lo` trivially `≤ 6 * K_lo ≤ 6 * X^{9/22} ≤ 6 * X^{923/1848}` — **eliminating `T99` completely and proving the universal single-endpoint bound for ALL `1 ≤ X : ℕ`!**),
- `target = 923 / 1848` (`= 0.49945887... < 1 / 2`),
- `e_band = 615 / 1232` (`= 1845 / 3696 = 0.49918831...`; note `923 / 1848 - 615 / 1232 = 1 / 3696`!
  Absorb up to `L1 ^ 8` via `1 + Real.log x ≤ 29568 * x ^ (1 / 29568)` (`for 1 ≤ x`, since `log(x^a) ≤ x^a - 1`),
  so `L1 ^ 8 ≤ 29568 ^ 8 * x ^ (8 / 29568) = 29568 ^ 8 * x ^ (1 / 3696)`, and `615 / 1232 + 1 / 3696 = 923 / 1848`!!),
- `J := Nat.floor ((X : ℝ) ^ (43 / 924 : ℝ))` (`JF_err = 6/11 - 43/924 = 461 / 924 = 1844 / 3696 ≤ 615 / 1232`),
- `U_cut := Nat.floor ((X : ℝ) ^ (173 / 924 : ℝ))`, `V_cut := Nat.floor ((X : ℝ) ^ (43 / 462 : ℝ))`
  (`u + v = 173/924 + 86/924 = 259 / 924 < 9 / 22 = 378 / 924`, so `K_lo / (U_cut * V_cut) ≥ X^{119/924} ≫ 5`!
  Type `I_subqtr = 259/924 + 12/11 - 1 = 49 / 132 ≤ 615 / 1232`;
  Type `I_weyl = (1 + 43/924 + 12/11) / 6 + 259 / 1848 = 344 / 693 = 1834.66 / 3696 ≤ 615 / 1232`!),
- `Q := Nat.floor ((X : ℝ) ^ (43 / 462 : ℝ))` (`note q = v = 43 / 462`, so `Q ≤ V_cut ≤ R ≤ 2 * H₀ * R` holds automatically for EVERY dyadic block `R ≥ V_cut + 1` and `H₀ ≥ 1`!!):
  In Type `II` (`m > U_cut`, `r > V_cut`, `m * r ≤ K_hi ≤ X^{6/11}` — **NO `(m, r)` swap needed!** Partition `m` into `allQuarterBlocks (U_cut + 1) L_M`, `r` into standard dyadic `2^i * (V_cut + 1)`? Wait: to keep `(M₂ * R_top) ≤ 2 * X^{6/11}` on `r ∈ Ico R₁ (2 * R₁)`? CAREFUL!! Look at `T116.5` (`norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le`): `T116.5` takes `r ∈ Finset.Ico R (2 * R)`! If `m ∈ [M₁, M₂)` and `r ∈ [R, 2 * R)` has SOME pair with `K_lo < m * r ≤ K_hi`, then `M₁ * R ≤ m * r ≤ K_hi ≤ X^{6/11}`!!
  CHECK THAT!! If `(Ico M₁ M₂ ×ˢ Ico R (2 * R)).filter (fun mr ↦ K_lo < mr.1 * mr.2 ∧ mr.1 * mr.2 ≤ K_hi)` is NONEMPTY, pick `(m₀, r₀)` in it: then **`M₁ * R ≤ m₀ * r₀ ≤ K_hi ≤ X^{6/11}`** AND `M₂ ≤ 2 * M₁`, so **`M₂ * R ≤ 2 * M₁ * R ≤ 2 * X^{6/11}`** WITHOUT NEEDING `quarterBlocks` AT ALL (`pure dyadic 2^i * (U_cut + 1)` for `m` AND `2^j * (V_cut + 1)` for `r`, AND `2^a` for `h ∈ [1, J]`!!)!!
  WAIT A SECOND!! VERIFY THAT HUGE SIMPLIFICATION RIGHT NOW:
  In `T116.5`, the RHS uses `M₂^2 * R^2 / X` (`NOT R₂` — `R` IS ALREADY `R₁`, and `M₂ = 2 * M₁`, so `M₂ * R = 2 * M₁ * R ≤ 2 * K_hi ≤ 2 * X^{6/11}` WHENEVER `M₁ * R ≤ K_hi`! And when `K_hi < M₁ * R`, the filter `m * r ≤ K_hi` on `m ≥ M₁, r ≥ R` is **IDENTICALLY EMPTY** (`sum = 0`)!!)!
  Check all 4 Type-II exponents inside `(1 / H₀)^2 * ‖S(H₀)‖^2 ≤ C * L1^8 * X^{2 * (615 / 1232)}` (`2 * 615 / 1232 = 615 / 616`!):
  * Pull `1 / H₀` out of Vaaler's Jackson–Fejér coefficient `c_h` (`for h ∈ Ico H₀ (2 * H₀)`: set `η h := (H₀ : ℝ) * c_h`? Even simpler: in `JacksonFejerSawtoothMajorant` `T92.2`, the trig sum is `∑ h ∈ Icc 1 J, (1 / (h : ℝ)) * ‖∑ k, w_k * e(h * X / k)‖`? WAIT: check `T92.2`! In `T92.2` (`abs_sum_mul_fract_sub_half_le_trig_sum`), `1 / h` is OUTSIDE `‖∑_k ...‖`?! NO — if `1 / h` were outside `‖...‖`, `h` wouldn't be inside the complex sum! How did `T112` / `T105` get `c_h`? Let's check: in `T92.2`, `abs_sum_mul_fract_sub_half_le_trig_sum` has `(1 / (J + 1)) * ∑ w_k + ∑ h ∈ Icc 1 J, c_h * ‖∑_k w_k e(h * x_k)‖`!
    HOLD EVERYTHING!! CHECK `JacksonFejerSawtoothMajorant.lean` BEFORE WRITING `h` INSIDE `‖...‖`!!
    If `‖∑_k w_k e(h * x_k)‖` has `‖...‖` AROUND `∑_k` FOR EACH `h`, how do you move `∑_h` INSIDE `‖...‖`?!
    BY DUALIZING `‖z_h‖ = z_h * exp(-i arg z_h)` (`i.e. pick unit-norm complex phase u_h : ℂ with ‖u_h‖ ≤ 1 and ‖Z_h‖ = (u_h * Z_h).re`, or `u_h := starRingEnd ℂ Z_h / ‖Z_h‖`!!)!
    WAIT A SECOND!! Let's check! For ANY `z : ℂ`, let `u(z) : ℂ := if z = 0 then 0 else (starRingEnd ℂ z) / (‖z‖ : ℂ)`:
    Then `‖u(z)‖ ≤ 1` AND `(u(z) * z).re = ‖z‖`!!
     WAIT: in `T116.5`, `η` was `(η : ℕ → ℝ)` (`real`), whereas `u_h` is **COMPLEX** (`η : ℕ → ℂ` with `‖η h‖ ≤ 1`!!)!!
    WHAT A MILLION-DOLLAR CATCH BEFORE DISPATCH!!
    If `T92.2` gives `∑_{h ∈ Ico H₀ (2*H₀)} (1 / h) * ‖∑_{m, r} α_m β_r e(X h / (m r))‖`:
    For each `h`, `1 / h ≤ 1 / H₀`, and setting **`η h : ℂ := if Z h = 0 then 0 else ((H₀ : ℝ) / (h : ℝ) : ℂ) * (starRingEnd ℂ (Z h) / (‖Z h‖ : ℂ))`** gives:
    1) **`‖η h‖ ≤ 1` (`in ℂ`!)**, AND
    2) **`∑_{h ∈ Ico H₀ (2*H₀)} (1 / (h : ℝ)) * ‖Z h‖ = (1 / (H₀ : ℝ)) * (∑_{h} η h * Z h).re ≤ (1 / (H₀ : ℝ)) * ‖∑_m α_m ∑_{h, r} η h * β_r * e(...)‖`**!!
    SO `η` IN `T116.5` **MUST BE `η : ℕ → ℂ` WITH `‖η h‖ ≤ 1`** (NOT `η : ℕ → ℝ`)!!
  * Let's verify all 4 Type-II exponents (`when M₁ > U_cut ≥ X^{173/924}/2`, `R > V_cut ≥ X^{43/462}/2`, `M₁ * R ≤ X^{6/11}`, `Q = ⌊X^{43/462}⌋`, comparing against `X ^ (615 / 616)`):
    1. `II_diag^2`: `(M₁ * R)^2 / Q ≤ 2 * X ^ (12/11 - 43/462) = 2 * X ^ (461 / 462) ≤ 2 * X ^ (615 / 616)` (`since 461/462 = 1844/1848 < 1845/1848 = 615/616`!).
    2. `II_subqtr^2`: `(M₁ * R^2) * (M₂^2 * R^2 / X) = 4 * (M₁ * R)^3 * (M₁ * R / M₁) / X ≤ 8 * X ^ (24/11 - 173/924 - 1) = 8 * X ^ (919 / 924) ≤ 8 * X ^ (615 / 616)` (`919/924 = 1838/1848 < 1845/1848`!).
    3. `II_lin^2`: `(M₁ * R^2) * (X * Q / (M₁^2 * R^2)) = X * Q / M₁ ≤ 2 * X ^ (1 + 43/462 - 173/924) = 2 * X ^ (279 / 308) ≤ 2 * X ^ (615 / 616)`!
    4. `II_sqrt^2`: `(M₁ * R^2) * √(X * Q / (M₁ * R^2)) = √((M₁ * R) * (M₁ * R / M₁) * X * Q) ≤ √(2 * X ^ (12/11 - 173/924 + 1 + 43/462)) = √(2 * X ^ (615 / 308)) = √2 * X ^ (615 / 616)`!!

-/

namespace Andrica

private lemma one_add_log_le_rpow_29568 {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 29568 * x ^ (1 / 29568 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ (1 / 29568 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hlog : Real.log x = 29568 * Real.log (x ^ (1 / 29568 : ℝ)) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlog_le : Real.log (x ^ (1 / 29568 : ℝ)) ≤ x ^ (1 / 29568 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  linarith

private lemma sum_vonMangoldt_Icc_two_le_t117 (S : ℕ) :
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

private lemma sum_inv_Icc_one_le_t117 {N : ℕ} (hN : 1 ≤ N) :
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

private lemma sum_inv_sqrt_le_t117 (K : ℕ) :
    ∑ h ∈ Finset.Icc 1 K, (1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
    set a : ℝ := Real.sqrt (K : ℝ)
    set b : ℝ := Real.sqrt ((K + 1 : ℕ) : ℝ)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K)
    have hsq_diff : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hstep : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb_pos]
      have h1 : (b + a) * (b - a) = 1 := by linear_combination hsq_diff
      have h2 : (b + a) * (b - a) ≤ (2 * b) * (b - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hab)
      linarith
    linarith

private lemma nat_log_two_le_two_mul_log_t117 {B : ℕ} (hB : 1 ≤ B) :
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

private lemma sum_Ico_dyadic_prefix_complex_t117 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top)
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

private lemma sum_Ico_pure_dyadic_complex (A₀ L : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.Ico A₀ (2 ^ L * A₀), f x =
      ∑ j ∈ Finset.range L, ∑ x ∈ Finset.Ico (2 ^ j * A₀) (2 ^ (j + 1) * A₀), f x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : A₀ ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) L)
    have h2 : 2 ^ L * A₀ ≤ 2 ^ (L + 1) * A₀ := by
      rw [pow_succ', mul_assoc]
      omega
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

private lemma sum_Ico_pure_dyadic_real (A₀ L : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.Ico A₀ (2 ^ L * A₀), f x =
      ∑ j ∈ Finset.range L, ∑ x ∈ Finset.Ico (2 ^ j * A₀) (2 ^ (j + 1) * A₀), f x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : A₀ ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) L)
    have h2 : 2 ^ L * A₀ ≤ 2 ^ (L + 1) * A₀ := by
      rw [pow_succ', mul_assoc]
      omega
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

private lemma rpow_sq_eq_t117 {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma floor_bounds_of_ge_t117 {t : ℝ} (ht : 2 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) ∧ (Nat.floor t : ℝ) ≤ t := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
  exact ⟨by linarith only [ht, h1], h2⟩

private lemma rpow_ge_of_two_pow_80000 {X : ℕ} (hX : (2 : ℝ) ^ (80000 : ℝ) ≤ (X : ℝ))
    (α : ℝ) (hα : 0 ≤ α) :
    (2 : ℝ) ^ (80000 * α : ℝ) ≤ (X : ℝ) ^ α := by
  have h1 : ((2 : ℝ) ^ (80000 : ℝ)) ^ α ≤ (X : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hX hα
  have h0 : ((2 : ℝ) ^ (80000 : ℝ)) ^ α = (2 : ℝ) ^ (80000 * α : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
  linarith only [h1, h0]

private lemma rpow_bounds_of_two_pow_80000 {X : ℕ} (hX : (2 : ℝ) ^ (80000 : ℝ) ≤ (X : ℝ)) :
    2 ≤ X ∧
    (16 : ℝ) ≤ (X : ℝ) ∧
    (4 : ℝ) ≤ (X : ℝ) ^ (43 / 924 : ℝ) ∧
    (32 : ℝ) ≤ (X : ℝ) ^ (43 / 462 : ℝ) ∧
    (32 : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ) ∧
    (32 : ℝ) ≤ (X : ℝ) ^ (9 / 22 : ℝ) ∧
    (10 : ℝ) ≤ (X : ℝ) ^ (205 / 924 : ℝ) ∧
    (10 : ℝ) ≤ (X : ℝ) ^ (119 / 924 : ℝ) := by
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (80000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans hX
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ (X : ℝ) := le_trans (by norm_num) hX16
    exact_mod_cast this
  have hJ : (4 : ℝ) ≤ (X : ℝ) ^ (43 / 924 : ℝ) := by
    have h := rpow_ge_of_two_pow_80000 hX (43 / 924 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (80000 * (43 / 924 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have hV : (32 : ℝ) ≤ (X : ℝ) ^ (43 / 462 : ℝ) := by
    have h := rpow_ge_of_two_pow_80000 hX (43 / 462 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (5 : ℝ) ≤ (2 : ℝ) ^ (80000 * (43 / 462 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (5 : ℝ) = (32 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have hU : (32 : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ) := by
    have h := rpow_ge_of_two_pow_80000 hX (173 / 924 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (5 : ℝ) ≤ (2 : ℝ) ^ (80000 * (173 / 924 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (5 : ℝ) = (32 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have hK : (32 : ℝ) ≤ (X : ℝ) ^ (9 / 22 : ℝ) := by
    have h := rpow_ge_of_two_pow_80000 hX (9 / 22 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (5 : ℝ) ≤ (2 : ℝ) ^ (80000 * (9 / 22 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (5 : ℝ) = (32 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have h205 : (10 : ℝ) ≤ (X : ℝ) ^ (205 / 924 : ℝ) := by
    have h := rpow_ge_of_two_pow_80000 hX (205 / 924 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (80000 * (205 / 924 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
    exact h2.trans (h1.trans h)
  have h119 : (10 : ℝ) ≤ (X : ℝ) ^ (119 / 924 : ℝ) := by
    have h := rpow_ge_of_two_pow_80000 hX (119 / 924 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (80000 * (119 / 924 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
    exact h2.trans (h1.trans h)
  exact ⟨hX2, hX16, hJ, hV, hU, hK, h205, h119⟩

private lemma norm_sum_Ico_dyadic_typeI_weyl_t117
    (w : ℕ → ℝ) (hw_nn : ∀ b : ℕ, 1 ≤ b → 0 ≤ w b)
    (hw_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → w i ≤ w j)
    {A B_top X : ℕ} {y_a D_hi : ℝ}
    (hA5 : 5 ≤ A) (hAB : A < B_top) (hX2 : 2 ≤ X) (hB_le : B_top ≤ 2 * X)
    (_hD_hi_nn : 0 ≤ D_hi) (hD_hi : ∀ {D' : ℕ}, D' < B_top → (D' : ℝ) ≤ D_hi)
    (hy_pos : 0 < y_a) :
    ‖∑ b ∈ Finset.Ico A B_top, (w b : ℂ) * Andrica.Vendor.e (y_a / (b : ℝ))‖ ≤
      4 * (1 + Real.log (X : ℝ)) * w B_top *
        (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
  have hA1 : 1 ≤ A := by omega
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
  have hsplit := sum_Ico_dyadic_prefix_complex_t117 A B_top hAB.le g m_top
  rw [hmin_eq] at hsplit
  rw [hsplit]
  have hnorm_sum : ‖∑ m ∈ Finset.range m_top,
      ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      ∑ m ∈ Finset.range m_top,
        ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ :=
    norm_sum_le _ _
  have hblock : ∀ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
        2 * w B_top *
          (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
    intro m _
    set D' : ℕ := min B_top (2 ^ m * A)
    set B' : ℕ := min B_top (2 ^ (m + 1) * A)
    by_cases hDB : D' < B'
    · have hD_lt_Btop : D' < B_top := lt_of_lt_of_le hDB (min_le_left _ _)
      have hD_eq : D' = 2 ^ m * A := by
        dsimp [D'] at hD_lt_Btop ⊢
        rcases min_cases B_top (2 ^ m * A) with ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · exact h
      have hA_le_D : A ≤ D' := by
        rw [hD_eq]
        exact Nat.le_mul_of_pos_left A (pow_pos (by norm_num) m)
      have hD5 : 5 ≤ D' := le_trans hA5 hA_le_D
      have hD1 : 1 ≤ D' := by omega
      have hB2 : B' ≤ 2 * D' := by
        calc B' ≤ 2 ^ (m + 1) * A := min_le_right _ _
          _ = 2 * (2 ^ m * A) := by ring
          _ = 2 * D' := by rw [hD_eq]
      have htype := norm_sum_typeI_weyl_one_sixth_all_pos_le w hD5 hDB.le hB2 hy_pos
        (fun b hb ↦ hw_nn b (le_trans hD1 (Finset.mem_Ico.mp hb).1))
        (hw_nn B' (le_trans hD1 hDB.le))
        (fun i j hi hij hjB ↦ hw_mono (le_trans hD1 hi) hij)
      have hwB'_le : w B' ≤ w B_top := hw_mono (le_trans hD1 hDB.le) (min_le_left _ _)
      have hD_le_hi : (D' : ℝ) ≤ D_hi := hD_hi hD_lt_Btop
      have hfrac0 : (D' : ℝ) ^ 2 / y_a ≤ D_hi ^ 2 / y_a := by gcongr
      have hfrac1 : y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤
          y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ) := by
        have hpow : (D' : ℝ) ^ (1 / 3 : ℝ) ≤ D_hi ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_hi (by norm_num)
        exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hy_pos.le _)
      have hbracket :
          8 * ((D' : ℝ) ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤
            8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ) := by
        linarith only [hfrac0, hfrac1]
      calc ‖∑ b ∈ Finset.Ico D' B', g b‖
          ≤ 2 * w B' *
              (8 * ((D' : ℝ) ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ)) := htype
        _ ≤ 2 * w B_top *
              (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
            apply mul_le_mul (by gcongr) hbracket (by positivity) (by positivity)
    · have hIco : Finset.Ico D' B' = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hDB)
      rw [hIco, Finset.sum_empty, norm_zero]
      positivity
  have hsum_le : ∑ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      (m_top : ℝ) * (2 * w B_top *
        (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := by
    calc ∑ m ∈ Finset.range m_top,
          ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
        ≤ ∑ _m ∈ Finset.range m_top,
            (2 * w B_top *
              (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
          Finset.sum_le_sum hblock
      _ = (m_top : ℝ) * (2 * w B_top *
            (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_le : (m_top : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have hlog_mono : Nat.log 2 B_top ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hB_le
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hm_nat : m_top ≤ Nat.log 2 X + 2 := by dsimp [m_top]; omega
    have hm_R : (m_top : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hm_nat
    have hnat_log := nat_log_two_le_two_mul_log_t117 (by omega : 1 ≤ X)
    linarith
  have hRHS_nn : 0 ≤ 2 * w B_top *
      (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
    positivity
  calc ‖∑ m ∈ Finset.range m_top,
        ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
      ≤ (m_top : ℝ) * (2 * w B_top *
          (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
        hnorm_sum.trans hsum_le
    _ ≤ (2 * (1 + Real.log (X : ℝ))) *
          (2 * w B_top *
            (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hm_le hRHS_nn
    _ = 4 * (1 + Real.log (X : ℝ)) * w B_top *
          (8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by ring

private lemma weyl_typeI_mul_rpow_eq_t117 {y K m : ℝ} (hy : 0 < y) (hK : 0 ≤ K) (hm : 0 < m) :
    (y / m) ^ (1 / 6 : ℝ) * (K / m) ^ (1 / 3 : ℝ) =
      y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ) * (1 / Real.sqrt m) := by
  rw [Real.div_rpow hy.le hm.le, Real.div_rpow hK hm.le, Real.sqrt_eq_rpow]
  have hm_eq : m ^ (1 / 6 : ℝ) * m ^ (1 / 3 : ℝ) = m ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hm]
    norm_num
  calc (y ^ (1 / 6 : ℝ) / m ^ (1 / 6 : ℝ)) * (K ^ (1 / 3 : ℝ) / m ^ (1 / 3 : ℝ))
      = (y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ)) / (m ^ (1 / 6 : ℝ) * m ^ (1 / 3 : ℝ)) := by ring
    _ = (y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ)) / m ^ (1 / 2 : ℝ) := by rw [hm_eq]
    _ = y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ) * (1 / m ^ (1 / 2 : ℝ)) := by ring

private lemma typeI_tail_bound_weyl_6_11 {M_max K_hi : ℕ} {X y : ℝ}
    (hX1 : 1 ≤ X) (hy_lo : X ≤ y) (hy_hi : y ≤ 2 * X ^ (967 / 924 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ X ^ (6 / 11 : ℝ))
    (hM_hi : (M_max : ℝ) ≤ X ^ (259 / 924 : ℝ)) :
    8 * (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
      8000 * Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      20000 * X ^ (615 / 1232 : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hterm0 : 8 * (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) ≤ 8 * X ^ (615 / 1232 : ℝ) := by
    have hK_hi_sq : (K_hi : ℝ) ^ 2 ≤ X ^ (12 / 11 : ℝ) := by
      have h1 : (K_hi : ℝ) ^ 2 ≤ (X ^ (6 / 11 : ℝ)) ^ 2 := by gcongr
      rw [rpow_sq_eq_t117 hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hdiv : (K_hi : ℝ) ^ 2 / y ≤ X ^ (12 / 11 : ℝ) / X :=
      (div_le_div_of_nonneg_right hK_hi_sq hy_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hX_pos hy_lo)
    have hEq0 : X ^ (12 / 11 : ℝ) / X = X ^ (1 / 11 : ℝ) := by
      rw [show X ^ (12 / 11 : ℝ) / X = X ^ (12 / 11 : ℝ) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) ≤
        X ^ (259 / 924 : ℝ) * X ^ (1 / 11 : ℝ) :=
      mul_le_mul hM_hi (hdiv.trans hEq0.le) (by positivity) (by positivity)
    have hEq_mul : X ^ (259 / 924 : ℝ) * X ^ (1 / 11 : ℝ) = X ^ (49 / 132 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hpow0 : X ^ (49 / 132 : ℝ) ≤ X ^ (615 / 1232 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hmul, hEq_mul, hpow0]
  have hterm1 : 8000 * Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      16000 * X ^ (615 / 1232 : ℝ) := by
    have hM_sqrt : Real.sqrt (M_max : ℝ) ≤ X ^ (259 / 1848 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (M_max : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ (259 / 924 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hM_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hy6 : y ^ (1 / 6 : ℝ) ≤ 2 * X ^ (967 / 5544 : ℝ) := by
      have h1 : y ^ (1 / 6 : ℝ) ≤ (2 * X ^ (967 / 924 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_hi (by norm_num)
      have h2 : (2 * X ^ (967 / 924 : ℝ)) ^ (1 / 6 : ℝ) =
          (2 : ℝ) ^ (1 / 6 : ℝ) * (X ^ (967 / 924 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _)
      have h2_le : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 6 : ℝ) ≤ 1)
      have hx_eq : (X ^ (967 / 924 : ℝ)) ^ (1 / 6 : ℝ) = X ^ (967 / 5544 : ℝ) := by
        rw [← Real.rpow_mul hX_pos.le]
        norm_num
      rw [h2, hx_eq] at h1
      have h3 : (2 : ℝ) ^ (1 / 6 : ℝ) * X ^ (967 / 5544 : ℝ) ≤ 2 * X ^ (967 / 5544 : ℝ) :=
        mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hX_pos.le _)
      exact h1.trans h3
    have hK3 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ X ^ (2 / 11 : ℝ) := by
      have h1 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ (X ^ (6 / 11 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hK_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hprod : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        X ^ (259 / 1848 : ℝ) * (2 * X ^ (967 / 5544 : ℝ)) * X ^ (2 / 11 : ℝ) := by
      have h1 : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) ≤
          X ^ (259 / 1848 : ℝ) * (2 * X ^ (967 / 5544 : ℝ)) :=
        mul_le_mul hM_sqrt hy6 (Real.rpow_nonneg hy_pos.le _) (by positivity)
      exact mul_le_mul h1 hK3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have hEq_prod :
        X ^ (259 / 1848 : ℝ) * (2 * X ^ (967 / 5544 : ℝ)) * X ^ (2 / 11 : ℝ) =
          2 * X ^ (344 / 693 : ℝ) := by
      rw [show X ^ (259 / 1848 : ℝ) * (2 * X ^ (967 / 5544 : ℝ)) * X ^ (2 / 11 : ℝ) =
          2 * (X ^ (259 / 1848 : ℝ) * X ^ (967 / 5544 : ℝ) * X ^ (2 / 11 : ℝ)) by ring,
        ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      norm_num
    have hpow1 : X ^ (344 / 693 : ℝ) ≤ X ^ (615 / 1232 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h2prod : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * X ^ (615 / 1232 : ℝ) := by
      linarith only [hprod, hEq_prod, hpow1]
    linarith only [h2prod]
  have hrpow_nn : 0 ≤ X ^ (615 / 1232 : ℝ) := Real.rpow_nonneg hX_pos.le _
  linarith only [hterm0, hterm1, hrpow_nn]

private lemma sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t117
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

private lemma norm_sum_I_one_band_le_6_11
    {X K_hi K_lo U_cut : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hX205 : (10 : ℝ) ≤ (X : ℝ) ^ (205 / 924 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ))
    (hK_lo : (X : ℝ) ^ (9 / 22 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hU_hi : (U_cut : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ))
    (hU1 : 1 ≤ U_cut)
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (967 / 924 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
        (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
        (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ a ∈ Finset.Icc 1 U_cut, (ArithmeticFunction.moebius a : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
          (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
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
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t117 K_lo K_hi U_cut
        (fun a b ↦ (ArithmeticFunction.moebius a : ℂ) *
          ((Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (6 / 11 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have htri : ‖∑ a ∈ Finset.Icc 1 U_cut, (ArithmeticFunction.moebius a : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
        (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
      ∑ a ∈ Finset.Icc 1 U_cut,
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haU : a ≤ U_cut := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hmu : ‖(ArithmeticFunction.moebius a : ℂ)‖ ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := a)
      have hR : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by exact_mod_cast h
      rwa [← Complex.norm_intCast] at hR
    rw [norm_mul]
    have hmul1 : ‖(ArithmeticFunction.moebius a : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
        1 * ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
    rw [one_mul] at hmul1
    refine hmul1.trans ?_
    by_cases hAB : K_lo / a + 1 < K_hi / a + 1
    · have hA5 : 5 ≤ K_lo / a + 1 := by
        have ha_hi : (a : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ) :=
          (by exact_mod_cast haU : (a : ℝ) ≤ (U_cut : ℝ)).trans hU_hi
        have hKa_ge : (5 : ℝ) ≤ (K_lo : ℝ) / (a : ℝ) := by
          have h1 : ((X : ℝ) ^ (9 / 22 : ℝ) / 2) / (X : ℝ) ^ (173 / 924 : ℝ) ≤ (K_lo : ℝ) / (a : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) ha_pos ha_hi).trans
              (div_le_div_of_nonneg_right hK_lo ha_pos.le)
          have h2 : ((X : ℝ) ^ (9 / 22 : ℝ) / 2) / (X : ℝ) ^ (173 / 924 : ℝ) =
              (X : ℝ) ^ (205 / 924 : ℝ) / 2 := by
            rw [show ((X : ℝ) ^ (9 / 22 : ℝ) / 2) / (X : ℝ) ^ (173 / 924 : ℝ) =
                ((X : ℝ) ^ (9 / 22 : ℝ) / (X : ℝ) ^ (173 / 924 : ℝ)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          linarith only [h1, h2, hX205]
        have hlt : K_lo < a * (K_lo / a + 1) := Nat.lt_mul_div_succ K_lo ha1
        have hltR : (K_lo : ℝ) < (a : ℝ) * ((K_lo / a + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hKa_lt : (K_lo : ℝ) / (a : ℝ) < ((K_lo / a + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ ha_pos).mpr (by rw [mul_comm]; exact hltR)
        have h5_R : (5 : ℝ) < ((K_lo / a + 1 : ℕ) : ℝ) := lt_of_le_of_lt hKa_ge hKa_lt
        exact_mod_cast h5_R.le
      have hB_le_2X : K_hi / a + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self K_hi a)).trans hK_hi_add1_le_2X
      have hy_a_pos : 0 < y / (a : ℝ) := div_pos hy_pos ha_pos
      have hD_hi : ∀ {D' : ℕ}, D' < K_hi / a + 1 → (D' : ℝ) ≤ (K_hi : ℝ) / (a : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ K_hi / a := by omega
        have hDa : D' * a ≤ K_hi := (Nat.le_div_iff_mul_le ha1).mp hD_le
        exact (le_div_iff₀ ha_pos).mpr (by exact_mod_cast hDa)
      have htype := norm_sum_Ico_dyadic_typeI_weyl_t117 (fun b ↦ Real.log (b : ℝ))
        (fun b hb ↦ Real.log_nonneg (by exact_mod_cast hb))
        (fun i j hi hij ↦ Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij))
        hA5 hAB hX2 hB_le_2X (by positivity) hD_hi hy_a_pos
      have hwB_le : Real.log ((K_hi / a + 1 : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        have hB_pos : (0 : ℝ) < ((K_hi / a + 1 : ℕ) : ℝ) := by positivity
        have hle1 : Real.log ((K_hi / a + 1 : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hB_pos (by exact_mod_cast hB_le_2X)
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        linarith only [hle1, hlog2, Real.log_two_lt_d9]
      have heq0 : ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) ≤ (K_hi : ℝ) ^ 2 / y := by
        have heq0' : ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) = (K_hi : ℝ) ^ 2 / (y * (a : ℝ)) := by
          field_simp [ha_pos.ne']
        rw [heq0']
        have ha1_R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hya : y ≤ y * (a : ℝ) := le_mul_of_one_le_right hy_pos.le ha1_R
        exact div_le_div_of_nonneg_left (sq_nonneg _) hy_pos hya
      have heq1 : (y / (a : ℝ)) ^ (1 / 6 : ℝ) * ((K_hi : ℝ) / (a : ℝ)) ^ (1 / 3 : ℝ) =
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) :=
        weyl_typeI_mul_rpow_eq_t117 hy_pos (Nat.cast_nonneg _) ha_pos
      rw [mul_assoc (4000 : ℝ), heq1] at htype
      have hbr_le :
          8 * (((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ))) +
            4000 * (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) ≤
            8 * ((K_hi : ℝ) ^ 2 / y) +
              4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) := by
        linarith only [heq0]
      have hbr_nn : 0 ≤ 8 * (((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ))) +
          4000 * (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
        positivity
      calc ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
            (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖
          ≤ 4 * (1 + Real.log (X : ℝ)) * Real.log ((K_hi / a + 1 : ℕ) : ℝ) *
              (8 * (((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ))) +
                4000 * (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)))) := htype
        _ ≤ 4 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) *
              (8 * ((K_hi : ℝ) ^ 2 / y) +
                4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
            have h1 : 4 * (1 + Real.log (X : ℝ)) * Real.log ((K_hi / a + 1 : ℕ) : ℝ) ≤
                4 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) := by gcongr
            exact mul_le_mul h1 hbr_le hbr_nn (by positivity)
        _ = 4 * (1 + Real.log (X : ℝ)) ^ 2 *
              (8 * ((K_hi : ℝ) ^ 2 / y) +
                4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by ring
    · have hIco : Finset.Ico (K_lo / a + 1) (K_hi / a + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero]
      positivity
  have hsum_split :
      (∑ a ∈ Finset.Icc 1 U_cut,
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)))) ≤
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * (U_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            8000 * Real.sqrt (U_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hs0 : ∑ _a ∈ Finset.Icc 1 U_cut, 8 * ((K_hi : ℝ) ^ 2 / y) =
        8 * (U_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : U_cut + 1 - 1 = U_cut := by omega
      rw [this]; ring
    have hs1 : ∑ a ∈ Finset.Icc 1 U_cut,
          4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) ≤
        8000 * Real.sqrt (U_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hinv := sum_inv_sqrt_le_t117 U_cut
      have hfac_nn : 0 ≤ 4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ a ∈ Finset.Icc 1 U_cut, (1 / Real.sqrt (a : ℝ))
          ≤ (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) * (2 * Real.sqrt (U_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 8000 * Real.sqrt (U_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hU_le_259 : (U_cut : ℝ) ≤ (X : ℝ) ^ (259 / 924 : ℝ) :=
    hU_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hsum_terms := typeI_tail_bound_weyl_6_11 hX1 hy_lo hy_hi hK_hi hU_le_259
  have hfinal : 4 * (1 + Real.log (X : ℝ)) ^ 2 *
      (8 * (U_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
        8000 * Real.sqrt (U_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    calc 4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * (U_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            8000 * Real.sqrt (U_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 4 * (1 + Real.log (X : ℝ)) ^ 2 * (20000 * (X : ℝ) ^ (615 / 1232 : ℝ)) := by gcongr
      _ = 80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by ring
  exact htri.trans (hsum_split.trans hfinal)

private lemma norm_sum_I_two_band_le_6_11
    (c₁ : ℕ → ℕ → ℕ → ℝ) (hc₁_le : ∀ U_cut V_cut m : ℕ, |c₁ U_cut V_cut m| ≤ Real.log (m : ℝ))
    {X K_hi K_lo U_cut V_cut : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hX119 : (10 : ℝ) ≤ (X : ℝ) ^ (119 / 924 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ))
    (hK_lo : (X : ℝ) ^ (9 / 22 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hU_hi : (U_cut : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ))
    (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (43 / 462 : ℝ))
    (hU1 : 1 ≤ U_cut) (hV1 : 1 ≤ V_cut)
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (967 / 924 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
        ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
        ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ m ∈ Finset.Icc 1 (U_cut * V_cut), (c₁ U_cut V_cut m : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
          ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
            (c₁ U_cut V_cut mb.1 : ℂ) *
              (((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (mb.1 : ℝ)) / (mb.2 : ℝ))) := by
      intro k _
      refine Finset.sum_congr rfl fun mb hmb ↦ ?_
      have hmul : mb.1 * mb.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmb).1).1
      rw [← hmul]
      push_cast
      rw [div_div, one_mul]
    rw [Finset.sum_congr rfl hf,
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t117 K_lo K_hi (U_cut * V_cut)
        (fun m b ↦ (c₁ U_cut V_cut m : ℂ) *
          (((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hUV_le_rpow : ((U_cut * V_cut : ℕ) : ℝ) ≤ (X : ℝ) ^ (259 / 924 : ℝ) := by
    have hmul : (U_cut : ℝ) * (V_cut : ℝ) ≤
        (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) :=
      mul_le_mul hU_hi hV_hi (Nat.cast_nonneg _) (by positivity)
    have hexp : (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) =
        (X : ℝ) ^ (259 / 924 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    push_cast
    linarith only [hmul, hexp]
  have hUV_le_X : U_cut * V_cut ≤ X := by
    have h2 : (X : ℝ) ^ (259 / 924 : ℝ) ≤ (X : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (259 / 924 : ℝ) ≤ 1)
      simpa using h
    exact_mod_cast hUV_le_rpow.trans h2
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (6 / 11 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have htri : ‖∑ m ∈ Finset.Icc 1 (U_cut * V_cut), (c₁ U_cut V_cut m : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
        ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
      ∑ m ∈ Finset.Icc 1 (U_cut * V_cut),
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmUV : m ≤ U_cut * V_cut := (Finset.mem_Icc.mp hm).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hc1_le : ‖(c₁ U_cut V_cut m : ℂ)‖ ≤ 1 + Real.log (X : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (hmUV.trans hUV_le_X))
      linarith only [hc₁_le U_cut V_cut m, hlogm]
    rw [norm_mul]
    have hmul1 : ‖(c₁ U_cut V_cut m : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
        (1 + Real.log (X : ℝ)) *
          ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
            ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hc1_le (norm_nonneg _)
    refine hmul1.trans ?_
    by_cases hAB : K_lo / m + 1 < K_hi / m + 1
    · have hA5 : 5 ≤ K_lo / m + 1 := by
        have hm_hi : (m : ℝ) ≤ (X : ℝ) ^ (259 / 924 : ℝ) :=
          (by exact_mod_cast hmUV : (m : ℝ) ≤ ((U_cut * V_cut : ℕ) : ℝ)).trans hUV_le_rpow
        have hKm_ge : (5 : ℝ) ≤ (K_lo : ℝ) / (m : ℝ) := by
          have h1 : ((X : ℝ) ^ (9 / 22 : ℝ) / 2) / (X : ℝ) ^ (259 / 924 : ℝ) ≤ (K_lo : ℝ) / (m : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) hm_pos hm_hi).trans
              (div_le_div_of_nonneg_right hK_lo hm_pos.le)
          have h2 : ((X : ℝ) ^ (9 / 22 : ℝ) / 2) / (X : ℝ) ^ (259 / 924 : ℝ) =
              (X : ℝ) ^ (119 / 924 : ℝ) / 2 := by
            rw [show ((X : ℝ) ^ (9 / 22 : ℝ) / 2) / (X : ℝ) ^ (259 / 924 : ℝ) =
                ((X : ℝ) ^ (9 / 22 : ℝ) / (X : ℝ) ^ (259 / 924 : ℝ)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          linarith only [h1, h2, hX119]
        have hlt : K_lo < m * (K_lo / m + 1) := Nat.lt_mul_div_succ K_lo hm1
        have hltR : (K_lo : ℝ) < (m : ℝ) * ((K_lo / m + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hKm_lt : (K_lo : ℝ) / (m : ℝ) < ((K_lo / m + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ hm_pos).mpr (by rw [mul_comm]; exact hltR)
        have h5_R : (5 : ℝ) < ((K_lo / m + 1 : ℕ) : ℝ) := lt_of_le_of_lt hKm_ge hKm_lt
        exact_mod_cast h5_R.le
      have hB_le_2X : K_hi / m + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self K_hi m)).trans hK_hi_add1_le_2X
      have hy_m_pos : 0 < y / (m : ℝ) := div_pos hy_pos hm_pos
      have hD_hi : ∀ {D' : ℕ}, D' < K_hi / m + 1 → (D' : ℝ) ≤ (K_hi : ℝ) / (m : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ K_hi / m := by omega
        have hDm : D' * m ≤ K_hi := (Nat.le_div_iff_mul_le hm1).mp hD_le
        exact (le_div_iff₀ hm_pos).mpr (by exact_mod_cast hDm)
      have htype := norm_sum_Ico_dyadic_typeI_weyl_t117 (fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ le_rfl)
        hA5 hAB hX2 hB_le_2X (by positivity) hD_hi hy_m_pos
      have heq0 : ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) ≤ (K_hi : ℝ) ^ 2 / y := by
        have heq0' : ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) = (K_hi : ℝ) ^ 2 / (y * (m : ℝ)) := by
          field_simp [hm_pos.ne']
        rw [heq0']
        have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hym : y ≤ y * (m : ℝ) := le_mul_of_one_le_right hy_pos.le hm1_R
        exact div_le_div_of_nonneg_left (sq_nonneg _) hy_pos hym
      have heq1 : (y / (m : ℝ)) ^ (1 / 6 : ℝ) * ((K_hi : ℝ) / (m : ℝ)) ^ (1 / 3 : ℝ) =
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) :=
        weyl_typeI_mul_rpow_eq_t117 hy_pos (Nat.cast_nonneg _) hm_pos
      rw [mul_one, mul_assoc (4000 : ℝ), heq1] at htype
      have hbr_le :
          8 * (((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ))) +
            4000 * (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) ≤
            8 * ((K_hi : ℝ) ^ 2 / y) +
              4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [heq0]
      have hbr_nn : 0 ≤ 8 * (((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ))) +
          4000 * (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by
        positivity
      calc (1 + Real.log (X : ℝ)) *
            ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
              ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖
          ≤ (1 + Real.log (X : ℝ)) * (4 * (1 + Real.log (X : ℝ)) *
              (8 * (((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ))) +
                4000 * (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))))) :=
            mul_le_mul_of_nonneg_left htype (by positivity)
        _ ≤ (1 + Real.log (X : ℝ)) * (4 * (1 + Real.log (X : ℝ)) *
              (8 * ((K_hi : ℝ) ^ 2 / y) +
                4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hbr_le (by positivity)
        _ = 4 * (1 + Real.log (X : ℝ)) ^ 2 *
              (8 * ((K_hi : ℝ) ^ 2 / y) +
                4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by ring
    · have hIco : Finset.Ico (K_lo / m + 1) (K_hi / m + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero, mul_zero]
      positivity
  have hsum_split :
      (∑ m ∈ Finset.Icc 1 (U_cut * V_cut),
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) ≤
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((U_cut * V_cut : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            8000 * Real.sqrt ((U_cut * V_cut : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hUV_pos : 1 ≤ U_cut * V_cut := Nat.mul_pos hU1 hV1
    have hs0 : ∑ _m ∈ Finset.Icc 1 (U_cut * V_cut), 8 * ((K_hi : ℝ) ^ 2 / y) =
        8 * ((U_cut * V_cut : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : U_cut * V_cut + 1 - 1 = U_cut * V_cut := by omega
      rw [this]; ring
    have hs1 : ∑ m ∈ Finset.Icc 1 (U_cut * V_cut),
          4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) ≤
        8000 * Real.sqrt ((U_cut * V_cut : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hinv := sum_inv_sqrt_le_t117 (U_cut * V_cut)
      have hfac_nn : 0 ≤ 4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (U_cut * V_cut), (1 / Real.sqrt (m : ℝ))
          ≤ (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              (2 * Real.sqrt ((U_cut * V_cut : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 8000 * Real.sqrt ((U_cut * V_cut : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hsum_terms := typeI_tail_bound_weyl_6_11 hX1 hy_lo hy_hi hK_hi hUV_le_rpow
  have hfinal : 4 * (1 + Real.log (X : ℝ)) ^ 2 *
      (8 * ((U_cut * V_cut : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
        8000 * Real.sqrt ((U_cut * V_cut : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    calc 4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((U_cut * V_cut : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            8000 * Real.sqrt ((U_cut * V_cut : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 4 * (1 + Real.log (X : ℝ)) ^ 2 * (20000 * (X : ℝ) ^ (615 / 1232 : ℝ)) := by gcongr
      _ = 80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by ring
  exact htri.trans (hsum_split.trans hfinal)

private noncomputable def typeIIBlockZ
    (U_cut M₁ R K_lo K_hi : ℕ) (X : ℝ) (h : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ico M₁ (2 * M₁),
    (vaughanTypeIICoeff U_cut m : ℂ) *
      ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
        (ArithmeticFunction.vonMangoldt r : ℂ) *
          Andrica.Vendor.e (X * (h : ℝ) / ((m * r : ℕ) : ℝ))

private lemma norm_sum_typeII_block_6_11
    (hdisp_typeII : ∀ {H₀ M₁ M₂ R K₁ K₂ Q : ℕ} {X B_max : ℝ} (α : ℕ → ℝ) (η : ℕ → ℂ) (β : ℕ → ℝ),
      1 ≤ H₀ → 5 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R → 1 ≤ Q → Q ≤ 2 * H₀ * R →
      0 < X → 0 ≤ B_max →
      (∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1) →
      (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max) →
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
                800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))))
    {X H₀ M₁ R K_lo K_hi U_cut Q J2 : ℕ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hH₀ : 1 ≤ H₀) (hM₁5 : 5 ≤ M₁) (hR1 : 1 ≤ R)
    (hU1 : 1 ≤ U_cut) (hU_hi : (U_cut : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ))
    (hM₁_lo : (X : ℝ) ^ (173 / 924 : ℝ) ≤ (M₁ : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (43 / 462 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (43 / 462 : ℝ))
    (hQR : Q ≤ R)
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ)) :
    ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
      (1 / (h : ℝ)) * ‖typeIIBlockZ U_cut M₁ R K_lo K_hi (X : ℝ) h‖ ≤
      1500 * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  by_cases hMR_le : M₁ * R ≤ K_hi
  · have hK_hi_le_X : K_hi ≤ X := by
      have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (6 / 11 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hR_le_X : R ≤ X :=
      (Nat.le_mul_of_pos_left R (by omega : 0 < M₁)).trans (hMR_le.trans hK_hi_le_X)
    have hU_le_X : U_cut ≤ X := by
      have h1 : (U_cut : ℝ) ≤ (X : ℝ) := hU_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (173 / 924 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hMR_rpow : (M₁ : ℝ) * (R : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ) :=
      (by exact_mod_cast hMR_le : (M₁ : ℝ) * (R : ℝ) ≤ (K_hi : ℝ)).trans hK_hi
    have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    let Z := typeIIBlockZ U_cut M₁ R K_lo K_hi (X : ℝ)
    let η : ℕ → ℂ := fun h ↦
      if h ≤ J2 ∧ Z h ≠ 0 then
        (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ (Z h) / ((‖Z h‖ : ℝ) : ℂ))
      else 0
    have hη_norm : ∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1 := by
      intro h hh
      have hh_mem := Finset.mem_Ico.mp hh
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (lt_of_lt_of_le hH₀ hh_mem.1)
      dsimp [η]
      split_ifs with hc
      · have hZ_pos : 0 < ‖Z h‖ := norm_pos_iff.mpr hc.2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_conj,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos, div_self hZ_pos.ne', mul_one,
          abs_of_nonneg (div_nonneg hH₀_pos.le hh_pos.le), div_le_one hh_pos]
        exact_mod_cast hh_mem.1
      · simp
    have hβ_bound : ∀ r ∈ Finset.Ico R (2 * R), |ArithmeticFunction.vonMangoldt r| ≤ L1 := by
      intro r hr
      have hr_mem := Finset.mem_Ico.mp hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le hR1 hr_mem.1)
      have hr_le : r ≤ 2 * X := le_trans hr_mem.2.le (Nat.mul_le_mul_left 2 hR_le_X)
      have hlogr : Real.log (r : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log hr_pos (by exact_mod_cast hr_le)
      have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) hX_pos.ne'
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := r)
      linarith only [hΛ, hlogr, hlog2, Real.log_two_lt_d9]
    have hQ_le_2HR : Q ≤ 2 * H₀ * R := by
      calc Q ≤ R := hQR
        _ = 1 * R := (one_mul R).symm
        _ ≤ (2 * H₀) * R := Nat.mul_le_mul_right R (by omega)
    have hdisp := @hdisp_typeII H₀ M₁ (2 * M₁) R K_lo K_hi Q (X : ℝ) L1
      (vaughanTypeIICoeff U_cut) η ArithmeticFunction.vonMangoldt
      hH₀ hM₁5 (by omega : M₁ ≤ 2 * M₁) le_rfl hR1 hQ1 hQ_le_2HR hX_pos
      (by linarith only [hL1_ge1]) hη_norm hβ_bound
    have hsum_re :
        (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) =
          (1 / (H₀ : ℝ)) * (∑ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h).re := by
      rw [Complex.re_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hh_mem := Finset.mem_Ico.mp hh
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (lt_of_lt_of_le hH₀ hh_mem.1)
      dsimp [η]
      by_cases hhJ : h ≤ J2
      · by_cases hZ : Z h = 0
        · simp [hhJ, hZ]
        · have hZ_pos : 0 < ‖Z h‖ := norm_pos_iff.mpr hZ
          have hmul_conj : starRingEnd ℂ (Z h) * Z h = ((‖Z h‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          have hprod : (((H₀ : ℝ) / (h : ℝ) : ℝ) : ℂ) *
              (starRingEnd ℂ (Z h) / ((‖Z h‖ : ℝ) : ℂ)) * Z h =
              ((((H₀ : ℝ) / (h : ℝ)) * ‖Z h‖ : ℝ) : ℂ) := by
            rw [mul_assoc, div_mul_eq_mul_div, hmul_conj]
            have hdiv : (((‖Z h‖ ^ 2 : ℝ) : ℂ) / ((‖Z h‖ : ℝ) : ℂ)) = ((‖Z h‖ : ℝ) : ℂ) := by
              rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hZ_pos.ne')]
            rw [hdiv, ← Complex.ofReal_mul]
          simp only [hhJ, hZ, not_false_eq_true, and_self, ite_true]
          rw [hprod, Complex.ofReal_re]
          field_simp [hH₀_pos.ne', hh_pos.ne']
      · simp [hhJ]
    have hsum_swap :
        ∑ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h =
          ∑ m ∈ Finset.Ico M₁ (2 * M₁),
            (vaughanTypeIICoeff U_cut m : ℂ) *
              ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                  η h * (ArithmeticFunction.vonMangoldt r : ℂ) *
                    Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
      have hstep : ∀ h ∈ Finset.Ico H₀ (2 * H₀),
          η h * Z h =
            ∑ m ∈ Finset.Ico M₁ (2 * M₁),
              (vaughanTypeIICoeff U_cut m : ℂ) *
                ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                  η h * (ArithmeticFunction.vonMangoldt r : ℂ) *
                    Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
        intro h _
        dsimp [Z, typeIIBlockZ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.mul_sum]
    set S_norm : ℝ :=
      ‖∑ m ∈ Finset.Ico M₁ (2 * M₁),
        (vaughanTypeIICoeff U_cut m : ℂ) *
          ∑ h ∈ Finset.Ico H₀ (2 * H₀),
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
              η h * (ArithmeticFunction.vonMangoldt r : ℂ) *
                Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ))‖
    have hre_le :
        (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) ≤
          (1 / (H₀ : ℝ)) * S_norm := by
      rw [hsum_re]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hsum_swap]
      exact Complex.re_le_norm _
    have hA_sum : ∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2 ≤
        4 * (M₁ : ℝ) * L1 ^ 3 := by
      have h1 := sum_sq_vaughanTypeIICoeff_Ico_le_pure hU1 (by omega : 1 ≤ M₁)
      have hU_pos : (0 : ℝ) < (U_cut : ℝ) := by exact_mod_cast hU1
      have hlogU : 1 + Real.log (U_cut : ℝ) ≤ L1 := by
        have hle := Real.log_le_log hU_pos (by exact_mod_cast hU_le_X : (U_cut : ℝ) ≤ (X : ℝ))
        linarith only [hle]
      have hlogU_nn : 0 ≤ 1 + Real.log (U_cut : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hU1 : (1 : ℝ) ≤ (U_cut : ℝ))
        linarith
      have hcube : (1 + Real.log (U_cut : ℝ)) ^ 3 ≤ L1 ^ 3 := by gcongr
      calc ∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2
          ≤ 4 * (M₁ : ℝ) * (1 + Real.log (U_cut : ℝ)) ^ 3 := h1
        _ ≤ 4 * (M₁ : ℝ) * L1 ^ 3 := by gcongr
    have hlog2R : 1 + Real.log (2 * (R : ℝ)) ≤ 2 * L1 := by
      have hle : Real.log (2 * (R : ℝ)) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * R ≤ 2 * X))
      have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) hX_pos.ne'
      linarith only [hle, hlog2, Real.log_two_lt_d9, hL1_ge1]
    have hterm1 : ((M₁ : ℝ) * (R : ℝ)) ^ 2 / (Q : ℝ) ≤ 2 * (X : ℝ) ^ (615 / 616 : ℝ) := by
      have hsq : ((M₁ : ℝ) * (R : ℝ)) ^ 2 ≤ (X : ℝ) ^ (12 / 11 : ℝ) := by
        have h1 : ((M₁ : ℝ) * (R : ℝ)) ^ 2 ≤ ((X : ℝ) ^ (6 / 11 : ℝ)) ^ 2 := by gcongr
        rw [rpow_sq_eq_t117 hX_pos.le] at h1
        norm_num at h1
        exact h1
      have hdiv : ((M₁ : ℝ) * (R : ℝ)) ^ 2 / (Q : ℝ) ≤
          (X : ℝ) ^ (12 / 11 : ℝ) / ((X : ℝ) ^ (43 / 462 : ℝ) / 2) :=
        (div_le_div_of_nonneg_right hsq hQ_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo)
      have hEq : (X : ℝ) ^ (12 / 11 : ℝ) / ((X : ℝ) ^ (43 / 462 : ℝ) / 2) =
          2 * (X : ℝ) ^ (461 / 462 : ℝ) := by
        rw [show (X : ℝ) ^ (12 / 11 : ℝ) / ((X : ℝ) ^ (43 / 462 : ℝ) / 2) =
            2 * ((X : ℝ) ^ (12 / 11 : ℝ) / (X : ℝ) ^ (43 / 462 : ℝ)) by ring,
          ← Real.rpow_sub hX_pos]
        norm_num
      have hpow : (X : ℝ) ^ (461 / 462 : ℝ) ≤ (X : ℝ) ^ (615 / 616 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      linarith only [hdiv, hEq, hpow]
    have hterm2 : 4 * (((M₁ : ℝ) * (R : ℝ)) ^ 4 / ((M₁ : ℝ) * (X : ℝ))) ≤
        4 * (X : ℝ) ^ (615 / 616 : ℝ) := by
      have hpow4 : ((M₁ : ℝ) * (R : ℝ)) ^ 4 ≤ (X : ℝ) ^ (24 / 11 : ℝ) := by
        have h1 : ((M₁ : ℝ) * (R : ℝ)) ^ 4 ≤ ((X : ℝ) ^ (6 / 11 : ℝ)) ^ 4 := by gcongr
        rw [← Real.rpow_natCast ((X : ℝ) ^ (6 / 11 : ℝ)), ← Real.rpow_mul hX_pos.le] at h1
        norm_num at h1
        exact h1
      have hden : (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ≤ (M₁ : ℝ) * (X : ℝ) :=
        mul_le_mul_of_nonneg_right hM₁_lo hX_pos.le
      have hdiv : ((M₁ : ℝ) * (R : ℝ)) ^ 4 / ((M₁ : ℝ) * (X : ℝ)) ≤
          (X : ℝ) ^ (24 / 11 : ℝ) / ((X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ)) :=
        (div_le_div_of_nonneg_right hpow4 (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      have hEq : (X : ℝ) ^ (24 / 11 : ℝ) / ((X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ)) =
          (X : ℝ) ^ (919 / 924 : ℝ) := by
        have h1 : (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) = (X : ℝ) ^ (1097 / 924 : ℝ) := by
          rw [show (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) =
              (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hX_pos]
          norm_num
        rw [h1, ← Real.rpow_sub hX_pos]
        norm_num
      have hpow : (X : ℝ) ^ (919 / 924 : ℝ) ≤ (X : ℝ) ^ (615 / 616 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      linarith only [hdiv, hEq, hpow]
    have hterm3 : (X : ℝ) * (Q : ℝ) / (M₁ : ℝ) ≤ (X : ℝ) ^ (615 / 616 : ℝ) := by
      have hnum : (X : ℝ) * (Q : ℝ) ≤ (X : ℝ) ^ (505 / 462 : ℝ) := by
        have h1 : (X : ℝ) * (Q : ℝ) ≤ (X : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ_hi hX_pos.le
        have h2 : (X : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) = (X : ℝ) ^ (505 / 462 : ℝ) := by
          rw [show (X : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) =
              (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hX_pos]
          norm_num
        linarith only [h1, h2]
      have hdiv : (X : ℝ) * (Q : ℝ) / (M₁ : ℝ) ≤
          (X : ℝ) ^ (505 / 462 : ℝ) / (X : ℝ) ^ (173 / 924 : ℝ) :=
        (div_le_div_of_nonneg_right hnum hM₁_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hM₁_lo)
      have hEq : (X : ℝ) ^ (505 / 462 : ℝ) / (X : ℝ) ^ (173 / 924 : ℝ) =
          (X : ℝ) ^ (279 / 308 : ℝ) := by
        rw [← Real.rpow_sub hX_pos]; norm_num
      have hpow : (X : ℝ) ^ (279 / 308 : ℝ) ≤ (X : ℝ) ^ (615 / 616 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      linarith only [hdiv, hEq, hpow]
    have hterm4 : ((M₁ : ℝ) * (R : ℝ) ^ 2) * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) ≤
        (X : ℝ) ^ (615 / 616 : ℝ) := by
      set W : ℝ := (M₁ : ℝ) * (R : ℝ) ^ 2
      have hW_pos : 0 < W := by dsimp [W]; positivity
      have hW_mul : W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by
        calc W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W)
            = Real.sqrt (W ^ 2) * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := by rw [Real.sqrt_sq hW_pos.le]
          _ = Real.sqrt (W ^ 2 * ((X : ℝ) * (Q : ℝ) / W)) := (Real.sqrt_mul (sq_nonneg W) _).symm
          _ = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by congr 1; field_simp [hW_pos.ne']
      have hW_le : W ≤ (X : ℝ) ^ (835 / 924 : ℝ) := by
        have hMR2 : ((M₁ : ℝ) * (R : ℝ)) ^ 2 ≤ (X : ℝ) ^ (12 / 11 : ℝ) := by
          have h1 : ((M₁ : ℝ) * (R : ℝ)) ^ 2 ≤ ((X : ℝ) ^ (6 / 11 : ℝ)) ^ 2 := by gcongr
          rw [rpow_sq_eq_t117 hX_pos.le] at h1
          norm_num at h1
          exact h1
        have hdiv : ((M₁ : ℝ) * (R : ℝ)) ^ 2 / (M₁ : ℝ) ≤
            (X : ℝ) ^ (12 / 11 : ℝ) / (X : ℝ) ^ (173 / 924 : ℝ) :=
          (div_le_div_of_nonneg_right hMR2 hM₁_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hM₁_lo)
        have hEqW : W = ((M₁ : ℝ) * (R : ℝ)) ^ 2 / (M₁ : ℝ) := by
          dsimp [W]; field_simp [hM₁_pos.ne']
        have hEqR : (X : ℝ) ^ (12 / 11 : ℝ) / (X : ℝ) ^ (173 / 924 : ℝ) =
            (X : ℝ) ^ (835 / 924 : ℝ) := by
          rw [← Real.rpow_sub hX_pos]; norm_num
        rw [hEqW, ← hEqR]; exact hdiv
      have hprod_le : W * ((X : ℝ) * (Q : ℝ)) ≤ ((X : ℝ) ^ (615 / 616 : ℝ)) ^ 2 := by
        have h1 : W * ((X : ℝ) * (Q : ℝ)) ≤
            (X : ℝ) ^ (835 / 924 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ)) :=
          mul_le_mul hW_le (mul_le_mul_of_nonneg_left hQ_hi hX_pos.le) (by positivity) (by positivity)
        have h2 : (X : ℝ) ^ (835 / 924 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ)) =
            (X : ℝ) ^ (615 / 308 : ℝ) := by
          rw [show (X : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) =
              (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (43 / 462 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
          norm_num
        have h3 : ((X : ℝ) ^ (615 / 616 : ℝ)) ^ 2 = (X : ℝ) ^ (615 / 308 : ℝ) := by
          rw [rpow_sq_eq_t117 hX_pos.le]; norm_num
        linarith only [h1, h2, h3]
      rw [hW_mul]
      calc Real.sqrt (W * ((X : ℝ) * (Q : ℝ)))
          ≤ Real.sqrt (((X : ℝ) ^ (615 / 616 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = (X : ℝ) ^ (615 / 616 : ℝ) := Real.sqrt_sq (Real.rpow_nonneg hX_pos.le _)
    have hcancel :
        (1 / (H₀ : ℝ) ^ 2) *
          ((4 * (H₀ : ℝ) * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2) *
            L1 ^ 2 *
              (8 * ((2 * M₁ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
                128 * (H₀ : ℝ) * (R : ℝ) * (Q : ℝ) *
                  (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                    64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                    800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))) =
          (4 * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2) * L1 ^ 2 *
            (8 * (M₁ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
              128 * (R : ℝ) * (Q : ℝ) *
                (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                  64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                  800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) := by
      have hM_sub : ((2 * M₁ - M₁ : ℕ) : ℝ) = (M₁ : ℝ) := by
        have : 2 * M₁ - M₁ = M₁ := by omega
        rw [this]
      rw [hM_sub]
      field_simp [hH₀_pos.ne']
    have hinner_nn :
        0 ≤ 8 * (M₁ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
          128 * (R : ℝ) * (Q : ℝ) *
            (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
              64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
              800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) := by
      have : 0 ≤ Real.log (2 * (R : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * R))
      positivity
    have hpref :
        (4 * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2) * L1 ^ 2 ≤
          16 * L1 ^ 5 * ((M₁ : ℝ) * (R : ℝ) / (Q : ℝ)) := by
      have h1 : (4 * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2) ≤
          (4 * (R : ℝ) / (Q : ℝ)) * (4 * (M₁ : ℝ) * L1 ^ 3) :=
        mul_le_mul_of_nonneg_left hA_sum (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg L1)
      linarith only [h2, show (4 * (R : ℝ) / (Q : ℝ)) * (4 * (M₁ : ℝ) * L1 ^ 3) * L1 ^ 2 =
        16 * L1 ^ 5 * ((M₁ : ℝ) * (R : ℝ) / (Q : ℝ)) by ring]
    have hbracket_le :
        ((M₁ : ℝ) * (R : ℝ) / (Q : ℝ)) *
          (8 * (M₁ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
            128 * (R : ℝ) * (Q : ℝ) *
              (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) ≤
          127008 * L1 * (X : ℝ) ^ (615 / 616 : ℝ) := by
      have h1log : 8 * (M₁ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) ≤
          8 * (M₁ : ℝ) * (R : ℝ) * (2 * L1) :=
        mul_le_mul_of_nonneg_left hlog2R (by positivity)
      have hbr1 :
          ((M₁ : ℝ) * (R : ℝ) / (Q : ℝ)) *
            (8 * (M₁ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
              128 * (R : ℝ) * (Q : ℝ) *
                (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                  64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                  800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) ≤
            ((M₁ : ℝ) * (R : ℝ) / (Q : ℝ)) *
              (8 * (M₁ : ℝ) * (R : ℝ) * (2 * L1) +
                128 * (R : ℝ) * (Q : ℝ) *
                  (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                    64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                    800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1log le_rfl) (by positivity)
      have hid :
          ((M₁ : ℝ) * (R : ℝ) / (Q : ℝ)) *
            (8 * (M₁ : ℝ) * (R : ℝ) * (2 * L1) +
              128 * (R : ℝ) * (Q : ℝ) *
                (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                  64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                  800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) =
            16 * L1 * (((M₁ : ℝ) * (R : ℝ)) ^ 2 / (Q : ℝ)) +
              4096 * (4 * (((M₁ : ℝ) * (R : ℝ)) ^ 4 / ((M₁ : ℝ) * (X : ℝ)))) +
              8192 * ((X : ℝ) * (Q : ℝ) / (M₁ : ℝ)) +
              102400 * (((M₁ : ℝ) * (R : ℝ) ^ 2) *
                Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) := by
        field_simp [hQ_pos.ne', hM₁_pos.ne', hR_pos.ne', hX_pos.ne']
        ring
      rw [hid] at hbr1
      have hX615_nn : 0 ≤ (X : ℝ) ^ (615 / 616 : ℝ) := Real.rpow_nonneg hX_pos.le _
      have hX_le_L1 : (X : ℝ) ^ (615 / 616 : ℝ) ≤ L1 * (X : ℝ) ^ (615 / 616 : ℝ) :=
        le_mul_of_one_le_left hX615_nn hL1_ge1
      have hterm1_L : 16 * L1 * (((M₁ : ℝ) * (R : ℝ)) ^ 2 / (Q : ℝ)) ≤
          32 * L1 * (X : ℝ) ^ (615 / 616 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hterm1 (by linarith : 0 ≤ 16 * L1)
        linarith only [this]
      linarith only [hbr1, hterm1_L, hterm2, hterm3, hterm4, hX_le_L1]
    have hsq_bound : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 ≤
        (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ)) ^ 2 := by
      have h1 : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 = (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 := by ring
      rw [h1]
      have h2 : (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 ≤
          (4 * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2) * L1 ^ 2 *
            (8 * (M₁ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
              128 * (R : ℝ) * (Q : ℝ) *
                (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                  64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                  800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) := by
        have hcast2M : ((2 * M₁ : ℕ) : ℝ) = 2 * (M₁ : ℝ) := by push_cast; ring
        rw [hcast2M] at hdisp
        rw [← hcancel]
        exact mul_le_mul_of_nonneg_left hdisp (by positivity)
      have h3 : (4 * (R : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff U_cut m) ^ 2) * L1 ^ 2 *
            (8 * (M₁ : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) +
              128 * (R : ℝ) * (Q : ℝ) *
                (32 * (((2 * M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2) / (X : ℝ)) +
                  64 * ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                  800 * Real.sqrt ((X : ℝ) * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) ≤
          16 * L1 ^ 5 * (127008 * L1 * (X : ℝ) ^ (615 / 616 : ℝ)) := by
        calc _ ≤ (16 * L1 ^ 5 * ((M₁ : ℝ) * (R : ℝ) / (Q : ℝ))) * _ :=
              mul_le_mul_of_nonneg_right hpref hinner_nn
          _ = 16 * L1 ^ 5 * (((M₁ : ℝ) * (R : ℝ) / (Q : ℝ)) * _) := by ring
          _ ≤ 16 * L1 ^ 5 * (127008 * L1 * (X : ℝ) ^ (615 / 616 : ℝ)) :=
              mul_le_mul_of_nonneg_left hbracket_le (by positivity)
      have h4 : 16 * L1 ^ 5 * (127008 * L1 * (X : ℝ) ^ (615 / 616 : ℝ)) ≤
          (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ)) ^ 2 := by
        have hsq_rhs : (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ)) ^ 2 =
            2250000 * (L1 ^ 6 * (X : ℝ) ^ (615 / 616 : ℝ)) := by
          rw [mul_pow, mul_pow, ← pow_mul, rpow_sq_eq_t117 hX_pos.le]
          norm_num; ring
        have hL6X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (615 / 616 : ℝ) := by positivity
        have hring : 16 * L1 ^ 5 * (127008 * L1 * (X : ℝ) ^ (615 / 616 : ℝ)) =
            2032128 * (L1 ^ 6 * (X : ℝ) ^ (615 / 616 : ℝ)) := by ring
        rw [hsq_rhs, hring]
        linarith only [hL6X_nn]
      exact h2.trans (h3.trans h4)
    have hnorm_bound : (1 / (H₀ : ℝ)) * S_norm ≤ 1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_bound
    exact hre_le.trans hnorm_bound
  · have hK_lt : K_hi < M₁ * R := lt_of_not_ge hMR_le
    have hZ_zero : ∀ h : ℕ, typeIIBlockZ U_cut M₁ R K_lo K_hi (X : ℝ) h = 0 := by
      intro h
      unfold typeIIBlockZ
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1 : M₁ ≤ m := (Finset.mem_Ico.mp hm).1
      have hemp : (Finset.Ico R (2 * R)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr hP
        have hr1 : R ≤ r := (Finset.mem_Ico.mp hr).1
        have hmr : K_hi < m * r := lt_of_lt_of_le hK_lt (Nat.mul_le_mul hm1 hr1)
        omega
      rw [hemp, Finset.sum_empty, mul_zero]
    have hsum0 : ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
        (1 / (h : ℝ)) * ‖typeIIBlockZ U_cut M₁ R K_lo K_hi (X : ℝ) h‖ = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by rw [hZ_zero h, norm_zero, mul_zero]
    rw [hsum0]
    positivity

private lemma abs_sum_vonMangoldt_fract_band_le_6_11
    (c₁ : ℕ → ℕ → ℕ → ℝ)
    (hvaughan_asym : ∀ {U_cut V_cut k : ℕ}, 1 ≤ U_cut → 1 ≤ V_cut → max U_cut V_cut < k →
      ArithmeticFunction.vonMangoldt k =
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
          (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) -
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
          c₁ U_cut V_cut mb.1) -
        (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
          vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2))
    (hc₁_le : ∀ U_cut V_cut m : ℕ, |c₁ U_cut V_cut m| ≤ Real.log (m : ℝ))
    (hdisp_typeII : ∀ {H₀ M₁ M₂ R K₁ K₂ Q : ℕ} {X B_max : ℝ} (α : ℕ → ℝ) (η : ℕ → ℂ) (β : ℕ → ℝ),
      1 ≤ H₀ → 5 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R → 1 ≤ Q → Q ≤ 2 * H₀ * R →
      0 < X → 0 ≤ B_max →
      (∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1) →
      (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max) →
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
                800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))))
    {X K_lo K_hi : ℕ} (hX : (2 : ℝ) ^ (80000 : ℝ) ≤ (X : ℝ))
    (hK_lo_lo : (X : ℝ) ^ (9 / 22 : ℝ) / 2 ≤ (K_lo : ℝ))
    (_hK_lo_hi : (K_lo : ℝ) ≤ (X : ℝ) ^ (9 / 22 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ)) (_hK_lt : K_lo < K_hi) :
    |∑ k ∈ Finset.Ioc K_lo K_hi,
      ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
      800000000 * (29568 : ℝ) ^ 6 * (X : ℝ) ^ (923 / 1848 : ℝ) := by
  obtain ⟨hX2, _, hJ_rpow, hV_rpow, hU_rpow, hK_rpow, h205, h119⟩ := rpow_bounds_of_two_pow_80000 hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set J : ℕ := Nat.floor ((X : ℝ) ^ (43 / 924 : ℝ))
  set U_cut : ℕ := Nat.floor ((X : ℝ) ^ (173 / 924 : ℝ))
  set V_cut : ℕ := Nat.floor ((X : ℝ) ^ (43 / 462 : ℝ))
  set Q : ℕ := V_cut
  have hJ_bd := floor_bounds_of_ge_t117 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (43 / 924 : ℝ))
  have hJ_ge2 : 2 ≤ J := by
    have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ_rpow]
    exact_mod_cast h1
  have hU_bd := floor_bounds_of_ge_t117 (by linarith only [hU_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ))
  have hU_ge4 : 4 ≤ U_cut := by
    have h1 : (4 : ℝ) ≤ (U_cut : ℝ) := by dsimp [U_cut]; linarith only [hU_bd.1, hU_rpow]
    exact_mod_cast h1
  have hV_bd := floor_bounds_of_ge_t117 (by linarith only [hV_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (43 / 462 : ℝ))
  have hV_ge4 : 4 ≤ V_cut := by
    have h1 : (4 : ℝ) ≤ (V_cut : ℝ) := by dsimp [V_cut]; linarith only [hV_bd.1, hV_rpow]
    exact_mod_cast h1
  have hUV_lt_K_lo : max U_cut V_cut < K_lo := by
    have hU_le_K : (U_cut : ℝ) < (K_lo : ℝ) := by
      have h1 : (X : ℝ) ^ (173 / 924 : ℝ) * 4 ≤ (X : ℝ) ^ (9 / 22 : ℝ) := by
        have ha : (X : ℝ) ^ (173 / 924 : ℝ) * 4 ≤
            (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ^ (205 / 924 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans (by norm_num) h205) (Real.rpow_nonneg hX_pos.le _)
        have hb : (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ^ (205 / 924 : ℝ) = (X : ℝ) ^ (9 / 22 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        linarith only [ha, hb]
      linarith only [hU_bd.2, hK_lo_lo, h1, hU_rpow]
    have hV_le_K : (V_cut : ℝ) < (K_lo : ℝ) := by
      have h1 : (V_cut : ℝ) ≤ (X : ℝ) ^ (173 / 924 : ℝ) :=
        hV_bd.2.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have h3 : (X : ℝ) ^ (173 / 924 : ℝ) * 4 ≤ (X : ℝ) ^ (9 / 22 : ℝ) := by
        have ha : (X : ℝ) ^ (173 / 924 : ℝ) * 4 ≤
            (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ^ (205 / 924 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans (by norm_num) h205) (Real.rpow_nonneg hX_pos.le _)
        have hb : (X : ℝ) ^ (173 / 924 : ℝ) * (X : ℝ) ^ (205 / 924 : ℝ) = (X : ℝ) ^ (9 / 22 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        linarith only [ha, hb]
      linarith only [h1, hK_lo_lo, h3, hU_rpow]
    have hU_nat : U_cut < K_lo := by exact_mod_cast hU_le_K
    have hV_nat : V_cut < K_lo := by exact_mod_cast hV_le_K
    exact max_lt hU_nat hV_nat
  set S_band : Finset ℕ := Finset.Ioc K_lo K_hi
  have hsaw := abs_sum_mul_fract_sub_half_le_trig_sum S_band ArithmeticFunction.vonMangoldt
    (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (fun k ↦ (X : ℝ) / (k : ℝ)) hJ_ge2
  have hmain_err :
      200 * ((∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k) / (J : ℝ)) ≤
        2400 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    have hsub : S_band ⊆ Finset.Icc 2 K_hi := by
      intro k hk
      simp only [S_band, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      have : 2 ≤ K_lo := by
        have h1 : (2 : ℝ) ≤ (K_lo : ℝ) := by linarith only [hK_lo_lo, hK_rpow]
        exact_mod_cast h1
      omega
    have hsumΛ : ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k ≤ 6 * (K_hi : ℝ) := by
      calc ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k
          ≤ ∑ k ∈ Finset.Icc 2 K_hi, ArithmeticFunction.vonMangoldt k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ 6 * (K_hi : ℝ) := sum_vonMangoldt_Icc_two_le_t117 K_hi
    have hS_6 : ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k ≤ 6 * (X : ℝ) ^ (6 / 11 : ℝ) := by
      linarith only [hsumΛ, hK_hi]
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    have hdiv : (∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k) / (J : ℝ) ≤
        (6 * (X : ℝ) ^ (6 / 11 : ℝ)) / ((X : ℝ) ^ (43 / 924 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hS_6 hJ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_bd.1)
    have hEq : (6 * (X : ℝ) ^ (6 / 11 : ℝ)) / ((X : ℝ) ^ (43 / 924 : ℝ) / 2) =
        12 * (X : ℝ) ^ (461 / 924 : ℝ) := by
      rw [show (6 * (X : ℝ) ^ (6 / 11 : ℝ)) / ((X : ℝ) ^ (43 / 924 : ℝ) / 2) =
          12 * ((X : ℝ) ^ (6 / 11 : ℝ) / (X : ℝ) ^ (43 / 924 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have hpow : (X : ℝ) ^ (461 / 924 : ℝ) ≤ (X : ℝ) ^ (615 / 1232 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hdiv, hEq, hpow]
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hv_split : ∀ h ∈ Finset.Icc 1 (2 * J),
      ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
        Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
      ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
          (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ +
      ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
          ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ +
      ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
          ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ := by
    intro h _
    set y : ℝ := (h : ℝ) * (X : ℝ)
    have hv_sum :
        (∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))) =
          (∑ k ∈ S_band,
            ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
              (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_band,
            ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
              ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_band,
            ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
              ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_gt : max U_cut V_cut < k := lt_trans hUV_lt_K_lo (Finset.mem_Ioc.mp hk).1
      have hk_v := hvaughan_asym (by omega : 1 ≤ U_cut) (by omega : 1 ≤ V_cut) hk_gt
      have hk_C : (ArithmeticFunction.vonMangoldt k : ℂ) =
          ((∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
            (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) -
          ((∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
            c₁ U_cut V_cut mb.1 : ℝ) : ℂ) -
          ((∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
            vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) := by
        rw [hk_v]; push_cast; rfl
      rw [hk_C, show (h : ℝ) * ((X : ℝ) / (k : ℝ)) = y / (k : ℝ) by dsimp [y]; ring]
      simp_rw [sub_mul, Complex.ofReal_sum, Finset.sum_mul]
    rw [hv_sum]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hI1_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
          (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
        320000 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
          (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
          80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
      intro h hh
      have hh_mem := Finset.mem_Icc.mp hh
      have hy_lo : (X : ℝ) ≤ (h : ℝ) * (X : ℝ) := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
        nlinarith only [hh1, hX_pos]
      have hy_hi : (h : ℝ) * (X : ℝ) ≤ 2 * (X : ℝ) ^ (967 / 924 : ℝ) := by
        have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
        have h1 : (h : ℝ) * (X : ℝ) ≤ (2 * (X : ℝ) ^ (43 / 924 : ℝ)) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right (hh2.trans (by linarith only [hJ_bd.2])) hX_pos.le
        have h2 : (2 * (X : ℝ) ^ (43 / 924 : ℝ)) * (X : ℝ) = 2 * (X : ℝ) ^ (967 / 924 : ℝ) := by
          rw [mul_assoc, show (X : ℝ) ^ (43 / 924 : ℝ) * (X : ℝ) =
              (X : ℝ) ^ (43 / 924 : ℝ) * (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hX_pos]
          norm_num
        exact h1.trans h2.le
      exact norm_sum_I_one_band_le_6_11 hX2 h205 hK_hi hK_lo_lo hU_bd.2 (by omega) hy_lo hy_hi
    have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
      have h1 := sum_inv_Icc_one_le_t117 (by omega : 1 ≤ 2 * J)
      have hJ_le_X : 2 * J ≤ 2 * X := by
        have h1' : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (43 / 924 : ℝ) ≤ 1)).trans
            (by rw [Real.rpow_one]))
        have : J ≤ X := by exact_mod_cast h1'
        omega
      have h2 : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) (by exact_mod_cast hJ_le_X)
      have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) hX_pos.ne'
      have h1' : ∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log ((2 * J : ℕ) : ℝ) := h1
      linarith only [h1', h2, hlog2, Real.log_two_lt_d9, hL1_ge1]
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * (80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ)) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * L1) * (80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ)) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 320000 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) := by ring
  have hI2_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
          ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
        320000 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
          ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
          80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
      intro h hh
      have hh_mem := Finset.mem_Icc.mp hh
      have hy_lo : (X : ℝ) ≤ (h : ℝ) * (X : ℝ) := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
        nlinarith only [hh1, hX_pos]
      have hy_hi : (h : ℝ) * (X : ℝ) ≤ 2 * (X : ℝ) ^ (967 / 924 : ℝ) := by
        have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
        have h1 : (h : ℝ) * (X : ℝ) ≤ (2 * (X : ℝ) ^ (43 / 924 : ℝ)) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right (hh2.trans (by linarith only [hJ_bd.2])) hX_pos.le
        have h2 : (2 * (X : ℝ) ^ (43 / 924 : ℝ)) * (X : ℝ) = 2 * (X : ℝ) ^ (967 / 924 : ℝ) := by
          rw [mul_assoc, show (X : ℝ) ^ (43 / 924 : ℝ) * (X : ℝ) =
              (X : ℝ) ^ (43 / 924 : ℝ) * (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hX_pos]
          norm_num
        exact h1.trans h2.le
      exact norm_sum_I_two_band_le_6_11 c₁ hc₁_le hX2 h119 hK_hi hK_lo_lo hU_bd.2 hV_bd.2
        (by omega) (by omega) hy_lo hy_hi
    have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
      have h1 := sum_inv_Icc_one_le_t117 (by omega : 1 ≤ 2 * J)
      have hJ_le_X : 2 * J ≤ 2 * X := by
        have h1' : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (43 / 924 : ℝ) ≤ 1)).trans
            (by rw [Real.rpow_one]))
        have : J ≤ X := by exact_mod_cast h1'
        omega
      have h2 : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) (by exact_mod_cast hJ_le_X)
      have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
        Real.log_mul (by norm_num) hX_pos.ne'
      have h1' : ∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log ((2 * J : ℕ) : ℝ) := h1
      linarith only [h1', h2, hlog2, Real.log_two_lt_d9, hL1_ge1]
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * (80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ)) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * L1) * (80000 * L1 ^ 2 * (X : ℝ) ^ (615 / 1232 : ℝ)) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 320000 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) := by ring
  have hII_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
          ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
        12000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    set A₀ : ℕ := U_cut + 1
    set B₀ : ℕ := V_cut + 1
    set L_K : ℕ := Nat.log 2 K_hi + 1
    set L_H : ℕ := Nat.log 2 (2 * J) + 1
    set M_top : ℕ := 2 ^ L_K * A₀
    set R_top : ℕ := 2 ^ L_K * B₀
    have hK_lt_Mtop : K_hi < M_top := by
      have h1 : K_hi < 2 ^ L_K := Nat.lt_pow_succ_log_self (by norm_num) K_hi
      have h2 : 2 ^ L_K ≤ 2 ^ L_K * A₀ := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hK_lt_Rtop : K_hi < R_top := by
      have h1 : K_hi < 2 ^ L_K := Nat.lt_pow_succ_log_self (by norm_num) K_hi
      have h2 : 2 ^ L_K ≤ 2 ^ L_K * B₀ := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hbij : ∀ h : ℕ,
        (∑ k ∈ S_band,
          ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
            ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))) =
          ∑ m ∈ Finset.Ico A₀ M_top,
            (vaughanTypeIICoeff U_cut m : ℂ) *
              ∑ r ∈ (Finset.Ico B₀ R_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                (ArithmeticFunction.vonMangoldt r : ℂ) *
                  Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
      intro h
      have hrhs_pull :
          (∑ m ∈ Finset.Ico A₀ M_top,
            (vaughanTypeIICoeff U_cut m : ℂ) *
              ∑ r ∈ (Finset.Ico B₀ R_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                (ArithmeticFunction.vonMangoldt r : ℂ) *
                  Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Ico A₀ M_top,
            ∑ r ∈ (Finset.Ico B₀ R_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
              (vaughanTypeIICoeff U_cut m : ℂ) *
                ((ArithmeticFunction.vonMangoldt r : ℂ) *
                  Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
      rw [hrhs_pull, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
        (fun z _ ↦ ⟨z.1 * z.2, (z.1, z.2)⟩)
        (fun x hx ↦ ?_)
        (fun z hz ↦ ?_)
        (fun x hx ↦ ?_)
        (fun z hz ↦ ?_)
        (fun x hx ↦ ?_)
      · simp only [Finset.mem_sigma, S_band, Finset.mem_Ioc, Finset.mem_filter,
          Nat.mem_divisorsAntidiagonal] at hx
        rcases hx with ⟨⟨hK, hS_k⟩, ⟨hmul, _⟩, hU_1, hV_2⟩
        have hm_le_k : x.2.1 ≤ x.1 := by rw [← hmul]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hr_le_k : x.2.2 ≤ x.1 := by rw [← hmul]; exact Nat.le_mul_of_pos_left _ (by omega)
        have hK_lt' : K_lo < x.2.1 * x.2.2 := by rw [hmul]; exact hK
        have hS_le : x.2.1 * x.2.2 ≤ K_hi := by rw [hmul]; exact hS_k
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, hK_lt', hS_le⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hz
        rcases hz with ⟨⟨hmA, _⟩, ⟨⟨hrB, _⟩, hK_lt', hS_le⟩⟩
        have hne : z.1 * z.2 ≠ 0 := by omega
        simp only [Finset.mem_sigma, S_band, Finset.mem_Ioc, Finset.mem_filter,
          Nat.mem_divisorsAntidiagonal]
        exact ⟨⟨hK_lt', hS_le⟩, ⟨by simp [hne], by omega, by omega⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
        ext <;> simp [hx.2.1.1]
      · simp
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
        rw [hx.2.1.1, mul_comm (h : ℝ) (X : ℝ), Complex.ofReal_mul, mul_assoc]
    have hsplit_mr : ∀ h : ℕ,
        ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
          ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
          ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K,
            ‖typeIIBlockZ U_cut (2 ^ a * A₀) (2 ^ b * B₀) K_lo K_hi (X : ℝ) h‖ := by
      intro h
      rw [hbij h]
      let f_mr : ℕ → ℕ → ℂ := fun m r ↦
        if K_lo < m * r ∧ m * r ≤ K_hi then
          (vaughanTypeIICoeff U_cut m : ℂ) *
            ((ArithmeticFunction.vonMangoldt r : ℂ) *
              Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ)))
        else 0
      have hrewrite :
          (∑ m ∈ Finset.Ico A₀ M_top,
            (vaughanTypeIICoeff U_cut m : ℂ) *
              ∑ r ∈ (Finset.Ico B₀ R_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                (ArithmeticFunction.vonMangoldt r : ℂ) *
                  Andrica.Vendor.e ((X : ℝ) * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
            ∑ m ∈ Finset.Ico A₀ (2 ^ L_K * A₀), ∑ r ∈ Finset.Ico B₀ (2 ^ L_K * B₀), f_mr m r := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [hrewrite, sum_Ico_pure_dyadic_complex A₀ L_K (fun m ↦ ∑ r ∈ Finset.Ico B₀ (2 ^ L_K * B₀), f_mr m r)]
      have hinner : ∀ a ∈ Finset.range L_K,
          (∑ m ∈ Finset.Ico (2 ^ a * A₀) (2 ^ (a + 1) * A₀),
            ∑ r ∈ Finset.Ico B₀ (2 ^ L_K * B₀), f_mr m r) =
            ∑ b ∈ Finset.range L_K,
              typeIIBlockZ U_cut (2 ^ a * A₀) (2 ^ b * B₀) K_lo K_hi (X : ℝ) h := by
        intro a _
        have h1 : ∀ m : ℕ,
            (∑ r ∈ Finset.Ico B₀ (2 ^ L_K * B₀), f_mr m r) =
              ∑ b ∈ Finset.range L_K,
                ∑ r ∈ Finset.Ico (2 ^ b * B₀) (2 ^ (b + 1) * B₀), f_mr m r :=
          fun m ↦ sum_Ico_pure_dyadic_complex B₀ L_K (f_mr m)
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        unfold typeIIBlockZ
        rw [show 2 * (2 ^ a * A₀) = 2 ^ (a + 1) * A₀ by ring]
        rw [show 2 * (2 ^ b * B₀) = 2 ^ (b + 1) * B₀ by ring]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_congr rfl hinner]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    have h2J_lt : 2 * J < 2 ^ L_H * 1 := by
      rw [mul_one]
      exact Nat.lt_pow_succ_log_self (by norm_num) (2 * J)
    have hIcc_H : Finset.Icc 1 (2 * J) = (Finset.Ico 1 (2 ^ L_H * 1)).filter (· ≤ 2 * J) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
      omega
    have hstep_h :
        ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
            ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
          ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
            ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
              (1 / (h : ℝ)) * ‖typeIIBlockZ U_cut (2 ^ a * A₀) (2 ^ b * B₀) K_lo K_hi (X : ℝ) h‖ := by
      have h1 :
          ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
            ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
              ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ ≤
            ∑ h ∈ Finset.Icc 1 (2 * J),
              ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K,
                (1 / (h : ℝ)) * ‖typeIIBlockZ U_cut (2 ^ a * A₀) (2 ^ b * B₀) K_lo K_hi (X : ℝ) h‖ := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hm := mul_le_mul_of_nonneg_left (hsplit_mr h) (by positivity : 0 ≤ (1 / (h : ℝ)))
        simp_rw [Finset.mul_sum] at hm
        exact hm
      refine h1.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hIcc_H, Finset.sum_filter, sum_Ico_pure_dyadic_real 1 L_H]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [mul_one, show 2 ^ (c + 1) = 2 * 2 ^ c by ring, Finset.sum_filter]
    have hblock_all : ∀ a ∈ Finset.range L_K, ∀ b ∈ Finset.range L_K, ∀ c ∈ Finset.range L_H,
        ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
          (1 / (h : ℝ)) * ‖typeIIBlockZ U_cut (2 ^ a * A₀) (2 ^ b * B₀) K_lo K_hi (X : ℝ) h‖ ≤
          1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
      intro a _ b _ c _
      set M₁ : ℕ := 2 ^ a * A₀
      set R : ℕ := 2 ^ b * B₀
      set H₀ : ℕ := 2 ^ c
      have hH₀ : 1 ≤ H₀ := Nat.one_le_pow c 2 (by norm_num)
      have hA_le_M : A₀ ≤ M₁ := Nat.le_mul_of_pos_left A₀ (Nat.one_le_pow a 2 (by norm_num))
      have hB_le_R : B₀ ≤ R := Nat.le_mul_of_pos_left B₀ (Nat.one_le_pow b 2 (by norm_num))
      have hM₁5 : 5 ≤ M₁ := by omega
      have hR1 : 1 ≤ R := by omega
      have hM₁_lo : (X : ℝ) ^ (173 / 924 : ℝ) ≤ (M₁ : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (173 / 924 : ℝ))
        have hA_R : (A₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hA_le_M
        have hU1_R : (A₀ : ℝ) = (U_cut : ℝ) + 1 := by dsimp [A₀]; push_cast; ring
        linarith only [hlt, hA_R, hU1_R]
      have hQR : Q ≤ R := by dsimp [Q, B₀] at hB_le_R ⊢; omega
      exact norm_sum_typeII_block_6_11 hdisp_typeII hX1 hH₀ hM₁5 hR1 (by omega) hU_bd.2
        hM₁_lo (by omega) hV_bd.1 hV_bd.2 hQR hK_hi
    have hK_le_2X : K_hi ≤ 2 * X := by
      have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (6 / 11 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      have hK_le_X : K_hi ≤ X := by exact_mod_cast h1
      omega
    have hJ_le_X : J ≤ X := by
      have h1 : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (43 / 924 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hLK_le : (L_K : ℝ) ≤ 2 * L1 := by
      have hlog_mono : Nat.log 2 K_hi ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hK_le_2X
      have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have hnat : L_K ≤ Nat.log 2 X + 2 := by dsimp [L_K]; omega
      have hR : (L_K : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
      have hnat_log := nat_log_two_le_two_mul_log_t117 (by omega : 1 ≤ X)
      linarith only [hR, hnat_log]
    have hLH_le : (L_H : ℝ) ≤ 2 * L1 := by
      have hlog_mono : Nat.log 2 (2 * J) ≤ Nat.log 2 (2 * X) :=
        Nat.log_mono_right (by omega : 2 * J ≤ 2 * X)
      have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have hnat : L_H ≤ Nat.log 2 X + 2 := by dsimp [L_H]; omega
      have hR : (L_H : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
      have hnat_log := nat_log_two_le_two_mul_log_t117 (by omega : 1 ≤ X)
      linarith only [hR, hnat_log]
    have hsum_blocks :
        (∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
          ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
            (1 / (h : ℝ)) * ‖typeIIBlockZ U_cut (2 ^ a * A₀) (2 ^ b * B₀) K_lo K_hi (X : ℝ) h‖) ≤
          (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ)) := by
      have h1 :
          (∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
            ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
              (1 / (h : ℝ)) * ‖typeIIBlockZ U_cut (2 ^ a * A₀) (2 ^ b * B₀) K_lo K_hi (X : ℝ) h‖) ≤
            ∑ _a ∈ Finset.range L_K, ∑ _b ∈ Finset.range L_K, ∑ _c ∈ Finset.range L_H,
              (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ)) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun c hc ↦
          hblock_all a ha b hb c hc
      refine h1.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hfinal_blocks :
        (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ)) ≤
          12000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
      have hmul : (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) ≤ (2 * L1) * (2 * L1) * (2 * L1) :=
        mul_le_mul (mul_le_mul hLK_le hLK_le (Nat.cast_nonneg _) (by positivity))
          hLH_le (Nat.cast_nonneg _) (by positivity)
      calc (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ))
          ≤ ((2 * L1) * (2 * L1) * (2 * L1)) * (1500 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ)) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 12000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by ring
    exact hstep_h.trans (hsum_blocks.trans hfinal_blocks)
  have htrig_tot :
      1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
        792000000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    have hsum_le :
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
            Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
          320000 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) +
          320000 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) +
          12000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
      have h1 :
          ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
              Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
            ∑ h ∈ Finset.Icc 1 (2 * J),
              ((1 / (h : ℝ)) *
                ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
                  (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ +
               (1 / (h : ℝ)) *
                ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
                  ((c₁ U_cut V_cut mb.1 : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖ +
               (1 / (h : ℝ)) *
                ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
                  ((vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * (X : ℝ)) / (k : ℝ))‖) := by
        refine Finset.sum_le_sum fun h hh ↦ ?_
        have hsp := mul_le_mul_of_nonneg_left (hv_split h hh) (by positivity : 0 ≤ (1 / (h : ℝ)))
        linarith only [hsp]
      simp_rw [Finset.sum_add_distrib] at h1
      exact h1.trans (add_le_add (add_le_add hI1_sum hI2_sum) hII_sum)
    have hL3_le_6 : L1 ^ 3 ≤ L1 ^ 6 := pow_le_pow_right₀ hL1_ge1 (by omega)
    have hX615_nn : 0 ≤ (X : ℝ) ^ (615 / 1232 : ℝ) := Real.rpow_nonneg hX_pos.le _
    have h3_eq : 320000 * L1 ^ 3 * (X : ℝ) ^ (615 / 1232 : ℝ) ≤
        320000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by gcongr
    have htot :
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
            Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
          652000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
      linarith only [hsum_le, h3_eq]
    have hL6X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by positivity
    linarith only [htot, hL6X_nn]
  have hL1_6_le : L1 ^ 6 ≤ (29568 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 3696 : ℝ) := by
    have hlog := one_add_log_le_rpow_29568 hX1
    have h6 : L1 ^ 6 ≤ (29568 * (X : ℝ) ^ (1 / 29568 : ℝ)) ^ 6 := by
      change (1 + Real.log (X : ℝ)) ^ 6 ≤ _
      gcongr
    have hpow : (29568 * (X : ℝ) ^ (1 / 29568 : ℝ)) ^ 6 =
        (29568 : ℝ) ^ 6 * (X : ℝ) ^ (6 / 29568 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 29568 : ℝ)), ← Real.rpow_mul hX_pos.le]
      norm_num
    have hexp : (X : ℝ) ^ (6 / 29568 : ℝ) ≤ (X : ℝ) ^ (1 / 3696 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h29_nn : (0 : ℝ) ≤ (29568 : ℝ) ^ 6 := by positivity
    calc L1 ^ 6 ≤ (29568 : ℝ) ^ 6 * (X : ℝ) ^ (6 / 29568 : ℝ) := by linarith only [h6, hpow]
      _ ≤ (29568 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 3696 : ℝ) := mul_le_mul_of_nonneg_left hexp h29_nn
  have htot_L1 :
      |∑ k ∈ S_band,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        800000000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := by
    have htri_tot := hsaw.trans (add_le_add hmain_err htrig_tot)
    have hX615_nn : 0 ≤ (X : ℝ) ^ (615 / 1232 : ℝ) := Real.rpow_nonneg hX_pos.le _
    have h1_le_L6 : 1 ≤ L1 ^ 6 := one_le_pow₀ hL1_ge1
    have hX_le_L6 : (X : ℝ) ^ (615 / 1232 : ℝ) ≤ L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) :=
      le_mul_of_one_le_left hX615_nn h1_le_L6
    have hL6_X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := mul_nonneg (by linarith) hX615_nn
    linarith only [htri_tot, hX_le_L6, hL6_X_nn]
  have hprod_exp : (X : ℝ) ^ (1 / 3696 : ℝ) * (X : ℝ) ^ (615 / 1232 : ℝ) =
      (X : ℝ) ^ (923 / 1848 : ℝ) := by
    rw [← Real.rpow_add hX_pos]
    norm_num
  calc |∑ k ∈ S_band,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)|
      ≤ 800000000 * L1 ^ 6 * (X : ℝ) ^ (615 / 1232 : ℝ) := htot_L1
    _ ≤ 800000000 * ((29568 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 3696 : ℝ)) * (X : ℝ) ^ (615 / 1232 : ℝ) := by
        gcongr
    _ = 800000000 * (29568 : ℝ) ^ 6 * ((X : ℝ) ^ (1 / 3696 : ℝ) * (X : ℝ) ^ (615 / 1232 : ℝ)) := by
        ring
    _ = 800000000 * (29568 : ℝ) ^ 6 * (X : ℝ) ^ (923 / 1848 : ℝ) := by
        rw [hprod_exp]

private lemma abs_sum_vonMangoldt_fract_Icc_two_le_three_mul {X K : ℕ} :
    |∑ k ∈ Finset.Icc 2 K,
      ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
      3 * (K : ℝ) := by
  have h1 :
      |∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        ∑ k ∈ Finset.Icc 2 K, (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hfr0 : 0 ≤ Int.fract ((X : ℝ) / (k : ℝ)) := Int.fract_nonneg _
    have hfr1 : Int.fract ((X : ℝ) / (k : ℝ)) < 1 := Int.fract_lt_one _
    have habs : |Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right habs ArithmeticFunction.vonMangoldt_nonneg
  rw [← Finset.mul_sum] at h1
  have h2 := sum_vonMangoldt_Icc_two_le_t117 K
  linarith only [h1, h2]

/-- **T117.1 (Universal Single-Endpoint `O(X^{923/1848})` Von Mangoldt Sawtooth Bound Up To `⌊X^{6/11}⌋`)**:
Given asymmetric Vaughan (`T116.1`–`T116.2`) and `(h, r)`-dispersed Type II (`T116.5` with complex `η : ℕ → ℂ`),
bounds `|∑_{k=2}^{⌊X^{6/11}⌋} Λ(k) (fract(X / k) - 1/2)| ≤ C * X ^ (923 / 1848)` for **every** `1 ≤ X : ℕ`! -/
theorem exists_abs_sum_vonMangoldt_fract_six_elevenths_of_dispersed
    (c₁ : ℕ → ℕ → ℕ → ℝ)
    (hvaughan_asym : ∀ {U_cut V_cut k : ℕ}, 1 ≤ U_cut → 1 ≤ V_cut → max U_cut V_cut < k →
      ArithmeticFunction.vonMangoldt k =
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ U_cut),
          (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) -
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ U_cut * V_cut),
          c₁ U_cut V_cut mb.1) -
        (∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ U_cut < mr.1 ∧ V_cut < mr.2),
          vaughanTypeIICoeff U_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2))
    (hc₁_le : ∀ U_cut V_cut m : ℕ, |c₁ U_cut V_cut m| ≤ Real.log (m : ℝ))
    (hdisp_typeII : ∀ {H₀ M₁ M₂ R K₁ K₂ Q : ℕ} {X B_max : ℝ} (α : ℕ → ℝ) (η : ℕ → ℂ) (β : ℕ → ℝ),
      1 ≤ H₀ → 5 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      1 ≤ R → 1 ≤ Q → Q ≤ 2 * H₀ * R →
      0 < X → 0 ≤ B_max →
      (∀ h ∈ Finset.Ico H₀ (2 * H₀), ‖η h‖ ≤ 1) →
      (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ B_max) →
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
                800 * Real.sqrt (X * (Q : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (923 / 1848 : ℝ) := by
  set X₀ : ℝ := (2 : ℝ) ^ (80000 : ℝ)
  set C₁ : ℝ := 800000000 * (29568 : ℝ) ^ 6
  set C : ℝ := max (3 * X₀ ^ (85 / 1848 : ℝ)) (3 + C₁)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun X hX1_nat K hK_le ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_nat
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hX923_nn : 0 ≤ (X : ℝ) ^ (923 / 1848 : ℝ) := Real.rpow_nonneg hX_pos.le _
  by_cases hX_big : X₀ ≤ (X : ℝ)
  · obtain ⟨_, _, _, _, _, hK_rpow, _, _⟩ := rpow_bounds_of_two_pow_80000 hX_big
    set K_lo : ℕ := Nat.floor ((X : ℝ) ^ (9 / 22 : ℝ))
    have hK_lo_bd := floor_bounds_of_ge_t117 (by linarith only [hK_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (9 / 22 : ℝ))
    have hK_lo_ge2 : 2 ≤ K_lo := by
      have : (2 : ℝ) ≤ (K_lo : ℝ) := by linarith only [hK_lo_bd.1, hK_rpow]
      exact_mod_cast this
    by_cases hK_split : K ≤ K_lo
    · have h1 : |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          3 * (K : ℝ) := abs_sum_vonMangoldt_fract_Icc_two_le_three_mul
      have h2 : (K : ℝ) ≤ (X : ℝ) ^ (9 / 22 : ℝ) :=
        (by exact_mod_cast hK_split : (K : ℝ) ≤ (K_lo : ℝ)).trans hK_lo_bd.2
      have h3 : (X : ℝ) ^ (9 / 22 : ℝ) ≤ (X : ℝ) ^ (923 / 1848 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hC_ge : 3 ≤ C := le_trans (by linarith [show (0 : ℝ) ≤ C₁ by positivity]) (le_max_right _ _)
      calc |∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)|
          ≤ 3 * (X : ℝ) ^ (923 / 1848 : ℝ) := by linarith only [h1, h2, h3]
        _ ≤ C * (X : ℝ) ^ (923 / 1848 : ℝ) := mul_le_mul_of_nonneg_right hC_ge hX923_nn
    · have hK_lt : K_lo < K := lt_of_not_ge hK_split
      have hsplit_set : Finset.Icc 2 K = Finset.Icc 2 K_lo ∪ Finset.Ioc K_lo K := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 2 K_lo) (Finset.Ioc K_lo K) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
        omega
      rw [hsplit_set, Finset.sum_union hdisj]
      have hlo_bd : |∑ k ∈ Finset.Icc 2 K_lo,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          3 * (X : ℝ) ^ (923 / 1848 : ℝ) := by
        have h1 := abs_sum_vonMangoldt_fract_Icc_two_le_three_mul (X := X) (K := K_lo)
        have h2 : (X : ℝ) ^ (9 / 22 : ℝ) ≤ (X : ℝ) ^ (923 / 1848 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        linarith only [h1, hK_lo_bd.2, h2]
      have hband_bd := abs_sum_vonMangoldt_fract_band_le_6_11 c₁ hvaughan_asym hc₁_le hdisp_typeII
        hX_big hK_lo_bd.1 hK_lo_bd.2 hK_le hK_lt
      calc |∑ k ∈ Finset.Icc 2 K_lo,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2) +
            ∑ k ∈ Finset.Ioc K_lo K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)|
          ≤ |∑ k ∈ Finset.Icc 2 K_lo,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| +
            |∑ k ∈ Finset.Ioc K_lo K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| :=
            abs_add_le _ _
        _ ≤ (3 + C₁) * (X : ℝ) ^ (923 / 1848 : ℝ) := by
            dsimp [C₁]; linarith only [hlo_bd, hband_bd]
        _ ≤ C * (X : ℝ) ^ (923 / 1848 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hX923_nn
  · have hX_lt : (X : ℝ) < X₀ := lt_of_not_ge hX_big
    have h1 := abs_sum_vonMangoldt_fract_Icc_two_le_three_mul (X := X) (K := K)
    have hpow_split : (X : ℝ) ^ (6 / 11 : ℝ) =
        (X : ℝ) ^ (85 / 1848 : ℝ) * (X : ℝ) ^ (923 / 1848 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX_rpow : (X : ℝ) ^ (85 / 1848 : ℝ) ≤ X₀ ^ (85 / 1848 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le hX_lt.le (by norm_num)
    have hC_le : 3 * X₀ ^ (85 / 1848 : ℝ) ≤ C := le_max_left _ _
    calc |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)|
        ≤ 3 * (K : ℝ) := h1
      _ ≤ 3 * (X : ℝ) ^ (6 / 11 : ℝ) := by linarith only [hK_le]
      _ = 3 * ((X : ℝ) ^ (85 / 1848 : ℝ) * (X : ℝ) ^ (923 / 1848 : ℝ)) := by rw [hpow_split]
      _ = (3 * (X : ℝ) ^ (85 / 1848 : ℝ)) * (X : ℝ) ^ (923 / 1848 : ℝ) := by ring
      _ ≤ (3 * X₀ ^ (85 / 1848 : ℝ)) * (X : ℝ) ^ (923 / 1848 : ℝ) := by gcongr
      _ ≤ C * (X : ℝ) ^ (923 / 1848 : ℝ) := mul_le_mul_of_nonneg_right hC_le hX923_nn

/-- **T117.2 (Universal Two-Endpoint Fractional Von Mangoldt Bound Up To `⌊L^{6/11}⌋`)**:
For any `1 ≤ L ≤ U ≤ 2 * L` and any `K ≤ ⌊L^{6/11}⌋` (including `K = ⌊L^{53/100}⌋` for `T115` AND `K = ⌊p_n^{6/11}⌋`!),
`|∑_{k=2}^K Λ(k) ((U % k - L % k) / k)| ≤ C * L ^ (923 / 1848)`. -/
theorem exists_abs_vonMangoldtFracSum_Ioc_six_elevenths_of_single
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (923 / 1848 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ L U K : ℕ, 1 ≤ L → L ≤ U → U ≤ 2 * L →
      (K : ℝ) ≤ (L : ℝ) ^ (6 / 11 : ℝ) →
      |∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k *
          ((((U % k : ℕ) : ℝ) - ((L % k : ℕ) : ℝ)) / (k : ℝ))| ≤
        C * (L : ℝ) ^ (923 / 1848 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hsingle
  refine ⟨3 * C₀, by positivity, fun L U K hL1 hLU hU2L hK_le ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hU1 : 1 ≤ U := le_trans hL1 hLU
  have hK_le_U : (K : ℝ) ≤ (U : ℝ) ^ (6 / 11 : ℝ) :=
    hK_le.trans (Real.rpow_le_rpow hL_pos.le (by exact_mod_cast hLU) (by norm_num))
  have heq :
      (∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k *
          ((((U % k : ℕ) : ℝ) - ((L % k : ℕ) : ℝ)) / (k : ℝ))) =
        (∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
        (∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((L : ℝ) / (k : ℝ)) - 1 / 2)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
    ring
  have hbd_U := hC₀ U hU1 K hK_le_U
  have hbd_L := hC₀ L hL1 K hK_le
  have hU_rpow : (U : ℝ) ^ (923 / 1848 : ℝ) ≤ 2 * (L : ℝ) ^ (923 / 1848 : ℝ) := by
    calc (U : ℝ) ^ (923 / 1848 : ℝ)
        ≤ (2 * (L : ℝ)) ^ (923 / 1848 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU2L) (by norm_num)
      _ = (2 : ℝ) ^ (923 / 1848 : ℝ) * (L : ℝ) ^ (923 / 1848 : ℝ) :=
          Real.mul_rpow (by norm_num) hL_pos.le
      _ ≤ 2 * (L : ℝ) ^ (923 / 1848 : ℝ) := by
          have h2_le : (2 : ℝ) ^ (923 / 1848 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2_le
          exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hL_pos.le _)
  rw [heq]
  calc |(∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
        (∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((L : ℝ) / (k : ℝ)) - 1 / 2))|
      ≤ |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)| +
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((L : ℝ) / (k : ℝ)) - 1 / 2)| :=
        abs_sub _ _
    _ ≤ C₀ * (U : ℝ) ^ (923 / 1848 : ℝ) + C₀ * (L : ℝ) ^ (923 / 1848 : ℝ) :=
        add_le_add hbd_U hbd_L
    _ ≤ C₀ * (2 * (L : ℝ) ^ (923 / 1848 : ℝ)) + C₀ * (L : ℝ) ^ (923 / 1848 : ℝ) := by
        gcongr
    _ = 3 * C₀ * (L : ℝ) ^ (923 / 1848 : ℝ) := by ring

private lemma psi_Ioc_sub_t117 {a b : ℕ} (hab : a ≤ b) :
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

private lemma abs_six_elevenths_cofactor_sum_sub_chebyshevPsiRemainder_le {n : ℕ}
    (hp : (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ)) :
    |(∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ))))| ≤
      1000 * (nthPrime n : ℝ) ^ (61 / 1100 : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K := Nat.floor ((p : ℝ) ^ (6 / 11 : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hp_1_22 : (16 : ℝ) ≤ (p : ℝ) ^ (1 / 22 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 22)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (50 / 11 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 50 / 11)
    linarith
  have hp_sqrt_ge16 : (16 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (50 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 50)
    linarith
  have hp_6_11_eq : (p : ℝ) ^ (6 / 11 : ℝ) = (p : ℝ) ^ (1 / 22 : ℝ) * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    norm_num
  have hp_6_11_ge : 16 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (6 / 11 : ℝ) := by
    rw [hp_6_11_eq]
    exact mul_le_mul_of_nonneg_right hp_1_22 (Real.sqrt_nonneg _)
  have hH_le_R : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hH_def : (H : ℝ) = 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      unfold H andricaSpan
      push_cast
      rfl
    linarith
  have hH_lt_K : H < K := by
    have hlt_fl : (p : ℝ) ^ (6 / 11 : ℝ) - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (6 / 11 : ℝ))
      linarith
    have hR : (H : ℝ) < (K : ℝ) := by linarith
    exact Nat.cast_lt.mp hR
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hK_pos : 0 < K := by omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpow : (K : ℝ) ≤ (p : ℝ) ^ (6 / 11 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hU_eq : U = p + H := by
    change counterexampleUpper n = nthPrime n + andricaSpan n
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hp_div_le_U_div : p / K ≤ U / K := Nat.div_le_div_right hp_le_U
  have hU_div_le : U / K ≤ p / K + 1 := by
    have hp_lt : p < K * (p / K + 1) := Nat.lt_mul_div_succ p hK_pos
    have hU_lt : U < (p / K + 2) * K := by
      have : U < p + K := by omega
      nlinarith
    have hdiv_lt : U / K < p / K + 2 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hU_lt
    omega
  have hp_div_K_ge2 : 2 ≤ p / K := by
    have hp5_11_ge : (16 : ℝ) ≤ (p : ℝ) ^ (5 / 11 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 5 / 11)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (500 / 11 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 500 / 11)
      linarith
    have hp_div_ge : (p : ℝ) ^ (5 / 11 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
      have h1 : (p : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) ≤ (p : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
      have h2 : (p : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) = (p : ℝ) ^ (5 / 11 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith
    have h3K_le_p_R : (3 : ℝ) * (K : ℝ) ≤ (p : ℝ) := by
      have : (3 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by linarith
      exact (le_div_iff₀ hK_pos_R).mp this
    have h3K_le_p : 3 * K ≤ p := by exact_mod_cast h3K_le_p_R
    have h3_le : 3 ≤ p / K := (Nat.le_div_iff_mul_le hK_pos).mpr (by linarith)
    omega
  have hcongr :
      (∑ d ∈ Finset.Icc 2 (p / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (p / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) =
      (∑ d ∈ Finset.Icc 2 (p / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hK_le_pd : K ≤ p / d := by
      have hdK : d * K ≤ p := (Nat.le_div_iff_mul_le hK_pos).mp hd.2
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
    rw [max_eq_right hK_le_pd]
    have hdiff := psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff (by omega : 1 ≤ d) hp_le_U
    rw [show U - p = H from by omega] at hdiff
    exact hdiff
  have hsplit : U / K = p / K ∨ U / K = p / K + 1 := by omega
  rcases hsplit with heq | hsucc
  · rw [heq, hcongr, sub_self, abs_zero]
    positivity
  · set dstar := p / K + 1
    have hIcc_eq : Finset.Icc 2 (U / K) = insert dstar (Finset.Icc 2 (p / K)) := by
      rw [hsucc]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdstar_not_mem : dstar ∉ Finset.Icc 2 (p / K) := by
      simp only [Finset.mem_Icc, dstar]
      omega
    rw [hIcc_eq, Finset.sum_insert hdstar_not_mem, hcongr, add_sub_cancel_right]
    set M := max K (p / dstar)
    have hdstar_pos : 0 < dstar := by omega
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith)
    have hp_le_Ud : p / dstar ≤ U / dstar := Nat.div_le_div_right hp_le_U
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hp_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (p / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub_t117 hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hU_le_2p : U ≤ 2 * p := by
      have hH_le_p : H ≤ p := by
        have hp_le_K : (K : ℝ) ≤ (p : ℝ) := by
          have : (p : ℝ) ^ (6 / 11 : ℝ) ≤ (p : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num : (6 / 11 : ℝ) ≤ 1)
          linarith
        have hK_le_p : K ≤ p := by exact_mod_cast hp_le_K
        omega
      omega
    have hlog_U : Real.log (U : ℝ) ≤ 200 * (p : ℝ) ^ (1 / 100 : ℝ) := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU_le_R : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (p : ℝ)) := Real.log_le_log hU_pos hU_le_R
      have h2 : Real.log (2 * (p : ℝ)) = 100 * Real.log ((2 * (p : ℝ)) ^ (1 / 100 : ℝ)) := by
        rw [Real.log_rpow (by positivity)]
        ring
      have h3 : Real.log ((2 * (p : ℝ)) ^ (1 / 100 : ℝ)) ≤ (2 * (p : ℝ)) ^ (1 / 100 : ℝ) :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (p : ℝ)) ^ (1 / 100 : ℝ) =
          (2 : ℝ) ^ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 100 : ℝ) :=
        Real.mul_rpow (by norm_num) hp_pos.le
      have h5 : (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 100 : ℝ) ≤ 1)
      nlinarith [Real.rpow_nonneg hp_pos.le (1 / 100 : ℝ)]
    have hdstar_ge : (p : ℝ) ^ (5 / 11 : ℝ) ≤ (dstar : ℝ) := by
      have hp_lt_Kd : p < K * dstar := Nat.lt_mul_div_succ p hK_pos
      have hp_lt_Kd_R : (p : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hp_lt_Kd
      have h1 : (p : ℝ) / (K : ℝ) < (dstar : ℝ) := (div_lt_iff₀ hK_pos_R).mpr (by linarith)
      have h2 : (p : ℝ) ^ (5 / 11 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
        have ha : (p : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) ≤ (p : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
        have hb : (p : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) = (p : ℝ) ^ (5 / 11 : ℝ) := by
          rw [show (p : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) =
              (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (6 / 11 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hp_pos]
          norm_num
        linarith
      linarith
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 22 : ℝ) := by
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      have hp5_pos : (0 : ℝ) < (p : ℝ) ^ (5 / 11 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (5 / 11 : ℝ) :=
        div_le_div₀ (by positivity) hH_le_R hp5_pos hdstar_ge
      have h2 : (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (5 / 11 : ℝ) = 3 * (p : ℝ) ^ (1 / 22 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hp_pos]
        norm_num
      linarith
    have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
      have hp_lt_Kd : p < K * dstar := Nat.lt_mul_div_succ p hK_pos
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
        600 * (p : ℝ) ^ (61 / 1100 : ℝ) := by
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
      have h1 : ((U / dstar - M : ℕ) : ℝ) * Real.log (U : ℝ) ≤
          (3 * (p : ℝ) ^ (1 / 22 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have h2 : (3 * (p : ℝ) ^ (1 / 22 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
          600 * (p : ℝ) ^ (61 / 1100 : ℝ) := by
        rw [show (3 * (p : ℝ) ^ (1 / 22 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
            600 * ((p : ℝ) ^ (1 / 22 : ℝ) * (p : ℝ) ^ (1 / 100 : ℝ)) by ring,
          ← Real.rpow_add hp_pos]
        norm_num
      linarith
    have hp_1_22_le : (p : ℝ) ^ (1 / 22 : ℝ) ≤ (p : ℝ) ^ (61 / 1100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith

private theorem exists_unconditional_six_elevenths_cofactor_gateway_of_single
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (923 / 1848 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_vonMangoldtFracSum_Ioc_six_elevenths_of_single hsingle
  let K : ℕ → ℕ := fun n ↦ Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hK_top : Filter.Tendsto K Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 6 / 11)).comp hp_atTop)
  have hK_le : ∀ᶠ n in Filter.atTop, K n ≤ nthPrime n := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (two_le_nthPrime n))
    have hpow : (nthPrime n : ℝ) ^ (6 / 11 : ℝ) ≤ (nthPrime n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (6 / 11 : ℝ) ≤ 1)
    exact Nat.floor_le_of_le hpow
  have hD_top : Filter.Tendsto (fun n ↦ counterexampleUpper n / K n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have h_rpow5 : Filter.Tendsto (fun n ↦ (nthPrime n : ℝ) ^ (5 / 11 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 11)).comp hp_atTop
    have hev : ∀ᶠ n in Filter.atTop,
        (16 : ℝ) ≤ (nthPrime n : ℝ) ∧ (B : ℝ) + 1 ≤ (nthPrime n : ℝ) ^ (5 / 11 : ℝ) :=
      (hp_atTop.eventually_ge_atTop 16).and (h_rpow5.eventually_ge_atTop ((B : ℝ) + 1))
    refine hev.mono fun n hn ↦ ?_
    rcases hn with ⟨hp16, hp5⟩
    have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by linarith
    have hK_ge1_R : (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (6 / 11 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hK_pos : 0 < K n := Nat.floor_pos.mpr hK_ge1_R
    have hK_pos_R : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hK_pos
    have hK_le_rpow : (K n : ℝ) ≤ (nthPrime n : ℝ) ^ (6 / 11 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
    have hp_le_U : nthPrime n ≤ counterexampleUpper n := by
      have hU := counterexampleUpper_eq n
      omega
    have hlt_mul : counterexampleUpper n < K n * (counterexampleUpper n / K n + 1) :=
      Nat.lt_mul_div_succ (counterexampleUpper n) hK_pos
    have hlt_R : (nthPrime n : ℝ) < (K n : ℝ) * ((counterexampleUpper n / K n : ℕ) : ℝ) + (K n : ℝ) := by
      have h1 : (nthPrime n : ℝ) ≤ (counterexampleUpper n : ℝ) := by exact_mod_cast hp_le_U
      have h2 : (counterexampleUpper n : ℝ) < (K n : ℝ) * (((counterexampleUpper n / K n + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hlt_mul
      push_cast at h2
      linarith only [h1, h2]
    have hdiv_lt : (nthPrime n : ℝ) / (K n : ℝ) < ((counterexampleUpper n / K n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hK_pos_R]
      linarith only [hlt_R]
    have hp5_le_div : (nthPrime n : ℝ) ^ (5 / 11 : ℝ) ≤ (nthPrime n : ℝ) / (K n : ℝ) := by
      have h1 : (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (6 / 11 : ℝ) ≤ (nthPrime n : ℝ) / (K n : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
      have h2 : (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (6 / 11 : ℝ) = (nthPrime n : ℝ) ^ (5 / 11 : ℝ) := by
        rw [show (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (6 / 11 : ℝ) =
            (nthPrime n : ℝ) ^ (1 : ℝ) / (nthPrime n : ℝ) ^ (6 / 11 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith only [h1, h2]
    have hB_lt : (B : ℝ) < ((counterexampleUpper n / K n : ℕ) : ℝ) + 1 := by
      linarith only [hp5, hp5_le_div, hdiv_lt]
    have hB_lt_nat : B < counterexampleUpper n / K n + 1 := by exact_mod_cast hB_lt
    omega
  have hfrac' : ∃ C : ℝ, ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (K n)| ≤ C * (nthPrime n : ℝ) ^ (1 / 2 - (1 / 1848 : ℝ) : ℝ) := by
    refine ⟨max C₀ 42, fun n ↦ ?_⟩
    have hexp : (1 / 2 - (1 / 1848 : ℝ) : ℝ) = 923 / 1848 := by norm_num
    rw [hexp]
    set p := nthPrime n
    set U := counterexampleUpper n
    have hp2 : 2 ≤ p := two_le_nthPrime n
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hp923_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (923 / 1848 : ℝ) :=
      Real.one_le_rpow hp1 (by norm_num)
    by_cases hp7 : 7 ≤ p
    · have hp_le_U : p ≤ U := by
        have hU := counterexampleUpper_eq n
        omega
      have hU_le_2p : U ≤ 2 * p := by
        have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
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
      have hK_le_rpow : (K n : ℝ) ≤ (p : ℝ) ^ (6 / 11 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
      have hbd := hC₀ p U (K n) (by omega) hp_le_U hU_le_2p hK_le_rpow
      have hmax : C₀ ≤ max C₀ 42 := le_max_left _ _
      exact hbd.trans (mul_le_mul_of_nonneg_right hmax (by positivity))
    · have hK_lt7 : K n ≤ 7 := by
        have h1 : (K n : ℝ) ≤ (p : ℝ) ^ (6 / 11 : ℝ) := Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
        have h2 : (p : ℝ) ^ (6 / 11 : ℝ) ≤ (p : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (6 / 11 : ℝ) ≤ 1)
        have hK_le_p : K n ≤ p := by exact_mod_cast (h1.trans h2)
        omega
      have h1 : |andricaVonMangoldtFracSumUpTo n (K n)| ≤ ∑ k ∈ Finset.Icc 2 (K n), ArithmeticFunction.vonMangoldt k := by
        unfold andricaVonMangoldtFracSumUpTo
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
      have h2 := sum_vonMangoldt_Icc_two_le_t117 (K n)
      have h3 : (K n : ℝ) ≤ 7 := by exact_mod_cast hK_lt7
      have h4 : (42 : ℝ) ≤ max C₀ 42 := le_max_right _ _
      calc |andricaVonMangoldtFracSumUpTo n (K n)|
          ≤ 6 * (K n : ℝ) := h1.trans h2
        _ ≤ 42 := by linarith only [h3]
        _ ≤ 42 * (p : ℝ) ^ (923 / 1848 : ℝ) := le_mul_of_one_le_right (by norm_num) hp923_ge1
        _ ≤ max C₀ 42 * (p : ℝ) ^ (923 / 1848 : ℝ) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
  exact exists_asymmetric_centered_cofactor_gateway_of_frac_littleO
    K (δ := 1 / 1848) (by norm_num) hK_top hD_top hK_le hfrac'

/-- **T117.3 (100%-GRH-Free, 100%-Floor-Free `p_n^{5/11}` Real Chebyshev Remainder Gateway `3P''`)**:
Pushes `Gateway 3P''` from `d ≤ p_n / ⌊p_n^{53/100}⌋` (`~ p_n^{0.47}`) down to `d ≤ p_n / ⌊p_n^{6/11}⌋` (`~ p_n^{5/11} ≈ p_n^{0.4545}`). -/
theorem exists_unconditional_six_elevenths_floorFree_gateway_of_single
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (923 / 1848 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_six_elevenths_cofactor_gateway_of_single hsingle
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hrpow_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (489 / 1100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 489 / 1100)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) ∧
        (10000 : ℝ) ≤ (nthPrime n : ℝ) ^ (489 / 1100 : ℝ) :=
    (hp_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))).and
      (hrpow_atTop.eventually_ge_atTop 10000)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max N₁ N₂, fun n hn hrem ↦ ?_⟩
  rcases hN₂ n (le_trans (le_max_right N₁ N₂) hn) with ⟨hp16, hp489⟩
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := lt_of_lt_of_le (by positivity) hp16
  have hH_gt : 2 * Real.sqrt (nthPrime n : ℝ) < (andricaSpan n : ℝ) := by
    have h1 : 2 * Real.sqrt (nthPrime n : ℝ) < (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (andricaSpan n : ℝ) = (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 := by
      unfold andricaSpan
      push_cast
      ring
    linarith
  have h1000_le : 1000 * (nthPrime n : ℝ) ^ (61 / 1100 : ℝ) ≤ (1 / 20 : ℝ) * (andricaSpan n : ℝ) := by
    have h_mul : 10000 * (nthPrime n : ℝ) ^ (61 / 1100 : ℝ) ≤
        (nthPrime n : ℝ) ^ (489 / 1100 : ℝ) * (nthPrime n : ℝ) ^ (61 / 1100 : ℝ) :=
      mul_le_mul_of_nonneg_right hp489 (Real.rpow_nonneg hp_pos.le _)
    have h_exp : (nthPrime n : ℝ) ^ (489 / 1100 : ℝ) * (nthPrime n : ℝ) ^ (61 / 1100 : ℝ) =
        Real.sqrt (nthPrime n : ℝ) := by
      rw [← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
      norm_num
    linarith
  have habs := abs_six_elevenths_cofactor_sum_sub_chebyshevPsiRemainder_le hp16
  have hsub_le :
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) := by
    have hle := (abs_le.mp habs).2
    linarith
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hsub_le

/-- **T117.4 (Unconditional Universal Single-Endpoint `O(X^{923/1848})` Von Mangoldt Sawtooth Bound Up To `X^{6/11}` — Zero-Hypothesis Form)**:
Discharges `T117.1` via `AsymVaughanAndDispersedTypeII` (`T116`), proving unconditionally for every `1 ≤ X : ℕ` and
`(K : ℝ) ≤ (X : ℝ) ^ (6 / 11)` that `|∑_{k=2}^K Λ(k) (fract(X / k) - 1/2)| ≤ C * X ^ (923 / 1848)`. -/
theorem exists_abs_sum_vonMangoldt_fract_six_elevenths :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (923 / 1848 : ℝ) :=
  exists_abs_sum_vonMangoldt_fract_six_elevenths_of_dispersed
    vaughanTypeIAsymCoeff
    (fun hU hV hk ↦ vaughan_vonMangoldt_asym_eq hU hV hk)
    abs_vaughanTypeIAsymCoeff_le
    (fun α η β hH₀ hM₁ hM hM₂ hR hQ₁ hQ_hi hX hB_nn hη hβ ↦
      norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le α η β
        hH₀ hM₁ hM hM₂ hR hQ₁ hQ_hi hX hB_nn hη hβ)

/-- **T117.5 (Unconditional Universal Two-Endpoint Fractional Von Mangoldt Bound Up To `L^{6/11}` — Zero-Hypothesis Form)**:
For all `1 ≤ L ≤ U ≤ 2 * L` and `(K : ℝ) ≤ (L : ℝ) ^ (6 / 11)`,
`|∑_{k=2}^K Λ(k) ((U % k - L % k) / k)| ≤ C * L ^ (923 / 1848)`. -/
theorem exists_abs_vonMangoldtFracSum_Ioc_six_elevenths :
    ∃ C : ℝ, 0 < C ∧ ∀ L U K : ℕ, 1 ≤ L → L ≤ U → U ≤ 2 * L →
      (K : ℝ) ≤ (L : ℝ) ^ (6 / 11 : ℝ) →
      |∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k *
          ((((U % k : ℕ) : ℝ) - ((L % k : ℕ) : ℝ)) / (k : ℝ))| ≤
        C * (L : ℝ) ^ (923 / 1848 : ℝ) :=
  exists_abs_vonMangoldtFracSum_Ioc_six_elevenths_of_single
    exists_abs_sum_vonMangoldt_fract_six_elevenths

/-- **T117.6 (100%-GRH-Free `p_n^{5/11}` Sub-`√p_n` Cofactor Gateway `3P'` — Zero-Hypothesis Form)**:
Unconditionally eliminates every cofactor divisor `d > U_n / ⌊p_n^{6/11}⌋`. -/
theorem exists_unconditional_six_elevenths_cofactor_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unconditional_six_elevenths_cofactor_gateway_of_single
    exists_abs_sum_vonMangoldt_fract_six_elevenths

/-- **T117.7 (100%-GRH-Free, 100%-Floor-Free `p_n^{5/11}` Real Chebyshev Remainder Gateway `3P''` — Zero-Hypothesis Form)**:
Unconditionally reduces `AndricaAt n` to `(9 / 10) * H` on the floor-free real Chebyshev remainder sum
over `2 ≤ d ≤ p_n / ⌊p_n^{6/11}⌋` (`~ p_n^{5/11} ≈ p_n^{0.4545}`). -/
theorem exists_unconditional_six_elevenths_floorFree_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unconditional_six_elevenths_floorFree_gateway_of_single
    exists_abs_sum_vonMangoldt_fract_six_elevenths

/-- **T117.8 (100%-GRH-Free, 100%-Floor-Free Smooth-Tapered `(3 / 4) * H` Gateway on `D₁ = p_n / ⌊p_n^{6/11}⌋`)**:
Combines `T117.7` with `TaperedFloorFreeChebyshevGateway` (`T110`) at `D₁ = p_n / ⌊p_n^{6/11}⌋`. -/
theorem exists_unconditional_tapered_six_elevenths_floorFree_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))
      (∑ d ∈ Finset.Icc 2 (5 * D₁ / 4),
        andricaLinearTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (3 / 4 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_six_elevenths_floorFree_gateway
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hev : ∀ᶠ n in Filter.atTop, (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) :=
    hp_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max N₁ N₂, fun n hn htap ↦ ?_⟩
  set K : ℕ := Nat.floor ((nthPrime n : ℝ) ^ (6 / 11 : ℝ))
  set D₁ : ℕ := nthPrime n / K
  have hp16 : (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) :=
    hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := lt_of_lt_of_le (by positivity) hp16
  have hp1_le : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hK_pos : 0 < K := by
    have hrpow_ge1 : (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (6 / 11 : ℝ) :=
      Real.one_le_rpow hp1_le (by norm_num)
    exact Nat.floor_pos.mpr hrpow_ge1
  have hK_le_p : K ≤ nthPrime n := by
    have h1 : (K : ℝ) ≤ (nthPrime n : ℝ) ^ (6 / 11 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
    have h2 : (nthPrime n : ℝ) ^ (6 / 11 : ℝ) ≤ (nthPrime n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num : (6 / 11 : ℝ) ≤ 1)
    exact_mod_cast le_trans h1 h2
  have hD₁_pos : 1 ≤ D₁ := Nat.div_pos hK_le_p hK_pos
  have hD₁_le : D₁ ≤ 5 * D₁ / 4 := by omega
  have hU_eq : counterexampleUpper n = nthPrime n + andricaSpan n := by
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hLU : nthPrime n ≤ counterexampleUpper n := by omega
  have hU_sub : counterexampleUpper n - nthPrime n = andricaSpan n := by omega
  have hw_one : ∀ d ∈ Finset.Icc 2 D₁, andricaLinearTaperWeight D₁ d = 1 := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    unfold andricaLinearTaperWeight
    split_ifs <;> first | rfl | omega
  have hw_Ioc : ∀ d ∈ Finset.Ioc D₁ (5 * D₁ / 4),
      andricaLinearTaperWeight D₁ d = (5 * (D₁ : ℝ) - 4 * (d : ℝ)) / (D₁ : ℝ) := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    unfold andricaLinearTaperWeight
    split_ifs <;> first | omega | rfl
  have hw_nn : ∀ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), 0 ≤ andricaLinearTaperWeight D₁ d := by
    intro d hd
    rw [hw_Ioc d hd]
    rw [Finset.mem_Ioc] at hd
    have hD₁_R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
    have h4d_le : (4 : ℝ) * (d : ℝ) ≤ 5 * (D₁ : ℝ) := by
      exact_mod_cast (by omega : 4 * d ≤ 5 * D₁)
    exact div_nonneg (by linarith) hD₁_R.le
  have hmain := sum_chebyshevPsiRemainder_diff_le_weighted_add_harmonic
    hLU hD₁_pos hD₁_le (andricaLinearTaperWeight D₁) hw_one hw_nn
  have hharm_eq :
      (∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), andricaLinearTaperWeight D₁ d / (d : ℝ)) =
        ∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4),
          ((5 * (D₁ : ℝ) - 4 * (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hw_Ioc d hd]
  have hharm_le :
      (∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), andricaLinearTaperWeight D₁ d / (d : ℝ)) ≤ 1 / 8 := by
    rw [hharm_eq]
    exact sum_linearTaper_div_Ioc_le_one_eighth hD₁_pos
  have hH_nn : (0 : ℝ) ≤ (andricaSpan n : ℝ) := Nat.cast_nonneg _
  have hrem :
      (∑ d ∈ Finset.Icc 2 D₁,
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) := by
    rw [hU_sub] at hmain
    have hmul :
        (andricaSpan n : ℝ) *
          (∑ d ∈ Finset.Ioc D₁ (5 * D₁ / 4), andricaLinearTaperWeight D₁ d / (d : ℝ)) ≤
          (andricaSpan n : ℝ) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hharm_le hH_nn
    linarith
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hrem

end Andrica
