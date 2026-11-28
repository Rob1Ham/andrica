import Andrica.ShiftedDenominatorWeylOneSixth
import Andrica.ModFourSplitOddChebyshevGateway
import Andrica.SixtyFourHundredThirteenthsCofactorGateway

/-!
# Task `T172` — Self-Contained `47 / 83` `χ_{-4}`-Twisted Von Mangoldt Sawtooth & Split Odd-Divisor Gateways

Isolated Neon proof task (`Andrica/Tasks/T172_UnconditionalChiFourSawtoothAndSplitGateways.lean`).
Read `Andrica/SixtyFourHundredThirteenthsCofactorGateway.lean` (`T162`, lines `44–138` and `245–1900`),
`Andrica/JacksonFejerSawtoothMajorant.lean` (`T92.2`: `abs_sum_mul_fract_sub_half_le_trig_sum`),
`Andrica/ChiFourTwistedHyperbolaAndOneModFourBounds.lean` (`T164.1`: `chiFourReal_mul_and_period_four_sum`), and
`Andrica/ModFourSplitOddChebyshevGateway.lean` (`T170.4`: `exists_mod_four_split_odd_chebyshev_gateways_of_chiFour_frac`) first!

Gate-0 verified with **`0` violations** in `research/scratch/wave37_gate0_t171_t174.py`:
Proves `o(H)` (`O(p_n^{2499/5000})`) cancellation of the `χ_{-4}`-twisted von Mangoldt period-`4` sawtooth sum
up to `K₁ = ⌊p_n^{47/83}⌋` in **a single self-contained band `(⌊X^{39/83}⌋, K]`** (with zero lower auxiliary bands,
since `39 / 83 < 2499 / 5000 < 1 / 2`!), discharging `hchi_frac` in `T170.4`!

Step-by-Step Proof Guide:
1. **`T172.1` (`exists_abs_sum_chiFour_vonMangoldt_shifted_fract_le_of_typeI`)**:
   - Split `(X : ℝ) < (2 : ℝ) ^ (200000 : ℝ)` vs `(2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ)`.
     For `(X : ℝ) < 2 ^ 200000`, bound trivially by `6 * (K : ℝ) ≤ 6 * (X : ℝ) ^ (47 / 83 : ℝ) ≤ 6 * (2 ^ 200000) ^ (27817 / 415000) * (X : ℝ) ^ (2499 / 5000 : ℝ)`.
   - For `(2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ)`:
     * Split `Finset.Icc 2 K` at `K_lo := Nat.floor ((X : ℝ) ^ (39 / 83 : ℝ))`:
       - Prefix `Finset.Icc 2 (min K K_lo)`: `|Int.fract ... - 1 / 2| ≤ 1 / 2` and `|chiFourReal k| ≤ 1` give
         `≤ 6 * (K_lo : ℝ) ≤ 6 * (X : ℝ) ^ (39 / 83 : ℝ) ≤ 6 * (X : ℝ) ^ (2499 / 5000 : ℝ)` (`since 39 / 83 < 2499 / 5000`)!
       - Band `S_band := Finset.Ioc K_lo K` (`assume K_lo < K`, else empty):
         To apply `abs_sum_mul_fract_sub_half_le_trig_sum` (`T92.2`, which requires nonnegative weights!), split
         `chiFourReal k * ArithmeticFunction.vonMangoldt k = w₁ k - w₃ k` where:
         `w₁ k := if k % 4 = 1 then ArithmeticFunction.vonMangoldt k else 0` (`≥ 0`),
         `w₃ k := if k % 4 = 3 then ArithmeticFunction.vonMangoldt k else 0` (`≥ 0`).
         Apply `T92.2` to `w₁` and `w₃` with `J := Nat.floor ((X : ℝ) ^ (1103 / 16600 : ℝ))` (`≥ 4`).
         Notice:
         1. For each `h ∈ Finset.Icc 1 (2 * J)`, `Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) / 4) / (k : ℝ) + β)) = Andrica.Vendor.e ((h : ℝ) * β) * Andrica.Vendor.e (((h : ℝ) * (X : ℝ) / 4) / (k : ℝ))` (`norm_e` removes the unit factor `e(h * β)`!).
         2. Note `2 * w₁ k = (if Odd k then Λ k else 0) + chiFourReal k * Λ k` and
            `2 * w₃ k = (if Odd k then Λ k else 0) - chiFourReal k * Λ k`, while `∑_{k ∈ S_band, ¬Odd k} Λ k ≤ Real.log (K : ℝ) ≤ Real.log (X : ℝ)` (`powers of 2, see psi_sub_psiOdd_bounds in ModFourSplitOddChebyshevGateway.lean`).
            Hence for `r ∈ {1, 3}` and `y := (h : ℝ) * (X : ℝ) / 4 ∈ [(X : ℝ) / 4, (J : ℝ) * (X : ℝ) / 2]`:
            `‖∑ k ∈ S_band, (w_r k : ℂ) * e(y / k)‖ ≤ (1 / 2) * ‖∑ k ∈ S_band, (Λ k : ℂ) * e(y / k)‖ + (1 / 2) * Real.log (X : ℝ) + (1 / 2) * ‖∑ k ∈ S_band, ((chiFourReal k * Λ k : ℝ) : ℂ) * e(y / k)‖`!
         3. Expand Vaughan's identity (`vaughan_vonMangoldt_eq` at `V_cut := Nat.floor ((X : ℝ) ^ (553 / 4150 : ℝ))`, `Q := V_cut`) on `S_band` for BOTH untwisted `Λ k` and twisted `chiFourReal k * Λ k` (`using chiFourReal (a * b) = chiFourReal a * chiFourReal b` from `T164.1`!):
            - On Type I (`m ≤ V_cut ^ 2`), since `39 / 83 - 553 / 2075 = 422 / 2075 > 0`, `K_lo / m + 1 ≥ 24` for all `X ≥ 2 ^ 200000`! Apply `norm_sum_typeI_weyl_one_sixth_all_pos_le` (untwisted) and `hTypeI_chi` (twisted)!
            - On Type II (`u * v = k`), absorb `chiFourReal u` into `α_u` and `chiFourReal v` into `β_v` (`|chiFourReal| ≤ 1`) and apply `norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le` (`T116.5`) + `card_divisors_le_const_mul_rpow_inv_two_thousand` (`T123.1`) identically to `SixtyFourHundredThirteenthsCofactorGateway.lean`!
            - Exact Gate-0 verified exponents (`all ≤ 3319 / 6640 = 1 / 2 - 1 / 6640`, plus `L1 ^ 6` absorbed into `2499 / 5000 = 1 / 2 - 1 / 5000`!):
              * `Saw = 47 / 83 - 1103 / 16600 = 8297 / 16600 ≤ 3319 / 6640`,
              * `Type I Term 0 = 553 / 2075 + 94 / 83 - 1 = 828 / 2075 ≤ 3319 / 6640`,
              * `Type I Term 1 = 553 / 4150 + (1 + 1103 / 16600) / 6 + 47 / 249 = 1991 / 3984 ≤ 3319 / 6640`,
              * `Type II^2` (`target 2 * 3319 / 6640 = 3319 / 3320`, `ε_div = 47 / 166000`):
                `sq1 = 94 / 83 - 553 / 4150 + 47 / 166000 = 165927 / 166000 ≤ 3319 / 3320`,
                `sq2 = 141 / 83 + 47 / 166 - 1 + 47 / 166000 = 163047 / 166000 ≤ 3319 / 3320`,
                `sq3 = 1 + 553 / 4150 - 39 / 166 + 47 / 166000 = 149167 / 166000 ≤ 3319 / 3320`,
                `sq4 = (47 / 83 + 47 / 166 + 1 + 553 / 4150) / 2 + 47 / 166000 = 164607 / 166000 ≤ 3319 / 3320`!
2. **`T172.2` (`exists_abs_sum_chiFour_vonMangoldt_period_four_diff_le_of_typeI`)**:
   - Rewrite `(X / k + 3) / 4 = (X + 3 * k) / (4 * k)` and `(X / k + 1) / 4 = (X + k) / (4 * k)` via `T164.1`,
     expand `((M : ℕ) : ℝ) = x - Int.fract x` (`so (((X + 3*k)/(4*k) : ℕ) : ℝ) - (((X + k)/(4*k) : ℕ) : ℝ) = 1/2 - (Int.fract ((X/4)/k + 3/4) - 1/2) + (Int.fract ((X/4)/k + 1/2? NO: + 1/4!) - 1/2)`), cancel `1 / 2 - 1 / 2 = 0` between `U_n` and `p_n`, and apply `T172.1` four times (`β ∈ {1/4, 3/4}`, `X ∈ {p_n, U_n}`, using `U_n ≤ 3 * p_n`)!
3. **`T172.3` (`exists_unconditional_mod_four_split_odd_forty_seven_eighty_thirds_gateways_of_typeI`)**:
   - Feed `T172.2` directly into `exists_mod_four_split_odd_chebyshev_gateways_of_chiFour_frac` (`T170.4`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma abs_vaughanTypeIICoeff_le_card_divisors_t172 (V m : ℕ) :
    |vaughanTypeIICoeff V m| ≤ (m.divisors.card : ℝ) := by
  unfold vaughanTypeIICoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ a ∈ m.divisors.filter (fun a ↦ a ≤ V), |(ArithmeticFunction.moebius a : ℝ)| ≤
      ∑ _a ∈ m.divisors.filter (fun a ↦ a ≤ V), (1 : ℝ) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
  have h2 : ∑ _a ∈ m.divisors.filter (fun a ↦ a ≤ V), (1 : ℝ) ≤
      ∑ _a ∈ m.divisors, (1 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
  simpa using h1.trans h2

private lemma one_add_log_le_rpow_1000000_t172 {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 1000000 * x ^ (1 / 1000000 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ (1 / 1000000 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hlog : Real.log x = 1000000 * Real.log (x ^ (1 / 1000000 : ℝ)) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlog_le : Real.log (x ^ (1 / 1000000 : ℝ)) ≤ x ^ (1 / 1000000 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  linarith

private lemma sum_vonMangoldt_Icc_two_le_t172 (S : ℕ) :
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

private lemma sum_inv_Icc_one_le_t172 {N : ℕ} (hN : 1 ≤ N) :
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

private lemma sum_inv_sqrt_le_t172 (K : ℕ) :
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

private lemma nat_log_two_le_two_mul_log_t172 {B : ℕ} (hB : 1 ≤ B) :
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

private lemma sum_Ico_dyadic_prefix_complex_t172 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top)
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

private lemma sum_Ico_pure_dyadic_complex_t172 (A₀ L : ℕ) (f : ℕ → ℂ) :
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

private lemma sum_Ico_pure_dyadic_real_t172 (A₀ L : ℕ) (f : ℕ → ℝ) :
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

private lemma rpow_sq_eq_t172 {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma floor_bounds_of_ge_t172 {t : ℝ} (ht : 2 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) ∧ (Nat.floor t : ℝ) ≤ t := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
  exact ⟨by linarith only [ht, h1], h2⟩

private lemma rpow_ge_of_two_pow_200000_t172 {X : ℕ} (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ))
    (α : ℝ) (hα : 0 ≤ α) :
    (2 : ℝ) ^ (200000 * α : ℝ) ≤ (X : ℝ) ^ α := by
  have h1 : ((2 : ℝ) ^ (200000 : ℝ)) ^ α ≤ (X : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hX hα
  have h0 : ((2 : ℝ) ^ (200000 : ℝ)) ^ α = (2 : ℝ) ^ (200000 * α : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
  linarith only [h1, h0]

private lemma rpow_bounds_of_two_pow_200000_t172 {X : ℕ}
    (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ)) :
    2 ≤ X ∧
    (16 : ℝ) ≤ (X : ℝ) ∧
    (4 : ℝ) ≤ (X : ℝ) ^ (133 / 2000 : ℝ) ∧
    (16 : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ) ∧
    (48 : ℝ) ≤ (X : ℝ) ^ (422 / 2075 : ℝ) ∧
    (32 : ℝ) ≤ (X : ℝ) ^ (39 / 83 : ℝ) := by
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (200000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans hX
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ (X : ℝ) := le_trans (by norm_num) hX16
    exact_mod_cast this
  have hJ : (4 : ℝ) ≤ (X : ℝ) ^ (133 / 2000 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t172 hX (133 / 2000 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (200000 * (133 / 2000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have hV : (16 : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t172 hX (553 / 4150 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (200000 * (553 / 4150 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have hdiff : (48 : ℝ) ≤ (X : ℝ) ^ (422 / 2075 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t172 hX (422 / 2075 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (200000 * (422 / 2075 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
    exact h2.trans (h1.trans h)
  have hK : (32 : ℝ) ≤ (X : ℝ) ^ (39 / 83 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t172 hX (39 / 83 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (5 : ℝ) ≤ (2 : ℝ) ^ (200000 * (39 / 83 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (5 : ℝ) = (32 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  exact ⟨hX2, hX16, hJ, hV, hdiff, hK⟩

private lemma norm_sum_Ico_dyadic_typeI_t172
    {χ : ℕ → ℝ}
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    (w : ℕ → ℝ) (hw_nn : ∀ b : ℕ, 1 ≤ b → 0 ≤ w b)
    (hw_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → w i ≤ w j)
    {A B_top X : ℕ} {y_a D_hi : ℝ}
    (hA24 : 24 ≤ A) (hAB : A < B_top) (hX2 : 2 ≤ X) (hB_le : B_top ≤ 2 * X)
    (_hD_hi_nn : 0 ≤ D_hi) (hD_hi : ∀ {D' : ℕ}, D' < B_top → (D' : ℝ) ≤ D_hi)
    (hy_pos : 0 < y_a) :
    ‖∑ b ∈ Finset.Ico A B_top, ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y_a / (b : ℝ))‖ ≤
      400000 * (1 + Real.log (X : ℝ)) * w B_top *
        (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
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
  let g : ℕ → ℂ := fun b ↦ ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y_a / (b : ℝ))
  have hsplit := sum_Ico_dyadic_prefix_complex_t172 A B_top hAB.le g m_top
  rw [hmin_eq] at hsplit
  rw [hsplit]
  have hnorm_sum : ‖∑ m ∈ Finset.range m_top,
      ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      ∑ m ∈ Finset.range m_top,
        ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ :=
    norm_sum_le _ _
  have hblock : ∀ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
        200000 * w B_top * (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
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
      have hD24 : 24 ≤ D' := le_trans hA24 hA_le_D
      have hD1 : 1 ≤ D' := by omega
      have hB2 : B' ≤ 2 * D' := by
        calc B' ≤ 2 ^ (m + 1) * A := min_le_right _ _
          _ = 2 * (2 ^ m * A) := by ring
          _ = 2 * D' := by rw [hD_eq]
      have htype := hTypeI w hD24 hDB.le hB2 hy_pos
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
          (D' : ℝ) ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤
            D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ) := by
        linarith only [hfrac0, hfrac1]
      calc ‖∑ b ∈ Finset.Ico D' B', g b‖
          ≤ 200000 * w B' *
              ((D' : ℝ) ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ)) := htype
        _ ≤ 200000 * w B_top *
              (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
            apply mul_le_mul (by gcongr) hbracket (by positivity) (by positivity)
    · have hIco : Finset.Ico D' B' = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hDB)
      rw [hIco, Finset.sum_empty, norm_zero]
      positivity
  have hsum_le : ∑ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      (m_top : ℝ) * (200000 * w B_top *
        (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := by
    calc ∑ m ∈ Finset.range m_top,
          ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
        ≤ ∑ _m ∈ Finset.range m_top,
            (200000 * w B_top *
              (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
          Finset.sum_le_sum hblock
      _ = (m_top : ℝ) * (200000 * w B_top *
            (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_le : (m_top : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have hlog_mono : Nat.log 2 B_top ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hB_le
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hm_nat : m_top ≤ Nat.log 2 X + 2 := by dsimp [m_top]; omega
    have hm_R : (m_top : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hm_nat
    have hnat_log := nat_log_two_le_two_mul_log_t172 (by omega : 1 ≤ X)
    linarith
  have hRHS_nn : 0 ≤ 200000 * w B_top *
      (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by
    positivity
  calc ‖∑ m ∈ Finset.range m_top,
        ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
      ≤ (m_top : ℝ) * (200000 * w B_top *
          (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
        hnorm_sum.trans hsum_le
    _ ≤ (2 * (1 + Real.log (X : ℝ))) *
          (200000 * w B_top *
            (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hm_le hRHS_nn
    _ = 400000 * (1 + Real.log (X : ℝ)) * w B_top *
          (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by ring

private lemma weyl_typeI_mul_rpow_eq_t172 {y K m : ℝ} (hy : 0 < y) (hK : 0 ≤ K) (hm : 0 < m) :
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

private lemma typeI_tail_bound_weyl_47_83_t172 {M_max K_hi : ℕ} {X y : ℝ}
    (hX1 : 1 ≤ X) (hy_lo : X / 4 ≤ y) (hy_hi : y ≤ 2 * X ^ (2133 / 2000 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ X ^ (47 / 83 : ℝ))
    (hM_hi : (M_max : ℝ) ≤ X ^ (553 / 2075 : ℝ)) :
    (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
      2 * Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      8 * X ^ (165927 / 332000 : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hterm0 : (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) ≤ 4 * X ^ (165927 / 332000 : ℝ) := by
    have hK_hi_sq : (K_hi : ℝ) ^ 2 ≤ X ^ (94 / 83 : ℝ) := by
      have h1 : (K_hi : ℝ) ^ 2 ≤ (X ^ (47 / 83 : ℝ)) ^ 2 := by gcongr
      rw [rpow_sq_eq_t172 hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hdiv : (K_hi : ℝ) ^ 2 / y ≤ 4 * (X ^ (94 / 83 : ℝ) / X) := by
      have h1 : (K_hi : ℝ) ^ 2 / y ≤ X ^ (94 / 83 : ℝ) / (X / 4) :=
        (div_le_div_of_nonneg_right hK_hi_sq hy_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hy_lo)
      linarith only [h1, show X ^ (94 / 83 : ℝ) / (X / 4) = 4 * (X ^ (94 / 83 : ℝ) / X) by ring]
    have hEq0 : X ^ (94 / 83 : ℝ) / X = X ^ (11 / 83 : ℝ) := by
      rw [show X ^ (94 / 83 : ℝ) / X = X ^ (94 / 83 : ℝ) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : (M_max : ℝ) * ((K_hi : ℝ) ^ 2 / y) ≤
        4 * (X ^ (553 / 2075 : ℝ) * X ^ (11 / 83 : ℝ)) := by
      have := mul_le_mul hM_hi (hdiv.trans (by rw [hEq0])) (by positivity) (by positivity)
      linarith only [this]
    have hEq_mul : X ^ (553 / 2075 : ℝ) * X ^ (11 / 83 : ℝ) = X ^ (828 / 2075 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hpow0 : X ^ (828 / 2075 : ℝ) ≤ X ^ (165927 / 332000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hmul, hEq_mul, hpow0]
  have hterm1 : 2 * Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      4 * X ^ (165927 / 332000 : ℝ) := by
    have hM_sqrt : Real.sqrt (M_max : ℝ) ≤ X ^ (553 / 4150 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (M_max : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ (553 / 2075 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hM_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hy6 : y ^ (1 / 6 : ℝ) ≤ 2 * X ^ (711 / 4000 : ℝ) := by
      have h1 : y ^ (1 / 6 : ℝ) ≤ (2 * X ^ (2133 / 2000 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_hi (by norm_num)
      have h2 : (2 * X ^ (2133 / 2000 : ℝ)) ^ (1 / 6 : ℝ) =
          (2 : ℝ) ^ (1 / 6 : ℝ) * (X ^ (2133 / 2000 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _)
      have h2_le : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 6 : ℝ) ≤ 1)
      have hx_eq : (X ^ (2133 / 2000 : ℝ)) ^ (1 / 6 : ℝ) = X ^ (711 / 4000 : ℝ) := by
        rw [← Real.rpow_mul hX_pos.le]
        norm_num
      rw [h2, hx_eq] at h1
      have h3 : (2 : ℝ) ^ (1 / 6 : ℝ) * X ^ (711 / 4000 : ℝ) ≤ 2 * X ^ (711 / 4000 : ℝ) :=
        mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hX_pos.le _)
      exact h1.trans h3
    have hK3 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ X ^ (47 / 249 : ℝ) := by
      have h1 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ (X ^ (47 / 83 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hK_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hprod : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        X ^ (553 / 4150 : ℝ) * (2 * X ^ (711 / 4000 : ℝ)) * X ^ (47 / 249 : ℝ) := by
      have h1 : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) ≤
          X ^ (553 / 4150 : ℝ) * (2 * X ^ (711 / 4000 : ℝ)) :=
        mul_le_mul hM_sqrt hy6 (Real.rpow_nonneg hy_pos.le _) (by positivity)
      exact mul_le_mul h1 hK3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have hEq_prod :
        X ^ (553 / 4150 : ℝ) * (2 * X ^ (711 / 4000 : ℝ)) * X ^ (47 / 249 : ℝ) =
          2 * X ^ (497759 / 996000 : ℝ) := by
      rw [show X ^ (553 / 4150 : ℝ) * (2 * X ^ (711 / 4000 : ℝ)) * X ^ (47 / 249 : ℝ) =
          2 * (X ^ (553 / 4150 : ℝ) * X ^ (711 / 4000 : ℝ) * X ^ (47 / 249 : ℝ)) by ring,
        ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      norm_num
    have hpow1 : X ^ (497759 / 996000 : ℝ) ≤ X ^ (165927 / 332000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h2prod : Real.sqrt (M_max : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * X ^ (165927 / 332000 : ℝ) := by
      linarith only [hprod, hEq_prod, hpow1]
    linarith only [h2prod]
  linarith only [hterm0, hterm1]

private lemma sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t172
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

private lemma norm_sum_I_one_band_le_47_83_t172
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {X K_hi K_lo V_cut : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hXdiff : (48 : ℝ) ≤ (X : ℝ) ^ (422 / 2075 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ))
    (hK_lo : (X : ℝ) ^ (39 / 83 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hV1 : 1 ≤ V_cut)
    (hy_lo : (X : ℝ) / 4 ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (2133 / 2000 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
        (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
        (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ a ∈ Finset.Icc 1 V_cut, ((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
        (∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
            ((χ ab.1 * (ArithmeticFunction.moebius ab.1 : ℝ) : ℝ) : ℂ) *
              (((Real.log (ab.2 : ℝ) * χ ab.2 : ℝ) : ℂ) *
                Andrica.Vendor.e ((y / (ab.1 : ℝ)) / (ab.2 : ℝ))) := by
      intro k _
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hmul : ab.1 * ab.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hab).1).1
      rw [← hmul, hχ_mul ab.1 ab.2]
      push_cast
      rw [div_div]
      ring
    rw [Finset.sum_congr rfl hf,
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t172 K_lo K_hi V_cut
        (fun a b ↦ ((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ) *
          (((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (47 / 83 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have hV_le_553_2075 : (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 2075 : ℝ) :=
    hV_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have htri : ‖∑ a ∈ Finset.Icc 1 V_cut, ((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
        ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
      ∑ a ∈ Finset.Icc 1 V_cut,
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haV : a ≤ V_cut := (Finset.mem_Icc.mp ha).2
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hmu : ‖((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hmo : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))
      exact (mul_le_mul (hχ_abs a) hmo (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    rw [norm_mul]
    have hmul1 : ‖((χ a * (ArithmeticFunction.moebius a : ℝ) : ℝ) : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
        1 * ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
    rw [one_mul] at hmul1
    refine hmul1.trans ?_
    by_cases hAB : K_lo / a + 1 < K_hi / a + 1
    · have hA24 : 24 ≤ K_lo / a + 1 := by
        have ha_hi : (a : ℝ) ≤ (X : ℝ) ^ (553 / 2075 : ℝ) :=
          (by exact_mod_cast haV : (a : ℝ) ≤ (V_cut : ℝ)).trans hV_le_553_2075
        have hKa_ge : (24 : ℝ) ≤ (K_lo : ℝ) / (a : ℝ) := by
          have h1 : ((X : ℝ) ^ (39 / 83 : ℝ) / 2) / (X : ℝ) ^ (553 / 2075 : ℝ) ≤ (K_lo : ℝ) / (a : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) ha_pos ha_hi).trans
              (div_le_div_of_nonneg_right hK_lo ha_pos.le)
          have h2 : ((X : ℝ) ^ (39 / 83 : ℝ) / 2) / (X : ℝ) ^ (553 / 2075 : ℝ) =
              (X : ℝ) ^ (422 / 2075 : ℝ) / 2 := by
            rw [show ((X : ℝ) ^ (39 / 83 : ℝ) / 2) / (X : ℝ) ^ (553 / 2075 : ℝ) =
                ((X : ℝ) ^ (39 / 83 : ℝ) / (X : ℝ) ^ (553 / 2075 : ℝ)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          linarith only [h1, h2, hXdiff]
        have hlt : K_lo < a * (K_lo / a + 1) := Nat.lt_mul_div_succ K_lo ha1
        have hltR : (K_lo : ℝ) < (a : ℝ) * ((K_lo / a + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hKa_lt : (K_lo : ℝ) / (a : ℝ) < ((K_lo / a + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ ha_pos).mpr (by rw [mul_comm]; exact hltR)
        have h24_R : (24 : ℝ) < ((K_lo / a + 1 : ℕ) : ℝ) := lt_of_le_of_lt hKa_ge hKa_lt
        exact_mod_cast h24_R.le
      have hB_le_2X : K_hi / a + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self K_hi a)).trans hK_hi_add1_le_2X
      have hy_a_pos : 0 < y / (a : ℝ) := div_pos hy_pos ha_pos
      have hD_hi : ∀ {D' : ℕ}, D' < K_hi / a + 1 → (D' : ℝ) ≤ (K_hi : ℝ) / (a : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ K_hi / a := by omega
        have hDa : D' * a ≤ K_hi := (Nat.le_div_iff_mul_le ha1).mp hD_le
        exact (le_div_iff₀ ha_pos).mpr (by exact_mod_cast hDa)
      have htype := norm_sum_Ico_dyadic_typeI_t172 hTypeI (fun b ↦ Real.log (b : ℝ))
        (fun b hb ↦ Real.log_nonneg (by exact_mod_cast hb))
        (fun i j hi hij ↦ Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij))
        hA24 hAB hX2 hB_le_2X (by positivity) hD_hi hy_a_pos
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
        weyl_typeI_mul_rpow_eq_t172 hy_pos (Nat.cast_nonneg _) ha_pos
      rw [heq1] at htype
      have hbr_le :
          ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) ≤
            (K_hi : ℝ) ^ 2 / y +
              y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) := by
        linarith only [heq0]
      have hbr_nn : 0 ≤ ((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) +
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) := by
        positivity
      calc ‖∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
            ((Real.log (b : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖
          ≤ 400000 * (1 + Real.log (X : ℝ)) * Real.log ((K_hi / a + 1 : ℕ) : ℝ) *
              (((K_hi : ℝ) / (a : ℝ)) ^ 2 / (y / (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := htype
        _ ≤ 400000 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
            have h1 : 400000 * (1 + Real.log (X : ℝ)) * Real.log ((K_hi / a + 1 : ℕ) : ℝ) ≤
                400000 * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) := by gcongr
            exact mul_le_mul h1 hbr_le hbr_nn (by positivity)
        _ = 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by ring
    · have hIco : Finset.Ico (K_lo / a + 1) (K_hi / a + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero]
      positivity
  have hsum_split :
      (∑ a ∈ Finset.Icc 1 V_cut,
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)))) ≤
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hs0 : ∑ _a ∈ Finset.Icc 1 V_cut, (K_hi : ℝ) ^ 2 / y =
        (V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V_cut + 1 - 1 = V_cut := by omega
      rw [this]
    have hs1 : ∑ a ∈ Finset.Icc 1 V_cut,
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) ≤
        2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hinv := sum_inv_sqrt_le_t172 V_cut
      have hfac_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ a ∈ Finset.Icc 1 V_cut, (1 / Real.sqrt (a : ℝ))
          ≤ (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) * (2 * Real.sqrt (V_cut : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hsum_terms := typeI_tail_bound_weyl_47_83_t172 hX1 hy_lo hy_hi hK_hi hV_le_553_2075
  have hfinal : 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
      ((V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
        2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    calc 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((V_cut : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt (V_cut : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 400000 * (1 + Real.log (X : ℝ)) ^ 2 * (8 * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by gcongr
      _ = 3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by ring
  exact htri.trans (hsum_split.trans hfinal)

private lemma norm_sum_I_two_band_le_47_83_t172
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {X K_hi K_lo V_cut : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hXdiff : (48 : ℝ) ≤ (X : ℝ) ^ (422 / 2075 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ))
    (hK_lo : (X : ℝ) ^ (39 / 83 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hV1 : 1 ≤ V_cut)
    (hy_lo : (X : ℝ) / 4 ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (2133 / 2000 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
        ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
        ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ m ∈ Finset.Icc 1 (V_cut ^ 2), ((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
        (∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
          ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
            ((χ mb.1 * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
              ((((1 : ℝ) * χ mb.2 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (mb.1 : ℝ)) / (mb.2 : ℝ))) := by
      intro k _
      refine Finset.sum_congr rfl fun mb hmb ↦ ?_
      have hmul : mb.1 * mb.2 = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmb).1).1
      rw [← hmul, hχ_mul mb.1 mb.2]
      push_cast
      rw [div_div, one_mul]
      ring
    rw [Finset.sum_congr rfl hf,
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t172 K_lo K_hi (V_cut ^ 2)
        (fun m b ↦ ((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ) *
          ((((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hV2_le_rpow : ((V_cut ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (553 / 2075 : ℝ) := by
    have hmul : (V_cut : ℝ) ^ 2 ≤ ((X : ℝ) ^ (553 / 4150 : ℝ)) ^ 2 := by gcongr
    rw [rpow_sq_eq_t172 hX_pos.le] at hmul
    norm_num at hmul
    push_cast
    exact hmul
  have hV2_le_X : V_cut ^ 2 ≤ X := by
    have h2 : (X : ℝ) ^ (553 / 2075 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (553 / 2075 : ℝ) ≤ 1)
    exact_mod_cast hV2_le_rpow.trans h2
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (47 / 83 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have htri : ‖∑ m ∈ Finset.Icc 1 (V_cut ^ 2), ((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
        (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
      ∑ m ∈ Finset.Icc 1 (V_cut ^ 2),
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmV2 : m ≤ V_cut ^ 2 := (Finset.mem_Icc.mp hm).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hc1_le : ‖((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ)‖ ≤ 1 + Real.log (X : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (hmV2.trans hV2_le_X))
      have hc : |vaughanTypeICoeff V_cut m| ≤ 1 + Real.log (X : ℝ) := by
        linarith only [abs_vaughanTypeICoeff_le V_cut m, hlogm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_abs m)).trans hc
    rw [norm_mul]
    have hmul1 : ‖((χ m * vaughanTypeICoeff V_cut m : ℝ) : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
        (1 + Real.log (X : ℝ)) *
          ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
            (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hc1_le (norm_nonneg _)
    refine hmul1.trans ?_
    by_cases hAB : K_lo / m + 1 < K_hi / m + 1
    · have hA24 : 24 ≤ K_lo / m + 1 := by
        have hm_hi : (m : ℝ) ≤ (X : ℝ) ^ (553 / 2075 : ℝ) :=
          (by exact_mod_cast hmV2 : (m : ℝ) ≤ ((V_cut ^ 2 : ℕ) : ℝ)).trans hV2_le_rpow
        have hKm_ge : (24 : ℝ) ≤ (K_lo : ℝ) / (m : ℝ) := by
          have h1 : ((X : ℝ) ^ (39 / 83 : ℝ) / 2) / (X : ℝ) ^ (553 / 2075 : ℝ) ≤ (K_lo : ℝ) / (m : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) hm_pos hm_hi).trans
              (div_le_div_of_nonneg_right hK_lo hm_pos.le)
          have h2 : ((X : ℝ) ^ (39 / 83 : ℝ) / 2) / (X : ℝ) ^ (553 / 2075 : ℝ) =
              (X : ℝ) ^ (422 / 2075 : ℝ) / 2 := by
            rw [show ((X : ℝ) ^ (39 / 83 : ℝ) / 2) / (X : ℝ) ^ (553 / 2075 : ℝ) =
                ((X : ℝ) ^ (39 / 83 : ℝ) / (X : ℝ) ^ (553 / 2075 : ℝ)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          linarith only [h1, h2, hXdiff]
        have hlt : K_lo < m * (K_lo / m + 1) := Nat.lt_mul_div_succ K_lo hm1
        have hltR : (K_lo : ℝ) < (m : ℝ) * ((K_lo / m + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hKm_lt : (K_lo : ℝ) / (m : ℝ) < ((K_lo / m + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ hm_pos).mpr (by rw [mul_comm]; exact hltR)
        have h24_R : (24 : ℝ) < ((K_lo / m + 1 : ℕ) : ℝ) := lt_of_le_of_lt hKm_ge hKm_lt
        exact_mod_cast h24_R.le
      have hB_le_2X : K_hi / m + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self K_hi m)).trans hK_hi_add1_le_2X
      have hy_m_pos : 0 < y / (m : ℝ) := div_pos hy_pos hm_pos
      have hD_hi : ∀ {D' : ℕ}, D' < K_hi / m + 1 → (D' : ℝ) ≤ (K_hi : ℝ) / (m : ℝ) := by
        intro D' hD'
        have hD_le : D' ≤ K_hi / m := by omega
        have hDm : D' * m ≤ K_hi := (Nat.le_div_iff_mul_le hm1).mp hD_le
        exact (le_div_iff₀ hm_pos).mpr (by exact_mod_cast hDm)
      have htype := norm_sum_Ico_dyadic_typeI_t172 hTypeI (fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ le_rfl)
        hA24 hAB hX2 hB_le_2X (by positivity) hD_hi hy_m_pos
      have heq0 : ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) ≤ (K_hi : ℝ) ^ 2 / y := by
        have heq0' : ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) = (K_hi : ℝ) ^ 2 / (y * (m : ℝ)) := by
          field_simp [hm_pos.ne']
        rw [heq0']
        have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hym : y ≤ y * (m : ℝ) := le_mul_of_one_le_right hy_pos.le hm1_R
        exact div_le_div_of_nonneg_left (sq_nonneg _) hy_pos hym
      have heq1 : (y / (m : ℝ)) ^ (1 / 6 : ℝ) * ((K_hi : ℝ) / (m : ℝ)) ^ (1 / 3 : ℝ) =
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) :=
        weyl_typeI_mul_rpow_eq_t172 hy_pos (Nat.cast_nonneg _) hm_pos
      rw [mul_one, heq1] at htype
      have hbr_le :
          ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) ≤
            (K_hi : ℝ) ^ 2 / y +
              y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [heq0]
      have hbr_nn : 0 ≤ ((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) +
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        positivity
      calc (1 + Real.log (X : ℝ)) *
            ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
              (((1 : ℝ) * χ b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖
          ≤ (1 + Real.log (X : ℝ)) * (400000 * (1 + Real.log (X : ℝ)) *
              (((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ)) +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left htype (by positivity)
        _ ≤ (1 + Real.log (X : ℝ)) * (400000 * (1 + Real.log (X : ℝ)) *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hbr_le (by positivity)
        _ = 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
              ((K_hi : ℝ) ^ 2 / y +
                y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by ring
    · have hIco : Finset.Ico (K_lo / m + 1) (K_hi / m + 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (not_lt.mp hAB)
      rw [hIco, Finset.sum_empty, norm_zero, mul_zero]
      positivity
  have hsum_split :
      (∑ m ∈ Finset.Icc 1 (V_cut ^ 2),
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((K_hi : ℝ) ^ 2 / y +
            y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) ≤
        400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          (((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hV2_pos : 1 ≤ V_cut ^ 2 := Nat.one_le_pow 2 V_cut hV1
    have hs0 : ∑ _m ∈ Finset.Icc 1 (V_cut ^ 2), (K_hi : ℝ) ^ 2 / y =
        ((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V_cut ^ 2 + 1 - 1 = V_cut ^ 2 := by omega
      rw [this]
    have hs1 : ∑ m ∈ Finset.Icc 1 (V_cut ^ 2),
          y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) ≤
        2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hinv := sum_inv_sqrt_le_t172 (V_cut ^ 2)
      have hfac_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (V_cut ^ 2), (1 / Real.sqrt (m : ℝ))
          ≤ (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              (2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hsum_terms := typeI_tail_bound_weyl_47_83_t172 hX1 hy_lo hy_hi hK_hi hV2_le_rpow
  have hfinal : 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
      (((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
        2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    calc 400000 * (1 + Real.log (X : ℝ)) ^ 2 *
          (((V_cut ^ 2 : ℕ) : ℝ) * ((K_hi : ℝ) ^ 2 / y) +
            2 * Real.sqrt ((V_cut ^ 2 : ℕ) : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 400000 * (1 + Real.log (X : ℝ)) ^ 2 * (8 * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by gcongr
      _ = 3200000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by ring
  exact htri.trans (hsum_split.trans hfinal)

private noncomputable def typeIIBlockZ_47_83_t172
    (χ : ℕ → ℝ) (V_cut M₁ R₁ K_lo K_hi : ℕ) (X : ℝ) (h : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ico M₁ (2 * M₁),
    ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
      ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
        ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))

private lemma typeII_arith_bound_47_83_t172
    {X Q M_in M_out : ℕ} {L1 ε : ℝ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hM_in : 1 ≤ M_in) (hM_out : 5 ≤ M_out) (h_le : M_in ≤ M_out)
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (553 / 4150 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hprod_hi : (M_in : ℝ) * (M_out : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ))
    (hprod_lo : (X : ℝ) ^ (39 / 83 : ℝ) / 2 ≤ 4 * ((M_in : ℝ) * (M_out : ℝ)))
    (hL1_ge1 : 1 ≤ L1)
    (hlog2Min : 1 + Real.log (2 * (M_in : ℝ)) ≤ 2 * L1)
    (_hε_nn : 0 ≤ ε) (hε_hi : ε ≤ 47 / 166000) :
    ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
      (8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) +
        128 * (M_in : ℝ) * (Q : ℝ) *
          (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
            64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
            800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) *
      (X : ℝ) ^ ε ≤
      192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hMin_pos : (0 : ℝ) < (M_in : ℝ) := by exact_mod_cast hM_in
  have hMout_pos : (0 : ℝ) < (M_out : ℝ) := by exact_mod_cast (by omega : 0 < M_out)
  have hle_R : (M_in : ℝ) ≤ (M_out : ℝ) := by exact_mod_cast h_le
  have hMin_hi : (M_in : ℝ) ≤ (X : ℝ) ^ (47 / 166 : ℝ) := by
    have hsq1 : (M_in : ℝ) ^ 2 ≤ (M_in : ℝ) * (M_out : ℝ) := by nlinarith only [hle_R, hMin_pos]
    have hsq2 : (M_in : ℝ) ^ 2 ≤ ((X : ℝ) ^ (47 / 166 : ℝ)) ^ 2 := by
      rw [rpow_sq_eq_t172 hX_pos.le]
      norm_num
      exact hsq1.trans hprod_hi
    exact (pow_le_pow_iff_left₀ hMin_pos.le (by positivity) (by norm_num : 2 ≠ 0)).mp hsq2
  have hMout_lo : (X : ℝ) ^ (39 / 166 : ℝ) / 3 ≤ (M_out : ℝ) := by
    have hsq1 : (M_in : ℝ) * (M_out : ℝ) ≤ (M_out : ℝ) ^ 2 := by nlinarith only [hle_R, hMout_pos]
    have hsq2 : ((X : ℝ) ^ (39 / 166 : ℝ) / 3) ^ 2 ≤ (M_out : ℝ) ^ 2 := by
      rw [div_pow, rpow_sq_eq_t172 hX_pos.le]
      norm_num
      linarith only [hprod_lo, hsq1, Real.rpow_nonneg hX_pos.le (39 / 83 : ℝ)]
    exact (pow_le_pow_iff_left₀ (by positivity) hMout_pos.le (by norm_num : 2 ≠ 0)).mp hsq2
  have hterm1 : (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε ≤
      2 * (X : ℝ) ^ (165927 / 166000 : ℝ) := by
    have hsq : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 ≤ (X : ℝ) ^ (94 / 83 : ℝ) := by
      have h1 : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 ≤ ((X : ℝ) ^ (47 / 83 : ℝ)) ^ 2 := by
        have hmr : (M_out : ℝ) * (M_in : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ) := by
          rw [mul_comm]; exact hprod_hi
        gcongr
      rw [rpow_sq_eq_t172 hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hdiv : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ) ≤
        (X : ℝ) ^ (94 / 83 : ℝ) / ((X : ℝ) ^ (553 / 4150 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hsq hQ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo)
    have hEq : (X : ℝ) ^ (94 / 83 : ℝ) / ((X : ℝ) ^ (553 / 4150 : ℝ) / 2) =
        2 * (X : ℝ) ^ (4147 / 4150 : ℝ) := by
      rw [show (X : ℝ) ^ (94 / 83 : ℝ) / ((X : ℝ) ^ (553 / 4150 : ℝ) / 2) =
          2 * ((X : ℝ) ^ (94 / 83 : ℝ) / (X : ℝ) ^ (553 / 4150 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε ≤
        2 * (X : ℝ) ^ (4147 / 4150 + ε : ℝ) := by
      calc (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε
          ≤ (2 * (X : ℝ) ^ (4147 / 4150 : ℝ)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (hdiv.trans hEq.le) (Real.rpow_nonneg hX_pos.le _)
        _ = 2 * ((X : ℝ) ^ (4147 / 4150 : ℝ) * (X : ℝ) ^ ε) := by ring
        _ = 2 * (X : ℝ) ^ (4147 / 4150 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (4147 / 4150 + ε : ℝ) ≤ (X : ℝ) ^ (165927 / 166000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    linarith only [hmul, hpow]
  have hterm2 : (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) * (X : ℝ) ^ ε ≤
      16 * (X : ℝ) ^ (165927 / 166000 : ℝ) := by
    have hident : 4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4))) =
        16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ)) := by
      field_simp [hMout_pos.ne', hX_pos.ne']
      ring
    rw [hident]
    have hpow3 : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 ≤ (X : ℝ) ^ (141 / 83 : ℝ) := by
      have h1 : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 ≤ ((X : ℝ) ^ (47 / 83 : ℝ)) ^ 3 := by gcongr
      rw [← Real.rpow_natCast ((X : ℝ) ^ (47 / 83 : ℝ)), ← Real.rpow_mul hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hnum : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ) ≤
        (X : ℝ) ^ (141 / 83 : ℝ) * (X : ℝ) ^ (47 / 166 : ℝ) :=
      mul_le_mul hpow3 hMin_hi hMin_pos.le (by positivity)
    have hdiv : (((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ) ≤
        (X : ℝ) ^ (163 / 166 : ℝ) := by
      have h1 : (X : ℝ) ^ (141 / 83 : ℝ) * (X : ℝ) ^ (47 / 166 : ℝ) / (X : ℝ) =
          (X : ℝ) ^ (163 / 166 : ℝ) := by
        rw [← Real.rpow_add hX_pos,
          show (X : ℝ) ^ (141 / 83 + 47 / 166 : ℝ) / (X : ℝ) =
            (X : ℝ) ^ (141 / 83 + 47 / 166 : ℝ) / (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hX_pos]
        norm_num
      linarith only [div_le_div_of_nonneg_right hnum hX_pos.le, h1]
    have hmul : (16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ))) * (X : ℝ) ^ ε ≤
        16 * (X : ℝ) ^ (163 / 166 + ε : ℝ) := by
      calc (16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ))) * (X : ℝ) ^ ε
          ≤ (16 * (X : ℝ) ^ (163 / 166 : ℝ)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num))
              (Real.rpow_nonneg hX_pos.le _)
        _ = 16 * ((X : ℝ) ^ (163 / 166 : ℝ) * (X : ℝ) ^ ε) := by ring
        _ = 16 * (X : ℝ) ^ (163 / 166 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (163 / 166 + ε : ℝ) ≤ (X : ℝ) ^ (165927 / 166000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    linarith only [hmul, hpow]
  have hterm3 : (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε ≤ 3 * (X : ℝ) ^ (165927 / 166000 : ℝ) := by
    have hnum : ((X : ℝ) / 4) * (Q : ℝ) ≤ (X : ℝ) ^ (4703 / 4150 : ℝ) := by
      have h1 : ((X : ℝ) / 4) * (Q : ℝ) ≤ (X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) :=
        mul_le_mul (by linarith only [hX_pos]) hQ_hi (Nat.cast_nonneg _) hX_pos.le
      have h2 : (X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) = (X : ℝ) ^ (4703 / 4150 : ℝ) := by
        rw [show (X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) =
            (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos]
        norm_num
      linarith only [h1, h2]
    have hdiv : ((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ) ≤
        (X : ℝ) ^ (4703 / 4150 : ℝ) / ((X : ℝ) ^ (39 / 166 : ℝ) / 3) :=
      (div_le_div_of_nonneg_right hnum hMout_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hMout_lo)
    have hEq : (X : ℝ) ^ (4703 / 4150 : ℝ) / ((X : ℝ) ^ (39 / 166 : ℝ) / 3) =
        3 * (X : ℝ) ^ (7456 / 8300 : ℝ) := by
      rw [show (X : ℝ) ^ (4703 / 4150 : ℝ) / ((X : ℝ) ^ (39 / 166 : ℝ) / 3) =
          3 * ((X : ℝ) ^ (4703 / 4150 : ℝ) / (X : ℝ) ^ (39 / 166 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε ≤
        3 * (X : ℝ) ^ (7456 / 8300 + ε : ℝ) := by
      calc (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε
          ≤ (3 * (X : ℝ) ^ (7456 / 8300 : ℝ)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (hdiv.trans hEq.le) (Real.rpow_nonneg hX_pos.le _)
        _ = 3 * ((X : ℝ) ^ (7456 / 8300 : ℝ) * (X : ℝ) ^ ε) := by ring
        _ = 3 * (X : ℝ) ^ (7456 / 8300 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (7456 / 8300 + ε : ℝ) ≤ (X : ℝ) ^ (165927 / 166000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    linarith only [hmul, hpow]
  have hterm4 : (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
      Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) * (X : ℝ) ^ ε ≤
      (X : ℝ) ^ (165927 / 166000 : ℝ) := by
    set W : ℝ := (M_out : ℝ) * (M_in : ℝ) ^ 2
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hsqrt_le_full : Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W) ≤ Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := by
      apply Real.sqrt_le_sqrt
      gcongr
      linarith only [hX_pos]
    have hW_mul : W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by
      calc W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W)
          = Real.sqrt (W ^ 2) * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := by rw [Real.sqrt_sq hW_pos.le]
        _ = Real.sqrt (W ^ 2 * ((X : ℝ) * (Q : ℝ) / W)) := (Real.sqrt_mul (sq_nonneg W) _).symm
        _ = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by congr 1; field_simp [hW_pos.ne']
    have hW_le : W ≤ (X : ℝ) ^ (141 / 166 : ℝ) := by
      have h1 : W = ((M_in : ℝ) * (M_out : ℝ)) * (M_in : ℝ) := by dsimp [W]; ring
      rw [h1]
      have h2 := mul_le_mul hprod_hi hMin_hi hMin_pos.le (by positivity)
      have h3 : (X : ℝ) ^ (47 / 83 : ℝ) * (X : ℝ) ^ (47 / 166 : ℝ) = (X : ℝ) ^ (141 / 166 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      linarith only [h2, h3]
    have hprod_le : W * ((X : ℝ) * (Q : ℝ)) ≤ ((X : ℝ) ^ (4114 / 4150 : ℝ)) ^ 2 := by
      have h1 : W * ((X : ℝ) * (Q : ℝ)) ≤
          (X : ℝ) ^ (141 / 166 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) :=
        mul_le_mul hW_le (mul_le_mul_of_nonneg_left hQ_hi hX_pos.le) (by positivity) (by positivity)
      have h2 : (X : ℝ) ^ (141 / 166 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) =
          (X : ℝ) ^ (8228 / 4150 : ℝ) := by
        rw [show (X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) =
            (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        norm_num
      have h3 : ((X : ℝ) ^ (4114 / 4150 : ℝ)) ^ 2 = (X : ℝ) ^ (8228 / 4150 : ℝ) := by
        rw [rpow_sq_eq_t172 hX_pos.le]; norm_num
      linarith only [h1, h2, h3]
    have hsqrt_le : W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W) ≤ (X : ℝ) ^ (4114 / 4150 : ℝ) := by
      calc W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W)
          ≤ W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := mul_le_mul_of_nonneg_left hsqrt_le_full hW_pos.le
        _ = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := hW_mul
        _ ≤ Real.sqrt (((X : ℝ) ^ (4114 / 4150 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = (X : ℝ) ^ (4114 / 4150 : ℝ) := Real.sqrt_sq (Real.rpow_nonneg hX_pos.le _)
    have hmul : (W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W)) * (X : ℝ) ^ ε ≤
        (X : ℝ) ^ (4114 / 4150 + ε : ℝ) := by
      calc (W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W)) * (X : ℝ) ^ ε
          ≤ (X : ℝ) ^ (4114 / 4150 : ℝ) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (4114 / 4150 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (4114 / 4150 + ε : ℝ) ≤ (X : ℝ) ^ (165927 / 166000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    exact hmul.trans hpow
  have hbr1 :
      ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
        (8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) +
          128 * (M_in : ℝ) * (Q : ℝ) *
            (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
              64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
              800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) ≤
        ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
          (8 * (M_out : ℝ) * (M_in : ℝ) * (2 * L1) +
            128 * (M_in : ℝ) * (Q : ℝ) *
              (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
                800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) := by
    have h1log : 8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) ≤
        8 * (M_out : ℝ) * (M_in : ℝ) * (2 * L1) :=
      mul_le_mul_of_nonneg_left hlog2Min (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add h1log le_rfl) (by positivity)
  have hid :
      ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
        (8 * (M_out : ℝ) * (M_in : ℝ) * (2 * L1) +
          128 * (M_in : ℝ) * (Q : ℝ) *
            (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
              64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
              800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) =
        16 * L1 * (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) +
          4096 * (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) +
          8192 * (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) +
          102400 * (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) := by
    field_simp [hQ_pos.ne', hMout_pos.ne', hMin_pos.ne', hX_pos.ne']
    ring
  have hmul_eps := mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hX_pos.le ε)
  rw [hid] at hmul_eps
  have hdistrib :
      (16 * L1 * (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) +
          4096 * (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) +
          8192 * (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) +
          102400 * (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) * (X : ℝ) ^ ε =
        16 * L1 * ((((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε) +
          4096 * ((4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) * (X : ℝ) ^ ε) +
          8192 * ((((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε) +
          102400 * ((((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) * (X : ℝ) ^ ε) := by
    ring
  rw [hdistrib] at hmul_eps
  have hX28_nn : 0 ≤ (X : ℝ) ^ (165927 / 166000 : ℝ) := Real.rpow_nonneg hX_pos.le _
  have hX_le_L1 : (X : ℝ) ^ (165927 / 166000 : ℝ) ≤ L1 * (X : ℝ) ^ (165927 / 166000 : ℝ) :=
    le_mul_of_one_le_left hX28_nn hL1_ge1
  have hterm1_L :
      16 * L1 * ((((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε) ≤
        32 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hterm1 (by linarith : 0 ≤ 16 * L1)
    linarith only [this]
  linarith only [hmul_eps, hterm1_L, hterm2, hterm3, hterm4, hX_le_L1]

private lemma norm_sum_typeII_block_47_83_t172
    (χ : ℕ → ℝ) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 2000 : ℝ))
    {X H₀ M₁ R₁ K_lo K_hi V_cut Q J2 : ℕ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hH₀ : 1 ≤ H₀) (hM₁5 : 5 ≤ M₁) (hR₁5 : 5 ≤ R₁)
    (hV1 : 1 ≤ V_cut) (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (553 / 4150 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hQM : Q ≤ M₁) (hQR : Q ≤ R₁)
    (hK_lo : (X : ℝ) ^ (39 / 83 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ)) :
    ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
      (1 / (h : ℝ)) * ‖typeIIBlockZ_47_83_t172 χ V_cut M₁ R₁ K_lo K_hi (X : ℝ) h‖ ≤
      2000 * C₀ * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  by_cases hMR_le : M₁ * R₁ ≤ K_hi
  · by_cases h4MR_gt : K_lo < 4 * M₁ * R₁
    · have hK_hi_le_X : K_hi ≤ X := by
        have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (47 / 83 : ℝ) ≤ 1)).trans
            (by rw [Real.rpow_one]))
        exact_mod_cast h1
      have hM₁_le_X : M₁ ≤ X :=
        (Nat.le_mul_of_pos_right M₁ (by omega : 0 < R₁)).trans (hMR_le.trans hK_hi_le_X)
      have hR₁_le_X : R₁ ≤ X :=
        (Nat.le_mul_of_pos_left R₁ (by omega : 0 < M₁)).trans (hMR_le.trans hK_hi_le_X)
      have hV_le_X : V_cut ≤ X := by
        have h1 : (V_cut : ℝ) ≤ (X : ℝ) := hV_hi.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (553 / 4150 : ℝ) ≤ 1)).trans
            (by rw [Real.rpow_one]))
        exact_mod_cast h1
      have hMR_rpow : (M₁ : ℝ) * (R₁ : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ) :=
        (by exact_mod_cast hMR_le : (M₁ : ℝ) * (R₁ : ℝ) ≤ (K_hi : ℝ)).trans hK_hi
      have h4MR_rpow : (X : ℝ) ^ (39 / 83 : ℝ) / 2 ≤ 4 * ((M₁ : ℝ) * (R₁ : ℝ)) := by
        have h1 : (K_lo : ℝ) < ((4 * M₁ * R₁ : ℕ) : ℝ) := by exact_mod_cast h4MR_gt
        push_cast at h1
        linarith only [hK_lo, h1]
      have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
      let Z := typeIIBlockZ_47_83_t172 χ V_cut M₁ R₁ K_lo K_hi (X : ℝ)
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
      have hΛ_bound : ∀ {B : ℕ}, B ≤ X → ∀ r ∈ Finset.Ico B (2 * B),
          |χ r * ArithmeticFunction.vonMangoldt r| ≤ L1 := by
        intro B hBX r hr
        have hr_mem := Finset.mem_Ico.mp hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by
          have : 1 ≤ r := by
            have hB_pos : 0 < B := by omega
            omega
          exact_mod_cast this
        have hr_le : r ≤ 2 * X := le_trans hr_mem.2.le (Nat.mul_le_mul_left 2 hBX)
        have hlogr : Real.log (r : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hr_pos (by exact_mod_cast hr_le)
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := r)
        have hmul_le := mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := r)) (hχ_abs r)
        linarith only [hmul_le, hΛ, hlogr, hlog2, Real.log_two_lt_d9]
      have hlog2_bound : ∀ {B : ℕ}, 1 ≤ B → B ≤ X → 1 + Real.log (2 * (B : ℝ)) ≤ 2 * L1 := by
        intro B hB1 hBX
        have hle : Real.log (2 * (B : ℝ)) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * B))
            (by exact_mod_cast (by omega : 2 * B ≤ 2 * X))
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        linarith only [hle, hlog2, Real.log_two_lt_d9, hL1_ge1]
      rcases le_or_gt R₁ M₁ with hRM | hMR
      · have hQ_le_2HR : Q ≤ 2 * H₀ * R₁ := by
          calc Q ≤ R₁ := hQR
            _ = 1 * R₁ := (one_mul R₁).symm
            _ ≤ (2 * H₀) * R₁ := Nat.mul_le_mul_right R₁ (by omega)
        have hdisp := norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
          (H₀ := H₀) (M₁ := M₁) (M₂ := 2 * M₁) (R := R₁) (K₁ := K_lo) (K₂ := K_hi) (Q := Q)
          (X := (X : ℝ) / 4) (B_max := L1)
          (fun m ↦ χ m * vaughanTypeIICoeff V_cut m) η
          (fun r ↦ χ r * ArithmeticFunction.vonMangoldt r)
          hH₀ hM₁5 (by omega : M₁ ≤ 2 * M₁) le_rfl (by omega : 1 ≤ R₁) hQ1 hQ_le_2HR hX4_pos
          (by linarith only [hL1_ge1]) hη_norm (hΛ_bound hR₁_le_X)
        have hsum_swap :
            ∑ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h =
              ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                  ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                    ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                      η h * ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                        Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
          have hstep : ∀ h ∈ Finset.Ico H₀ (2 * H₀),
              η h * Z h =
                ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                  ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                    ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                      η h * ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                        Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
            intro h _
            dsimp [Z, typeIIBlockZ_47_83_t172]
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
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                  η h * ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                    Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))‖
        have hre_le :
            (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) ≤
              (1 / (H₀ : ℝ)) * S_norm := by
          rw [hsum_re]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsum_swap]
          exact Complex.re_le_norm _
        have hA_sum : ∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2 ≤
            4 * (M₁ : ℝ) * L1 ^ 3 := by
          have hpt : ∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2 ≤
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff V_cut m) ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [mul_pow]
            have hχ_sq : (χ m) ^ 2 ≤ 1 := by
              rw [← sq_abs (χ m)]
              exact (pow_le_pow_left₀ (abs_nonneg _) (hχ_abs m) 2).trans_eq (one_pow 2)
            exact mul_le_of_le_one_left (sq_nonneg _) hχ_sq
          have h1 := sum_sq_vaughanTypeIICoeff_Ico_le_pure hV1 (by omega : 1 ≤ M₁)
          have hV_pos : (0 : ℝ) < (V_cut : ℝ) := by exact_mod_cast hV1
          have hlogV : 1 + Real.log (V_cut : ℝ) ≤ L1 := by
            have hle := Real.log_le_log hV_pos (by exact_mod_cast hV_le_X : (V_cut : ℝ) ≤ (X : ℝ))
            linarith only [hle]
          have hlogV_nn : 0 ≤ 1 + Real.log (V_cut : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast hV1 : (1 : ℝ) ≤ (V_cut : ℝ))
            linarith
          have hcube : (1 + Real.log (V_cut : ℝ)) ^ 3 ≤ L1 ^ 3 := by gcongr
          calc ∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2
              ≤ ∑ m ∈ Finset.Ico M₁ (2 * M₁), (vaughanTypeIICoeff V_cut m) ^ 2 := hpt
            _ ≤ 4 * (M₁ : ℝ) * (1 + Real.log (V_cut : ℝ)) ^ 3 := h1
            _ ≤ 4 * (M₁ : ℝ) * L1 ^ 3 := by gcongr
        have hcancel :
            (1 / (H₀ : ℝ) ^ 2) *
              ((4 * (H₀ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                  (8 * ((2 * M₁ - M₁ : ℕ) : ℝ) * (H₀ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                    128 * (H₀ : ℝ) * (R₁ : ℝ) * (Q : ℝ) *
                      (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                        64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                        800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))))) =
              (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                (8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                  128 * (R₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                      64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) := by
          have hM_sub : ((2 * M₁ - M₁ : ℕ) : ℝ) = (M₁ : ℝ) := by
            have : 2 * M₁ - M₁ = M₁ := by omega
            rw [this]
          rw [hM_sub]
          field_simp [hH₀_pos.ne']
        have hinner_nn :
            0 ≤ 8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
              128 * (R₁ : ℝ) * (Q : ℝ) *
                (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                  64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                  800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) := by
          have : 0 ≤ Real.log (2 * (R₁ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * R₁))
          positivity
        have hpref :
            (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 ≤
              16 * L1 ^ 5 * ((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) := by
          have h1 : (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) ≤
              (4 * (R₁ : ℝ) / (Q : ℝ)) * (4 * (M₁ : ℝ) * L1 ^ 3) :=
            mul_le_mul_of_nonneg_left hA_sum (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg L1)
          linarith only [h2, show (4 * (R₁ : ℝ) / (Q : ℝ)) * (4 * (M₁ : ℝ) * L1 ^ 3) * L1 ^ 2 =
            16 * L1 ^ 5 * ((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) by ring]
        have hbr_arith := typeII_arith_bound_47_83_t172 (X := X) (Q := Q) (M_in := R₁) (M_out := M₁)
          (L1 := L1) (ε := 0) hX1 (by omega) hM₁5 hRM hQ1 hQ_lo hQ_hi
          (by rw [mul_comm]; exact hMR_rpow)
          (by linarith only [h4MR_rpow])
          hL1_ge1 (hlog2_bound (by omega) hR₁_le_X) le_rfl (by norm_num)
        rw [Real.rpow_zero, mul_one] at hbr_arith
        have hsq_bound : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 ≤
            (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ^ 2 := by
          have h1 : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 = (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 := by ring
          rw [h1]
          have h2 : (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 ≤
              (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                (8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                  128 * (R₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                      64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) := by
            have hcast2M : ((2 * M₁ : ℕ) : ℝ) = 2 * (M₁ : ℝ) := by push_cast; ring
            rw [hcast2M] at hdisp
            rw [← hcancel]
            exact mul_le_mul_of_nonneg_left hdisp (by positivity)
          have h3 : (4 * (R₁ : ℝ) / (Q : ℝ)) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), (χ m * vaughanTypeIICoeff V_cut m) ^ 2) * L1 ^ 2 *
                (8 * (M₁ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                  128 * (R₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                      64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) ≤
              16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) := by
            calc _ ≤ (16 * L1 ^ 5 * ((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ))) * _ :=
                  mul_le_mul_of_nonneg_right hpref hinner_nn
              _ = 16 * L1 ^ 5 * (((M₁ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) * _) := by ring
              _ ≤ 16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hbr_arith (by positivity)
          have h4 : 16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) ≤
              (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ^ 2 := by
            have hsq_rhs : (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ^ 2 =
                4000000 * C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (165927 / 166000 : ℝ)) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, rpow_sq_eq_t172 hX_pos.le]
              norm_num; ring
            have hC0_sq : 1 ≤ C₀ ^ 2 := one_le_pow₀ hC₀
            have hL6X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (165927 / 166000 : ℝ) := by positivity
            have hring : 16 * L1 ^ 5 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) =
                3080704 * (L1 ^ 6 * (X : ℝ) ^ (165927 / 166000 : ℝ)) := by ring
            have hcmp : 3080704 * (L1 ^ 6 * (X : ℝ) ^ (165927 / 166000 : ℝ)) ≤
                4000000 * C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (165927 / 166000 : ℝ)) := by
              nlinarith only [hC0_sq, hL6X_nn]
            rw [hsq_rhs, hring]
            exact hcmp
          exact h2.trans (h3.trans h4)
        have hnorm_bound : (1 / (H₀ : ℝ)) * S_norm ≤ 2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) :=
          (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_bound
        exact hre_le.trans hnorm_bound
      · have hQ_le_2HM : Q ≤ 2 * H₀ * M₁ := by
          calc Q ≤ M₁ := hQM
            _ = 1 * M₁ := (one_mul M₁).symm
            _ ≤ (2 * H₀) * M₁ := Nat.mul_le_mul_right M₁ (by omega)
        set B_max : ℝ := 2 * C₀ * (X : ℝ) ^ (47 / 332000 : ℝ)
        have hM₁_le_rpow : (M₁ : ℝ) ≤ (X : ℝ) ^ (47 / 166 : ℝ) := by
          have hsq1 : (M₁ : ℝ) ^ 2 ≤ (M₁ : ℝ) * (R₁ : ℝ) := by
            have : (M₁ : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hMR.le
            nlinarith only [this, show (0 : ℝ) ≤ (M₁ : ℝ) by positivity]
          have hsq2 : (M₁ : ℝ) ^ 2 ≤ ((X : ℝ) ^ (47 / 166 : ℝ)) ^ 2 := by
            rw [rpow_sq_eq_t172 hX_pos.le]
            norm_num
            exact hsq1.trans hMR_rpow
          exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq2
        have hβ_bound : ∀ m ∈ Finset.Ico M₁ (2 * M₁), |χ m * vaughanTypeIICoeff V_cut m| ≤ B_max := by
          intro m hm
          have hm_mem := Finset.mem_Ico.mp hm
          have hm1 : 1 ≤ m := by omega
          have hm_le_2M : (m : ℝ) ≤ 2 * (X : ℝ) ^ (47 / 166 : ℝ) := by
            have hm_le : (m : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hm_mem.2.le
            linarith only [hm_le, hM₁_le_rpow]
          have hm_rpow : (m : ℝ) ^ (1 / 2000 : ℝ) ≤
              (2 : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (47 / 332000 : ℝ) := by
            have h1 : (m : ℝ) ^ (1 / 2000 : ℝ) ≤ (2 * (X : ℝ) ^ (47 / 166 : ℝ)) ^ (1 / 2000 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_2M (by norm_num)
            have h2 : (2 * (X : ℝ) ^ (47 / 166 : ℝ)) ^ (1 / 2000 : ℝ) =
                (2 : ℝ) ^ (1 / 2000 : ℝ) * ((X : ℝ) ^ (47 / 166 : ℝ)) ^ (1 / 2000 : ℝ) :=
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _)
            have h3 : ((X : ℝ) ^ (47 / 166 : ℝ)) ^ (1 / 2000 : ℝ) = (X : ℝ) ^ (47 / 332000 : ℝ) := by
              rw [← Real.rpow_mul hX_pos.le]; norm_num
            rw [h2, h3] at h1
            exact h1
          have h2_le : (2 : ℝ) ^ (1 / 2000 : ℝ) ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le
              (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2000 : ℝ) ≤ 1)
          have hdiv_m : |χ m * vaughanTypeIICoeff V_cut m| ≤ C₀ * (m : ℝ) ^ (1 / 2000 : ℝ) := by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_abs m)).trans
              ((abs_vaughanTypeIICoeff_le_card_divisors_t172 V_cut m).trans (hdiv_le m hm1))
          have hX2_nn : 0 ≤ (X : ℝ) ^ (47 / 332000 : ℝ) := Real.rpow_nonneg hX_pos.le _
          have hmul : C₀ * (m : ℝ) ^ (1 / 2000 : ℝ) ≤ 2 * C₀ * (X : ℝ) ^ (47 / 332000 : ℝ) := by
            calc C₀ * (m : ℝ) ^ (1 / 2000 : ℝ)
                ≤ C₀ * ((2 : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (47 / 332000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hm_rpow (by linarith only [hC₀])
              _ ≤ C₀ * (2 * (X : ℝ) ^ (47 / 332000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le hX2_nn)
                    (by linarith only [hC₀])
              _ = 2 * C₀ * (X : ℝ) ^ (47 / 332000 : ℝ) := by ring
          exact hdiv_m.trans hmul
        have hdisp := norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
          (H₀ := H₀) (M₁ := R₁) (M₂ := 2 * R₁) (R := M₁) (K₁ := K_lo) (K₂ := K_hi) (Q := Q)
          (X := (X : ℝ) / 4) (B_max := B_max)
          (fun r ↦ χ r * ArithmeticFunction.vonMangoldt r) η
          (fun m ↦ χ m * vaughanTypeIICoeff V_cut m)
          hH₀ hR₁5 (by omega : R₁ ≤ 2 * R₁) le_rfl (by omega : 1 ≤ M₁) hQ1 hQ_le_2HM hX4_pos
          (by dsimp [B_max]; positivity) hη_norm hβ_bound
        have hsum_swap :
            ∑ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h =
              ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                    ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                      η h * ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                        Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((r * m : ℕ) : ℝ)) := by
          have hstep : ∀ h ∈ Finset.Ico H₀ (2 * H₀),
              η h * Z h =
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                    ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                      η h * ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                        Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((r * m : ℕ) : ℝ)) := by
            intro h _
            dsimp [Z, typeIIBlockZ_47_83_t172]
            have hswap_inner :
                (∑ m ∈ Finset.Ico M₁ (2 * M₁),
                  ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                    ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                      ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                        Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
                  ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                    ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                      ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((r * m : ℕ) : ℝ)) := by
              have h1 :
                  (∑ m ∈ Finset.Ico M₁ (2 * M₁),
                    ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                      ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                        ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                          Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
                    ∑ m ∈ Finset.Ico M₁ (2 * M₁), ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                      if K_lo < m * r ∧ m * r ≤ K_hi then
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                          Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))
                      else 0 := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                split_ifs <;> ring
              have h2 :
                  (∑ r ∈ Finset.Ico R₁ (2 * R₁),
                    ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                      ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((r * m : ℕ) : ℝ))) =
                    ∑ r ∈ Finset.Ico R₁ (2 * R₁), ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                      if K_lo < m * r ∧ m * r ≤ K_hi then
                        ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                          ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                          Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))
                      else 0 := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [mul_comm m r]
                split_ifs <;> ring
              rw [h1, h2, Finset.sum_comm]
            rw [hswap_inner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.mul_sum]
        set S_norm : ℝ :=
          ‖∑ r ∈ Finset.Ico R₁ (2 * R₁),
            ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
              ∑ h ∈ Finset.Ico H₀ (2 * H₀),
                ∑ m ∈ (Finset.Ico M₁ (2 * M₁)).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                  η h * ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                    Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((r * m : ℕ) : ℝ))‖
        have hre_le :
            (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) ≤
              (1 / (H₀ : ℝ)) * S_norm := by
          rw [hsum_re]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsum_swap]
          exact Complex.re_le_norm _
        have hA_sum : ∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2 ≤
            (R₁ : ℝ) * L1 ^ 2 := by
          have h1 : ∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2 ≤
              ∑ _r ∈ Finset.Ico R₁ (2 * R₁), L1 ^ 2 := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_abs := hΛ_bound hR₁_le_X r hr
            rw [← sq_abs (χ r * ArithmeticFunction.vonMangoldt r)]
            exact pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
          refine h1.trans_eq ?_
          rw [Finset.sum_const, Nat.card_Ico, show 2 * R₁ - R₁ = R₁ by omega, nsmul_eq_mul]
        have hcancel :
            (1 / (H₀ : ℝ) ^ 2) *
              ((4 * (H₀ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                  (8 * ((2 * R₁ - R₁ : ℕ) : ℝ) * (H₀ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                    128 * (H₀ : ℝ) * (M₁ : ℝ) * (Q : ℝ) *
                      (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                        64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                        800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2))))) =
              (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                (8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                  128 * (M₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                      64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2)))) := by
          have hR_sub : ((2 * R₁ - R₁ : ℕ) : ℝ) = (R₁ : ℝ) := by
            have : 2 * R₁ - R₁ = R₁ := by omega
            rw [this]
          rw [hR_sub]
          field_simp [hH₀_pos.ne']
        have hinner_nn :
            0 ≤ 8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
              128 * (M₁ : ℝ) * (Q : ℝ) *
                (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                  64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                  800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2))) := by
          have : 0 ≤ Real.log (2 * (M₁ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M₁))
          positivity
        have hB_max_sq : B_max ^ 2 = 4 * C₀ ^ 2 * (X : ℝ) ^ (47 / 166000 : ℝ) := by
          dsimp [B_max]
          rw [mul_pow, mul_pow, rpow_sq_eq_t172 hX_pos.le]
          norm_num
        have hpref :
            (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 ≤
              16 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (47 / 166000 : ℝ) * ((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) := by
          have h1 : (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) ≤
              (4 * (M₁ : ℝ) / (Q : ℝ)) * ((R₁ : ℝ) * L1 ^ 2) :=
            mul_le_mul_of_nonneg_left hA_sum (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg B_max)
          rw [hB_max_sq] at h2 ⊢
          linarith only [h2, show (4 * (M₁ : ℝ) / (Q : ℝ)) * ((R₁ : ℝ) * L1 ^ 2) *
              (4 * C₀ ^ 2 * (X : ℝ) ^ (47 / 166000 : ℝ)) =
            16 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (47 / 166000 : ℝ) * ((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) by ring]
        have hbr_arith := typeII_arith_bound_47_83_t172 (X := X) (Q := Q) (M_in := M₁) (M_out := R₁)
          (L1 := L1) (ε := 47 / 166000) hX1 (by omega) hR₁5 hMR.le hQ1 hQ_lo hQ_hi
          hMR_rpow h4MR_rpow hL1_ge1 (hlog2_bound (by omega) hM₁_le_X) (by norm_num) (by norm_num)
        have hsq_bound : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 ≤
            (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ^ 2 := by
          have h1 : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 = (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 := by ring
          rw [h1]
          have h2 : (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 ≤
              (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                (8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                  128 * (M₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                      64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2)))) := by
            have hcast2R : ((2 * R₁ : ℕ) : ℝ) = 2 * (R₁ : ℝ) := by push_cast; ring
            rw [hcast2R] at hdisp
            rw [← hcancel]
            exact mul_le_mul_of_nonneg_left hdisp (by positivity)
          have h3 : (4 * (M₁ : ℝ) / (Q : ℝ)) *
                (∑ r ∈ Finset.Ico R₁ (2 * R₁), (χ r * ArithmeticFunction.vonMangoldt r) ^ 2) * B_max ^ 2 *
                (8 * (R₁ : ℝ) * (M₁ : ℝ) * (1 + Real.log (2 * (M₁ : ℝ))) +
                  128 * (M₁ : ℝ) * (Q : ℝ) *
                    (32 * (((2 * R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                      64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) +
                      800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M₁ : ℝ) ^ 2)))) ≤
              16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) := by
            calc _ ≤ (16 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (47 / 166000 : ℝ) *
                    ((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ))) * _ :=
                  mul_le_mul_of_nonneg_right hpref hinner_nn
              _ = 16 * C₀ ^ 2 * L1 ^ 2 *
                    (((R₁ : ℝ) * (M₁ : ℝ) / (Q : ℝ)) * _ * (X : ℝ) ^ (47 / 166000 : ℝ)) := by ring
              _ ≤ 16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hbr_arith (by positivity)
          have h4 : 16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) ≤
              (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ^ 2 := by
            have hsq_rhs : (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ^ 2 =
                4000000 * C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (165927 / 166000 : ℝ)) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, rpow_sq_eq_t172 hX_pos.le]
              norm_num; ring
            have hL3_le_6 : L1 ^ 3 ≤ L1 ^ 6 := pow_le_pow_right₀ hL1_ge1 (by omega)
            have hring : 16 * C₀ ^ 2 * L1 ^ 2 * (192544 * L1 * (X : ℝ) ^ (165927 / 166000 : ℝ)) =
                3080704 * (C₀ ^ 2 * (X : ℝ) ^ (165927 / 166000 : ℝ)) * L1 ^ 3 := by ring
            have hcmp1 : 3080704 * (C₀ ^ 2 * (X : ℝ) ^ (165927 / 166000 : ℝ)) * L1 ^ 3 ≤
                3080704 * (C₀ ^ 2 * (X : ℝ) ^ (165927 / 166000 : ℝ)) * L1 ^ 6 :=
              mul_le_mul_of_nonneg_left hL3_le_6 (by positivity)
            have hL6_nn : 0 ≤ C₀ ^ 2 * (L1 ^ 6 * (X : ℝ) ^ (165927 / 166000 : ℝ)) := by positivity
            rw [hsq_rhs, hring]
            linarith only [hcmp1, hL6_nn]
          exact h2.trans (h3.trans h4)
        have hnorm_bound : (1 / (H₀ : ℝ)) * S_norm ≤ 2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) :=
          (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_bound
        exact hre_le.trans hnorm_bound
    · have h4MR_le : 4 * M₁ * R₁ ≤ K_lo := le_of_not_gt h4MR_gt
      have hZ_zero : ∀ h : ℕ, typeIIBlockZ_47_83_t172 χ V_cut M₁ R₁ K_lo K_hi (X : ℝ) h = 0 := by
        intro h
        unfold typeIIBlockZ_47_83_t172
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm2 : m < 2 * M₁ := (Finset.mem_Ico.mp hm).2
        have hemp : (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro r hr hP
          have hr2 : r < 2 * R₁ := (Finset.mem_Ico.mp hr).2
          have hmr : m * r < 4 * M₁ * R₁ := by nlinarith only [hm2, hr2]
          omega
        rw [hemp, Finset.sum_empty, mul_zero]
      have hsum0 : ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
          (1 / (h : ℝ)) * ‖typeIIBlockZ_47_83_t172 χ V_cut M₁ R₁ K_lo K_hi (X : ℝ) h‖ = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by rw [hZ_zero h, norm_zero, mul_zero]
      rw [hsum0]
      have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
      positivity
  · have hK_lt : K_hi < M₁ * R₁ := lt_of_not_ge hMR_le
    have hZ_zero : ∀ h : ℕ, typeIIBlockZ_47_83_t172 χ V_cut M₁ R₁ K_lo K_hi (X : ℝ) h = 0 := by
      intro h
      unfold typeIIBlockZ_47_83_t172
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1 : M₁ ≤ m := (Finset.mem_Ico.mp hm).1
      have hemp : (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr hP
        have hr1 : R₁ ≤ r := (Finset.mem_Ico.mp hr).1
        have hmr : K_hi < m * r := lt_of_lt_of_le hK_lt (Nat.mul_le_mul hm1 hr1)
        omega
      rw [hemp, Finset.sum_empty, mul_zero]
    have hsum0 : ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
        (1 / (h : ℝ)) * ‖typeIIBlockZ_47_83_t172 χ V_cut M₁ R₁ K_lo K_hi (X : ℝ) h‖ = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by rw [hZ_zero h, norm_zero, mul_zero]
    rw [hsum0]
    have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
    positivity

private lemma sum_inv_norm_band_exp_le_of_typeI_t172
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 2000 : ℝ))
    {X K_lo K_hi : ℕ} (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ))
    (hK_lo_lo : (X : ℝ) ^ (39 / 83 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ)) (_hK_lt : K_lo < K_hi) :
    let J := Nat.floor ((X : ℝ) ^ (133 / 2000 : ℝ))
    ∑ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) *
        ‖∑ k ∈ Finset.Ioc K_lo K_hi,
          ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
      26000000 * C₀ * (1 + Real.log (X : ℝ)) ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
  obtain ⟨hX2, _, hJ_rpow, hV_rpow, hdiff, _⟩ := rpow_bounds_of_two_pow_200000_t172 hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set J : ℕ := Nat.floor ((X : ℝ) ^ (133 / 2000 : ℝ))
  set V_cut : ℕ := Nat.floor ((X : ℝ) ^ (553 / 4150 : ℝ))
  set Q : ℕ := V_cut
  have hJ_bd := floor_bounds_of_ge_t172 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (133 / 2000 : ℝ))
  have hJ_ge2 : 2 ≤ J := by
    have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ_rpow]
    exact_mod_cast h1
  have hV_bd := floor_bounds_of_ge_t172 (by linarith only [hV_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
  have hV_ge4 : 4 ≤ V_cut := by
    have h1 : (4 : ℝ) ≤ (V_cut : ℝ) := by dsimp [V_cut]; linarith only [hV_bd.1, hV_rpow]
    exact_mod_cast h1
  have hV_lt_K_lo : V_cut < K_lo := by
    have hV_le_K : (V_cut : ℝ) < (K_lo : ℝ) := by
      have h1 : (X : ℝ) ^ (553 / 4150 : ℝ) * 4 ≤ (X : ℝ) ^ (39 / 83 : ℝ) := by
        have ha : (X : ℝ) ^ (553 / 4150 : ℝ) * 4 ≤
            (X : ℝ) ^ (553 / 4150 : ℝ) * (X : ℝ) ^ (422 / 2075 : ℝ) :=
          mul_le_mul_of_nonneg_left (le_trans (by norm_num) hdiff) (Real.rpow_nonneg hX_pos.le _)
        have hb : (X : ℝ) ^ (553 / 4150 : ℝ) * (X : ℝ) ^ (422 / 2075 : ℝ) =
            (X : ℝ) ^ (1397 / 4150 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hc : (X : ℝ) ^ (1397 / 4150 : ℝ) ≤ (X : ℝ) ^ (39 / 83 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        linarith only [ha, hb, hc]
      linarith only [hV_bd.2, hK_lo_lo, h1, hV_rpow]
    exact_mod_cast hV_le_K
  set S_band : Finset ℕ := Finset.Ioc K_lo K_hi
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hv_split : ∀ h ∈ Finset.Icc 1 (2 * J),
      ‖∑ k ∈ S_band, ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
      ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))‖ +
      ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ +
      ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ := by
    intro h _
    set y : ℝ := (h : ℝ) * ((X : ℝ) / 4)
    have hv_sum :
        (∑ k ∈ S_band, ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))) =
          (∑ k ∈ S_band,
            ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
              (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ)))) -
          (∑ k ∈ S_band,
            ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
              ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_band,
            ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_gt : V_cut < k := lt_trans hV_lt_K_lo (Finset.mem_Ioc.mp hk).1
      have hk_v := vaughan_vonMangoldt_eq (by omega : 1 ≤ V_cut) hk_gt
      have hk_C : ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) =
          ((∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
            χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) -
          ((∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
            χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) -
          ((∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) := by
        rw [hk_v]
        simp_rw [mul_sub, Finset.mul_sum, mul_assoc]
        push_cast
        rfl
      rw [hk_C]
      simp_rw [sub_mul, Complex.ofReal_sum, Finset.sum_mul]
    rw [hv_sum]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
    have h1 := sum_inv_Icc_one_le_t172 (by omega : 1 ≤ 2 * J)
    have hJ_le_X : 2 * J ≤ 2 * X := by
      have h1' : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (133 / 2000 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      have : J ≤ X := by exact_mod_cast h1'
      omega
    have h2 : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) (by exact_mod_cast hJ_le_X)
    have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) hX_pos.ne'
    have h1' : ∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log ((2 * J : ℕ) : ℝ) := h1
    linarith only [h1', h2, hlog2, Real.log_two_lt_d9, hL1_ge1]
  have hy_bounds : ∀ h ∈ Finset.Icc 1 (2 * J),
      (X : ℝ) / 4 ≤ (h : ℝ) * ((X : ℝ) / 4) ∧
        (h : ℝ) * ((X : ℝ) / 4) ≤ 2 * (X : ℝ) ^ (2133 / 2000 : ℝ) := by
    intro h hh
    have hh_mem := Finset.mem_Icc.mp hh
    have hy_lo : (X : ℝ) / 4 ≤ (h : ℝ) * ((X : ℝ) / 4) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
      nlinarith only [hh1, hX_pos]
    have hy_hi : (h : ℝ) * ((X : ℝ) / 4) ≤ 2 * (X : ℝ) ^ (2133 / 2000 : ℝ) := by
      have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
      have h1 : (h : ℝ) * ((X : ℝ) / 4) ≤ (2 * (X : ℝ) ^ (133 / 2000 : ℝ)) * (X : ℝ) :=
        mul_le_mul (hh2.trans (by linarith only [hJ_bd.2])) (by linarith only [hX_pos])
          (by positivity) (by positivity)
      have h2 : (2 * (X : ℝ) ^ (133 / 2000 : ℝ)) * (X : ℝ) = 2 * (X : ℝ) ^ (2133 / 2000 : ℝ) := by
        rw [mul_assoc, show (X : ℝ) ^ (133 / 2000 : ℝ) * (X : ℝ) =
            (X : ℝ) ^ (133 / 2000 : ℝ) * (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos]
        norm_num
      exact h1.trans h2.le
    exact ⟨hy_lo, hy_hi⟩
  have hI1_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))‖ ≤
        12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))‖ ≤
          3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
      intro h hh
      rcases hy_bounds h hh with ⟨hy_lo, hy_hi⟩
      exact norm_sum_I_one_band_le_47_83_t172 hχ_mul hχ_abs hTypeI
        hX2 hdiff hK_hi hK_lo_lo hV_bd.2 (by omega) hy_lo hy_hi
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ)) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * L1) * (3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by ring
  have hI2_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
        12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
          3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
      intro h hh
      rcases hy_bounds h hh with ⟨hy_lo, hy_hi⟩
      exact norm_sum_I_two_band_le_47_83_t172 hχ_mul hχ_abs hTypeI
        hX2 hdiff hK_hi hK_lo_lo hV_bd.2 (by omega) hy_lo hy_hi
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ)) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * L1) * (3200000 * L1 ^ 2 * (X : ℝ) ^ (165927 / 332000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by ring
  have hII_sum :
      ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
        16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    set A₀ : ℕ := V_cut + 1
    set L_K : ℕ := Nat.log 2 K_hi + 1
    set L_H : ℕ := Nat.log 2 (2 * J) + 1
    set M_top : ℕ := 2 ^ L_K * A₀
    have hK_lt_Mtop : K_hi < M_top := by
      have h1 : K_hi < 2 ^ L_K := Nat.lt_pow_succ_log_self (by norm_num) K_hi
      have h2 : 2 ^ L_K ≤ 2 ^ L_K * A₀ := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hbij : ∀ h : ℕ,
        (∑ k ∈ S_band,
          ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) =
          ∑ m ∈ Finset.Ico A₀ M_top,
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ)) := by
      intro h
      have hrhs_pull :
          (∑ m ∈ Finset.Ico A₀ M_top,
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Ico A₀ M_top,
            ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
              ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
                (((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))) :=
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
        rcases hx with ⟨⟨hK, hS_k⟩, ⟨hmul, _⟩, hV_1, hV_2⟩
        have hm_le_k : x.2.1 ≤ x.1 := by rw [← hmul]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hr_le_k : x.2.2 ≤ x.1 := by rw [← hmul]; exact Nat.le_mul_of_pos_left _ (by omega)
        have hK_lt' : K_lo < x.2.1 * x.2.2 := by rw [hmul]; exact hK
        have hS_le : x.2.1 * x.2.2 ≤ K_hi := by rw [hmul]; exact hS_k
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter]
        exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, hK_lt', hS_le⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hz
        rcases hz with ⟨⟨hmA, _⟩, ⟨⟨hrA, _⟩, hK_lt', hS_le⟩⟩
        have hne : z.1 * z.2 ≠ 0 := by omega
        simp only [Finset.mem_sigma, S_band, Finset.mem_Ioc, Finset.mem_filter,
          Nat.mem_divisorsAntidiagonal]
        exact ⟨⟨hK_lt', hS_le⟩, ⟨by simp [hne], by omega, by omega⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
        ext <;> simp [hx.2.1.1]
      · simp
      · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
        have hmul : x.2.1 * x.2.2 = x.1 := hx.2.1.1
        rw [← hmul, hχ_mul x.2.1 x.2.2]
        push_cast
        rw [mul_comm (h : ℝ) ((X : ℝ) / 4)]
        ring
    have hsplit_mr : ∀ h : ℕ,
        ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
          ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K,
            ‖typeIIBlockZ_47_83_t172 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi (X : ℝ) h‖ := by
      intro h
      rw [hbij h]
      let f_mr : ℕ → ℕ → ℂ := fun m r ↦
        if K_lo < m * r ∧ m * r ≤ K_hi then
          ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
            (((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
              Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ)))
        else 0
      have hrewrite :
          (∑ m ∈ Finset.Ico A₀ M_top,
            ((χ m * vaughanTypeIICoeff V_cut m : ℝ) : ℂ) *
              ∑ r ∈ (Finset.Ico A₀ M_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                ((χ r * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (((X : ℝ) / 4) * (h : ℝ) / ((m * r : ℕ) : ℝ))) =
            ∑ m ∈ Finset.Ico A₀ (2 ^ L_K * A₀), ∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [hrewrite, sum_Ico_pure_dyadic_complex_t172 A₀ L_K
        (fun m ↦ ∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r)]
      have hinner : ∀ a ∈ Finset.range L_K,
          (∑ m ∈ Finset.Ico (2 ^ a * A₀) (2 ^ (a + 1) * A₀),
            ∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r) =
            ∑ b ∈ Finset.range L_K,
              typeIIBlockZ_47_83_t172 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi (X : ℝ) h := by
        intro a _
        have h1 : ∀ m : ℕ,
            (∑ r ∈ Finset.Ico A₀ (2 ^ L_K * A₀), f_mr m r) =
              ∑ b ∈ Finset.range L_K,
                ∑ r ∈ Finset.Ico (2 ^ b * A₀) (2 ^ (b + 1) * A₀), f_mr m r :=
          fun m ↦ sum_Ico_pure_dyadic_complex_t172 A₀ L_K (f_mr m)
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        unfold typeIIBlockZ_47_83_t172
        rw [show 2 * (2 ^ a * A₀) = 2 ^ (a + 1) * A₀ by ring]
        rw [show 2 * (2 ^ b * A₀) = 2 ^ (b + 1) * A₀ by ring]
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
          ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
          ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
            ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
              (1 / (h : ℝ)) *
                ‖typeIIBlockZ_47_83_t172 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi (X : ℝ) h‖ := by
      have h1 :
          ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
            ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
            ∑ h ∈ Finset.Icc 1 (2 * J),
              ∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K,
                (1 / (h : ℝ)) *
                  ‖typeIIBlockZ_47_83_t172 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi (X : ℝ) h‖ := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hm := mul_le_mul_of_nonneg_left (hsplit_mr h) (by positivity : 0 ≤ (1 / (h : ℝ)))
        simp_rw [Finset.mul_sum] at hm
        exact hm
      refine h1.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hIcc_H, Finset.sum_filter, sum_Ico_pure_dyadic_real_t172 1 L_H]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [mul_one, show 2 ^ (c + 1) = 2 * 2 ^ c by ring, Finset.sum_filter]
    have hblock_all : ∀ a ∈ Finset.range L_K, ∀ b ∈ Finset.range L_K, ∀ c ∈ Finset.range L_H,
        ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
          (1 / (h : ℝ)) *
            ‖typeIIBlockZ_47_83_t172 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi (X : ℝ) h‖ ≤
          2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
      intro a _ b _ c _
      set M₁ : ℕ := 2 ^ a * A₀
      set R₁ : ℕ := 2 ^ b * A₀
      set H₀ : ℕ := 2 ^ c
      have hH₀ : 1 ≤ H₀ := Nat.one_le_pow c 2 (by norm_num)
      have hA_le_M : A₀ ≤ M₁ := Nat.le_mul_of_pos_left A₀ (Nat.one_le_pow a 2 (by norm_num))
      have hA_le_R : A₀ ≤ R₁ := Nat.le_mul_of_pos_left A₀ (Nat.one_le_pow b 2 (by norm_num))
      have hM₁5 : 5 ≤ M₁ := by omega
      have hR₁5 : 5 ≤ R₁ := by omega
      have hQM : Q ≤ M₁ := by dsimp [Q, A₀] at hA_le_M ⊢; omega
      have hQR : Q ≤ R₁ := by dsimp [Q, A₀] at hA_le_R ⊢; omega
      exact norm_sum_typeII_block_47_83_t172 χ hχ_abs hC₀ hdiv_le hX1 hH₀ hM₁5 hR₁5
        (by omega) hV_bd.2 (by omega) hV_bd.1 hV_bd.2 hQM hQR hK_lo_lo hK_hi
    have hK_le_2X : K_hi ≤ 2 * X := by
      have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (47 / 83 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      have hK_le_X : K_hi ≤ X := by exact_mod_cast h1
      omega
    have hJ_le_X : J ≤ X := by
      have h1 : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (133 / 2000 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hLK_le : (L_K : ℝ) ≤ 2 * L1 := by
      have hlog_mono : Nat.log 2 K_hi ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hK_le_2X
      have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have hnat : L_K ≤ Nat.log 2 X + 2 := by dsimp [L_K]; omega
      have hR : (L_K : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
      have hnat_log := nat_log_two_le_two_mul_log_t172 (by omega : 1 ≤ X)
      linarith only [hR, hnat_log]
    have hLH_le : (L_H : ℝ) ≤ 2 * L1 := by
      have hlog_mono : Nat.log 2 (2 * J) ≤ Nat.log 2 (2 * X) :=
        Nat.log_mono_right (by omega : 2 * J ≤ 2 * X)
      have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
        rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
      have hnat : L_H ≤ Nat.log 2 X + 2 := by dsimp [L_H]; omega
      have hR : (L_H : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
      have hnat_log := nat_log_two_le_two_mul_log_t172 (by omega : 1 ≤ X)
      linarith only [hR, hnat_log]
    have hsum_blocks :
        (∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
          ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
            (1 / (h : ℝ)) *
              ‖typeIIBlockZ_47_83_t172 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi (X : ℝ) h‖) ≤
          (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by
      have h1 :
          (∑ a ∈ Finset.range L_K, ∑ b ∈ Finset.range L_K, ∑ c ∈ Finset.range L_H,
            ∑ h ∈ (Finset.Ico (2 ^ c) (2 * 2 ^ c)).filter (· ≤ 2 * J),
              (1 / (h : ℝ)) *
                ‖typeIIBlockZ_47_83_t172 χ V_cut (2 ^ a * A₀) (2 ^ b * A₀) K_lo K_hi (X : ℝ) h‖) ≤
            ∑ _a ∈ Finset.range L_K, ∑ _b ∈ Finset.range L_K, ∑ _c ∈ Finset.range L_H,
              (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun c hc ↦
          hblock_all a ha b hb c hc
      refine h1.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hfinal_blocks :
        (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ≤
          16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
      have hmul : (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) ≤ (2 * L1) * (2 * L1) * (2 * L1) :=
        mul_le_mul (mul_le_mul hLK_le hLK_le (Nat.cast_nonneg _) (by positivity))
          hLH_le (Nat.cast_nonneg _) (by positivity)
      have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
      calc (L_K : ℝ) * (L_K : ℝ) * (L_H : ℝ) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ))
          ≤ ((2 * L1) * (2 * L1) * (2 * L1)) * (2000 * C₀ * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by ring
    exact hstep_h.trans (hsum_blocks.trans hfinal_blocks)
  have hsum_le :
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) *
          ‖∑ k ∈ S_band,
            ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
        12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) +
        12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) +
        16000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    have h1 :
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) *
            ‖∑ k ∈ S_band,
              ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
          ∑ h ∈ Finset.Icc 1 (2 * J),
            ((1 / (h : ℝ)) *
              ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
                (((χ k * (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))‖ +
             (1 / (h : ℝ)) *
              ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
                ((χ k * vaughanTypeICoeff V_cut mb.1 : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ +
             (1 / (h : ℝ)) *
              ‖∑ k ∈ S_band, ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((χ k * (vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have hsp := mul_le_mul_of_nonneg_left (hv_split h hh) (by positivity : 0 ≤ (1 / (h : ℝ)))
      linarith only [hsp]
    simp_rw [Finset.sum_add_distrib] at h1
    exact h1.trans (add_le_add (add_le_add hI1_sum hI2_sum) hII_sum)
  have hL3_le_6 : L1 ^ 3 ≤ L1 ^ 6 := pow_le_pow_right₀ hL1_ge1 (by omega)
  have hL6X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by positivity
  have h1_le_C₀L6 : 12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) +
      12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) ≤
      25600000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    have h1 : 12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) +
        12800000 * L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) =
        25600000 * (L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by ring
    have h2 : L1 ^ 3 * (X : ℝ) ^ (165927 / 332000 : ℝ) ≤ L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
      gcongr
    have h3 : 25600000 * (L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ)) ≤
        25600000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
      nlinarith only [hC₀, hL6X_nn]
    linarith only [h1, h2, h3]
  have htot :
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) *
          ‖∑ k ∈ S_band,
            ((χ k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤
        26000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
    have hCL6X_nn : 0 ≤ C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by positivity
    linarith only [hsum_le, h1_le_C₀L6, hCL6X_nn]
  exact htot

private lemma chiFourReal_abs_le_one_t172 (n : ℕ) : |chiFourReal n| ≤ 1 := by
  unfold chiFourReal
  split_ifs <;> norm_num

private lemma abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t172
    (X K : ℕ) (β : ℝ) :
    |∑ k ∈ Finset.Icc 2 K,
      chiFourReal k * ArithmeticFunction.vonMangoldt k *
        (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)| ≤
      3 * (K : ℝ) := by
  have h1 :
      |∑ k ∈ Finset.Icc 2 K,
        chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)| ≤
        ∑ k ∈ Finset.Icc 2 K, (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hfr0 : 0 ≤ Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) := Int.fract_nonneg _
    have hfr1 : Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) < 1 := Int.fract_lt_one _
    have hfr_abs : |Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc |chiFourReal k| * ArithmeticFunction.vonMangoldt k *
          |Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2|
        ≤ ArithmeticFunction.vonMangoldt k * (1 / 2 : ℝ) := by
          refine mul_le_mul
            (mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := k))
              (chiFourReal_abs_le_one_t172 k))
            hfr_abs (abs_nonneg _) (ArithmeticFunction.vonMangoldt_nonneg (n := k))
      _ = (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt k := by ring
  rw [← Finset.mul_sum] at h1
  have h2 := sum_vonMangoldt_Icc_two_le_t172 K
  linarith only [h1, h2]

/-- **T172.1 (Self-Contained Single-Band `47 / 83` `χ_{-4}`-Twisted Von Mangoldt Sawtooth Bound)**:
Given the `χ_{-4}` Type-I Weyl `(1/6, 2/3)` bound (`T171.2`), bounds `∑_{k=2}^K χ_{-4}(k) Λ(k) ({(X/4)/k + β} - 1/2)`
by `C * X ^ (2499 / 5000)` uniformly across all `X ≥ 1`, `K ≤ X ^ (47 / 83)`, and arbitrary real phase shifts `β : ℝ`. -/
theorem exists_abs_sum_chiFour_vonMangoldt_shifted_fract_le_of_typeI
    (hTypeI_chi : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * chiFourReal b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X K : ℕ) (β : ℝ),
      1 ≤ X → (K : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)| ≤
        C * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
  obtain ⟨C₀, hC₀, hdiv_le⟩ := card_divisors_le_const_mul_rpow_inv_two_thousand
  set X₀ : ℝ := (2 : ℝ) ^ (200000 : ℝ)
  set C_band : ℝ := 4800 + 64000000000 * C₀ * (1000000 : ℝ) ^ 6
  set C : ℝ := max (3 * X₀ ^ (27583 / 415000 : ℝ)) (3 + C_band)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun X K β hX1_nat hK_le ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_nat
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hX2499_nn : 0 ≤ (X : ℝ) ^ (2499 / 5000 : ℝ) := Real.rpow_nonneg hX_pos.le _
  by_cases hX_big : X₀ ≤ (X : ℝ)
  · obtain ⟨_, _, hJ_rpow, _, _, hK_rpow⟩ := rpow_bounds_of_two_pow_200000_t172 hX_big
    set K_lo : ℕ := Nat.floor ((X : ℝ) ^ (39 / 83 : ℝ))
    have hK_lo_bd := floor_bounds_of_ge_t172 (by linarith only [hK_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (39 / 83 : ℝ))
    have hK_lo_ge2 : 2 ≤ K_lo := by
      have : (2 : ℝ) ≤ (K_lo : ℝ) := by linarith only [hK_lo_bd.1, hK_rpow]
      exact_mod_cast this
    have h_pre_le : (K_lo : ℝ) ≤ (X : ℝ) ^ (2499 / 5000 : ℝ) :=
      hK_lo_bd.2.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    by_cases hK_split : K ≤ K_lo
    · have h1 := abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t172 X K β
      have hK_le_Klo : (K : ℝ) ≤ (K_lo : ℝ) := by exact_mod_cast hK_split
      have hC_ge : 3 ≤ C := le_trans (by linarith only [show 0 ≤ C_band by positivity]) (le_max_right _ _)
      calc |∑ k ∈ Finset.Icc 2 K,
            chiFourReal k * ArithmeticFunction.vonMangoldt k *
              (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)|
          ≤ 3 * (K : ℝ) := h1
        _ ≤ 3 * (K_lo : ℝ) := by linarith only [hK_le_Klo]
        _ ≤ 3 * (X : ℝ) ^ (2499 / 5000 : ℝ) := by linarith only [h_pre_le]
        _ ≤ C * (X : ℝ) ^ (2499 / 5000 : ℝ) := mul_le_mul_of_nonneg_right hC_ge hX2499_nn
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
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)| ≤
          3 * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
        have h1 := abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t172 X K_lo β
        linarith only [h1, h_pre_le]
      set S_band : Finset ℕ := Finset.Ioc K_lo K
      let w₁ : ℕ → ℝ := fun k ↦ if k % 4 = 1 then ArithmeticFunction.vonMangoldt k else 0
      let w₃ : ℕ → ℝ := fun k ↦ if k % 4 = 3 then ArithmeticFunction.vonMangoldt k else 0
      let f : ℕ → ℝ := fun k ↦ ((X : ℝ) / 4) / (k : ℝ) + β
      have hw₁_nn : ∀ k ∈ S_band, 0 ≤ w₁ k := fun k _ ↦ by
        dsimp [w₁]; split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_refl 0
      have hw₃_nn : ∀ k ∈ S_band, 0 ≤ w₃ k := fun k _ ↦ by
        dsimp [w₃]; split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_refl 0
      have hband_split :
          (∑ k ∈ S_band,
            chiFourReal k * ArithmeticFunction.vonMangoldt k * (Int.fract (f k) - 1 / 2)) =
            (∑ k ∈ S_band, w₁ k * (Int.fract (f k) - 1 / 2)) -
            (∑ k ∈ S_band, w₃ k * (Int.fract (f k) - 1 / 2)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [w₁, w₃, chiFourReal]
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hk4 with h | h | h | h
        · have h2 : k % 2 = 0 := by omega
          simp [h, h2]
        · have h2 : k % 2 = 1 := by omega
          simp [h, h2]
        · have h2 : k % 2 = 0 := by omega
          simp [h, h2]
        · have h2 : k % 2 = 1 := by omega
          simp [h, h2]
      set J : ℕ := Nat.floor ((X : ℝ) ^ (133 / 2000 : ℝ))
      have hJ_bd := floor_bounds_of_ge_t172 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (133 / 2000 : ℝ))
      have hJ_ge2 : 2 ≤ J := by
        have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ_rpow]
        exact_mod_cast h1
      have hsaw1 := abs_sum_mul_fract_sub_half_le_trig_sum S_band w₁ hw₁_nn f hJ_ge2
      have hsaw3 := abs_sum_mul_fract_sub_half_le_trig_sum S_band w₃ hw₃_nn f hJ_ge2
      have hw_err : ∀ (w : ℕ → ℝ), (∀ k ∈ S_band, w k ≤ ArithmeticFunction.vonMangoldt k) →
          200 * ((∑ k ∈ S_band, w k) / (J : ℝ)) ≤
            2400 * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
        intro w hw_le
        have hsub : S_band ⊆ Finset.Icc 2 K := by
          intro k hk
          simp only [S_band, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
          omega
        have hsumΛ : ∑ k ∈ S_band, w k ≤ 6 * (K : ℝ) := by
          calc ∑ k ∈ S_band, w k
              ≤ ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k := Finset.sum_le_sum hw_le
            _ ≤ ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
            _ ≤ 6 * (K : ℝ) := sum_vonMangoldt_Icc_two_le_t172 K
        have hS_6 : ∑ k ∈ S_band, w k ≤ 6 * (X : ℝ) ^ (47 / 83 : ℝ) := by
          linarith only [hsumΛ, hK_le]
        have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
        have hdiv : (∑ k ∈ S_band, w k) / (J : ℝ) ≤
            (6 * (X : ℝ) ^ (47 / 83 : ℝ)) / ((X : ℝ) ^ (133 / 2000 : ℝ) / 2) :=
          (div_le_div_of_nonneg_right hS_6 hJ_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_bd.1)
        have hEq : (6 * (X : ℝ) ^ (47 / 83 : ℝ)) / ((X : ℝ) ^ (133 / 2000 : ℝ) / 2) =
            12 * (X : ℝ) ^ (82961 / 166000 : ℝ) := by
          rw [show (6 * (X : ℝ) ^ (47 / 83 : ℝ)) / ((X : ℝ) ^ (133 / 2000 : ℝ) / 2) =
              12 * ((X : ℝ) ^ (47 / 83 : ℝ) / (X : ℝ) ^ (133 / 2000 : ℝ)) by ring,
            ← Real.rpow_sub hX_pos]
          norm_num
        have hpow : (X : ℝ) ^ (82961 / 166000 : ℝ) ≤ (X : ℝ) ^ (2499 / 5000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        linarith only [hdiv, hEq, hpow]
      have herr1 : 200 * ((∑ k ∈ S_band, w₁ k) / (J : ℝ)) ≤ 2400 * (X : ℝ) ^ (2499 / 5000 : ℝ) :=
        hw_err w₁ (fun k _ ↦ by
          dsimp [w₁]; split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg)
      have herr3 : 200 * ((∑ k ∈ S_band, w₃ k) / (J : ℝ)) ≤ 2400 * (X : ℝ) ^ (2499 / 5000 : ℝ) :=
        hw_err w₃ (fun k _ ↦ by
          dsimp [w₃]; split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg)
      have hTypeI_one : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
          24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
          (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
          (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
          ‖∑ b ∈ Finset.Ico D B,
              ((w b * (1 : ℝ) : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
            200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
        intro D B y w hD hDB hB2 hy0 hw_nn hwB hw_mono
        have h1 := norm_sum_typeI_weyl_one_sixth_all_pos_le w (by omega : 5 ≤ D) hDB hB2 hy0
          hw_nn hwB hw_mono
        simp_rw [mul_one]
        have hbr_nn : 0 ≤ (D : ℝ) ^ 2 / y := by positivity
        have hbr2_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
        have h2 : 2 * w B * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) ≤
            200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
          have hlin : 2 * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) ≤
              200000 * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
            linarith only [hbr_nn, hbr2_nn]
          calc 2 * w B * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))
              = w B * (2 * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) := by ring
            _ ≤ w B * (200000 * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) :=
                mul_le_mul_of_nonneg_left hlin hwB
            _ = 200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by ring
        exact h1.trans h2
      have hband_one := sum_inv_norm_band_exp_le_of_typeI_t172
        (χ := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by ring) (fun _ ↦ by norm_num) hTypeI_one
        hC₀ hdiv_le hX_big hK_lo_bd.1 hK_le hK_lt
      have hband_chi := sum_inv_norm_band_exp_le_of_typeI_t172
        (χ := chiFourReal) chiFourReal_mul_and_period_four_sum.1 chiFourReal_abs_le_one_t172 hTypeI_chi
        hC₀ hdiv_le hX_big hK_lo_bd.1 hK_le hK_lt
      set L1 : ℝ := 1 + Real.log (X : ℝ)
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
      have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
      have heven_norm : ∀ h : ℕ,
          ‖∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
            (ArithmeticFunction.vonMangoldt k : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ ≤ L1 := by
        intro h
        have htri := norm_sum_le (S_band.filter (fun k ↦ ¬ Odd k))
          (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))
        have hsum_le : (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
            ‖(ArithmeticFunction.vonMangoldt k : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖) =
            ∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, Andrica.Vendor.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hsub : S_band.filter (fun k ↦ ¬ Odd k) ⊆ (Finset.Ioc 0 K).filter (fun k ↦ ¬ Odd k) :=
          Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le K_lo))
        have hle_0K : (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k) ≤
            ∑ k ∈ (Finset.Ioc 0 K).filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 K) Odd
          ArithmeticFunction.vonMangoldt).symm
        have hpsiK : ∑ k ∈ Finset.Ioc 0 K, ArithmeticFunction.vonMangoldt k =
            Chebyshev.psi (K : ℝ) - Chebyshev.psi (0 : ℝ) := by
          rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_zero, Finset.Ioc_self,
            Finset.sum_empty, sub_zero]
        have hpsiOddK : ∑ k ∈ (Finset.Ioc 0 K).filter Odd, ArithmeticFunction.vonMangoldt k =
            psiOdd (K : ℝ) - psiOdd (0 : ℝ) := by
          rw [psiOdd, psiOdd, Nat.floor_natCast, Nat.floor_zero, Finset.Ioc_self,
            Finset.filter_empty, Finset.sum_empty, sub_zero]
        have hdiff_eq :
            ∑ k ∈ (Finset.Ioc 0 K).filter (fun k ↦ ¬ Odd k), ArithmeticFunction.vonMangoldt k =
              (Chebyshev.psi (K : ℝ) - Chebyshev.psi (0 : ℝ)) - (psiOdd (K : ℝ) - psiOdd (0 : ℝ)) := by
          linarith only [hpart, hpsiK, hpsiOddK]
        have hK1 : 1 ≤ K := by omega
        have hbd := (psi_sub_psiOdd_bounds (Nat.zero_le K) hK1).2
        rw [Nat.cast_zero] at hbd
        have hK_le_X : (K : ℝ) ≤ (X : ℝ) := hK_le.trans
          ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (47 / 83 : ℝ) ≤ 1)).trans
            (by rw [Real.rpow_one]))
        have hlogK_le : Real.log (K : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast hK1) hK_le_X
        linarith only [htri, hsum_le, hle_0K, hdiff_eq, hbd, hlogK_le]
      have hnorm_w_bound : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          (∀ k, (if (if s = 1 then k % 4 = 1 else k % 4 = 3) then ArithmeticFunction.vonMangoldt k else 0) =
            (1 / 2 : ℝ) * ((ArithmeticFunction.vonMangoldt k -
              (if ¬ Odd k then ArithmeticFunction.vonMangoldt k else 0)) +
              s * (chiFourReal k * ArithmeticFunction.vonMangoldt k))) →
          ∀ (w : ℕ → ℝ),
            (∀ k, w k = if (if s = 1 then k % 4 = 1 else k % 4 = 3)
              then ArithmeticFunction.vonMangoldt k else 0) →
          ∀ h : ℕ,
            ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
              (1 / 2 : ℝ) *
                (‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ +
                  L1 +
                  ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖) := by
        intro s hs hwid w hw h
        have hpull :
            (∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)) =
              Andrica.Vendor.e ((h : ℝ) * β) *
                ∑ k ∈ S_band, (w k : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have harg : (h : ℝ) * f k = (h : ℝ) * β + ((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ) := by
            dsimp [f]; ring
          rw [harg, Andrica.Vendor.e_add]
          ring
        have hnorm_eq :
            ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ =
              ‖∑ k ∈ S_band, (w k : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ := by
          rw [hpull, norm_mul, Andrica.Vendor.norm_e, one_mul]
        have hsplit_sum :
            (∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) =
              ((1 / 2 : ℝ) : ℂ) *
                ((∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) -
                  (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
                    (ArithmeticFunction.vonMangoldt k : ℂ) *
                      Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) +
                  (s : ℂ) * (∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                    Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))) := by
          rw [Finset.sum_filter, mul_add, mul_sub, ← mul_assoc ((1 / 2 : ℝ) : ℂ) (s : ℂ),
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hw k, hwid k]
          split_ifs
          · push_cast; ring
          · push_cast; ring
        rw [hnorm_eq, hsplit_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hs_norm :
            ‖(s : ℂ) * ∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ =
              ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rcases hs with rfl | rfl <;> norm_num
        have hev := heven_norm h
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (norm_add_le
          ((∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))) -
            (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
              (ArithmeticFunction.vonMangoldt k : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))))
          ((s : ℂ) * ∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))).trans ?_
        have hsub := norm_sub_le
          (∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))
          (∑ k ∈ S_band.filter (fun k ↦ ¬ Odd k),
            (ArithmeticFunction.vonMangoldt k : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ)))
        linarith only [hsub, hs_norm, hev]
      have hw1_id : ∀ k, (if (if (1 : ℝ) = 1 then k % 4 = 1 else k % 4 = 3)
          then ArithmeticFunction.vonMangoldt k else 0) =
          (1 / 2 : ℝ) * ((ArithmeticFunction.vonMangoldt k -
            (if ¬ Odd k then ArithmeticFunction.vonMangoldt k else 0)) +
            (1 : ℝ) * (chiFourReal k * ArithmeticFunction.vonMangoldt k)) := by
        intro k
        simp only [ite_true, one_mul]
        unfold chiFourReal
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hk4 with h | h | h | h
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]; ring
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]
      have hw3_id : ∀ k, (if (if (-1 : ℝ) = 1 then k % 4 = 1 else k % 4 = 3)
          then ArithmeticFunction.vonMangoldt k else 0) =
          (1 / 2 : ℝ) * ((ArithmeticFunction.vonMangoldt k -
            (if ¬ Odd k then ArithmeticFunction.vonMangoldt k else 0)) +
            (-1 : ℝ) * (chiFourReal k * ArithmeticFunction.vonMangoldt k)) := by
        intro k
        have h1ne : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp only [ite_eq_right h1ne]
        unfold chiFourReal
        have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hk4 with h | h | h | h
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]
        · have h2 : k % 2 = 0 := by omega
          have hno : ¬ Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, hno]
        · have h2 : k % 2 = 1 := by omega
          have ho : Odd k := by rw [Nat.odd_iff]; omega
          simp [h, h2, ho]; ring
      have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
        have h1 := sum_inv_Icc_one_le_t172 (by omega : 1 ≤ 2 * J)
        have hJ_le_X : 2 * J ≤ 2 * X := by
          have h1' : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
            ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (133 / 2000 : ℝ) ≤ 1)).trans
              (by rw [Real.rpow_one]))
          have : J ≤ X := by exact_mod_cast h1'
          omega
        have h2 : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) (by exact_mod_cast hJ_le_X)
        have hlog2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
          Real.log_mul (by norm_num) hX_pos.ne'
        have h1' : ∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log ((2 * J : ℕ) : ℝ) := h1
        linarith only [h1', h2, hlog2, Real.log_two_lt_d9, hL1_ge1]
      have htrig_w : ∀ (w : ℕ → ℝ),
          (∀ h : ℕ, ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
            (1 / 2 : ℝ) *
              (‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖ +
                L1 +
                ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖)) →
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
            (C_band / 2 - 2400) * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
        intro w hpt_w
        have hsum_le :
            ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
              (1 / 2 : ℝ) * (26000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ)) +
              (1 / 2 : ℝ) * (4 * L1 ^ 2) +
              (1 / 2 : ℝ) * (26000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by
          have h1 :
              ∑ h ∈ Finset.Icc 1 (2 * J),
                (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
                ∑ h ∈ Finset.Icc 1 (2 * J),
                  ((1 / 2 : ℝ) * ((1 / (h : ℝ)) *
                      ‖∑ k ∈ S_band, ((1 * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                        Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖) +
                   (1 / 2 : ℝ) * (L1 * (1 / (h : ℝ))) +
                   (1 / 2 : ℝ) * ((1 / (h : ℝ)) *
                      ‖∑ k ∈ S_band, ((chiFourReal k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
                        Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / (k : ℝ))‖)) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            have hm := mul_le_mul_of_nonneg_left (hpt_w h) (by positivity : 0 ≤ (1 / (h : ℝ)))
            linarith only [hm]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
          have hL1_harm : L1 * ∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ) ≤ 4 * L1 ^ 2 := by
            have := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ L1)
            linarith only [this]
          exact h1.trans (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hband_one (by norm_num))
            (mul_le_mul_of_nonneg_left hL1_harm (by norm_num)))
            (mul_le_mul_of_nonneg_left hband_chi (by norm_num)))
        have hL2_le_6 : L1 ^ 2 ≤ L1 ^ 6 := pow_le_pow_right₀ hL1_ge1 (by omega)
        have hX16_ge1 : 1 ≤ (X : ℝ) ^ (165927 / 332000 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
        have hL2_bd : (1 / 2 : ℝ) * (4 * L1 ^ 2) ≤
            1000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
          have h1 : 2 * L1 ^ 2 ≤ 2 * L1 ^ 6 := by linarith only [hL2_le_6]
          have h2 : 2 * L1 ^ 6 ≤ 2 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
            have hL6_nn : 0 ≤ L1 ^ 6 := by positivity
            have h1_le : 1 ≤ C₀ * (X : ℝ) ^ (165927 / 332000 : ℝ) := by nlinarith only [hC₀, hX16_ge1]
            calc 2 * L1 ^ 6 = 2 * L1 ^ 6 * 1 := by ring
              _ ≤ 2 * L1 ^ 6 * (C₀ * (X : ℝ) ^ (165927 / 332000 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
              _ = 2 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by ring
          have hCL6X_nn : 0 ≤ C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by positivity
          linarith only [h1, h2, hCL6X_nn]
        have hCL6X_nn : 0 ≤ C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by positivity
        have h1200_le :
            1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
              (32000000000 : ℝ) * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
          have hsum_tot :
              ∑ h ∈ Finset.Icc 1 (2 * J),
                (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖ ≤
                26001000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := by
            linarith only [hsum_le, hL2_bd]
          linarith only [hsum_tot, hCL6X_nn]
        have hL1_6_le : L1 ^ 6 ≤ (1000000 : ℝ) ^ 6 * (X : ℝ) ^ (6 / 1000000 : ℝ) := by
          have hlog := one_add_log_le_rpow_1000000_t172 hX1
          have h6 : L1 ^ 6 ≤ (1000000 * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 6 := by
            change (1 + Real.log (X : ℝ)) ^ 6 ≤ _
            gcongr
          have hpow : (1000000 * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 6 =
              (1000000 : ℝ) ^ 6 * (X : ℝ) ^ (6 / 1000000 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 1000000 : ℝ)), ← Real.rpow_mul hX_pos.le]
            norm_num
          linarith only [h6, hpow]
        have hprod_exp : (X : ℝ) ^ (6 / 1000000 : ℝ) * (X : ℝ) ^ (165927 / 332000 : ℝ) =
            (X : ℝ) ^ (5185281 / 10375000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]
          norm_num
        have hexp_le : (X : ℝ) ^ (5185281 / 10375000 : ℝ) ≤ (X : ℝ) ^ (2499 / 5000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        have hC₀_nn : 0 ≤ C₀ := by linarith only [hC₀]
        calc 1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (w k : ℂ) * Andrica.Vendor.e ((h : ℝ) * f k)‖
            ≤ 32000000000 * C₀ * L1 ^ 6 * (X : ℝ) ^ (165927 / 332000 : ℝ) := h1200_le
          _ ≤ 32000000000 * C₀ * ((1000000 : ℝ) ^ 6 * (X : ℝ) ^ (6 / 1000000 : ℝ)) *
                (X : ℝ) ^ (165927 / 332000 : ℝ) := by gcongr
          _ = 32000000000 * C₀ * (1000000 : ℝ) ^ 6 *
                ((X : ℝ) ^ (6 / 1000000 : ℝ) * (X : ℝ) ^ (165927 / 332000 : ℝ)) := by ring
          _ = 32000000000 * C₀ * (1000000 : ℝ) ^ 6 * (X : ℝ) ^ (5185281 / 10375000 : ℝ) := by
              rw [hprod_exp]
          _ ≤ 32000000000 * C₀ * (1000000 : ℝ) ^ 6 * (X : ℝ) ^ (2499 / 5000 : ℝ) := by gcongr
          _ = (C_band / 2 - 2400) * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
              dsimp [C_band]; ring
      have htrig1 := htrig_w w₁ (hnorm_w_bound 1 (Or.inl rfl) hw1_id w₁ (fun k ↦ by simp [w₁]))
      have htrig3 := htrig_w w₃ (hnorm_w_bound (-1) (Or.inr rfl) hw3_id w₃
        (fun k ↦ by
          dsimp [w₃]
          have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
          simp only [hne, ite_false]))
      have hband_bd :
          |∑ k ∈ S_band,
            chiFourReal k * ArithmeticFunction.vonMangoldt k * (Int.fract (f k) - 1 / 2)| ≤
            C_band * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
        rw [hband_split]
        calc |(∑ k ∈ S_band, w₁ k * (Int.fract (f k) - 1 / 2)) -
              (∑ k ∈ S_band, w₃ k * (Int.fract (f k) - 1 / 2))|
            ≤ |∑ k ∈ S_band, w₁ k * (Int.fract (f k) - 1 / 2)| +
              |∑ k ∈ S_band, w₃ k * (Int.fract (f k) - 1 / 2)| :=
              abs_sub _ _
          _ ≤ (2400 * (X : ℝ) ^ (2499 / 5000 : ℝ) +
                (C_band / 2 - 2400) * (X : ℝ) ^ (2499 / 5000 : ℝ)) +
              (2400 * (X : ℝ) ^ (2499 / 5000 : ℝ) +
                (C_band / 2 - 2400) * (X : ℝ) ^ (2499 / 5000 : ℝ)) :=
              add_le_add (hsaw1.trans (add_le_add herr1 htrig1))
                (hsaw3.trans (add_le_add herr3 htrig3))
          _ = C_band * (X : ℝ) ^ (2499 / 5000 : ℝ) := by ring
      calc |∑ k ∈ Finset.Icc 2 K_lo,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2) +
            ∑ k ∈ Finset.Ioc K_lo K,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)|
          ≤ |∑ k ∈ Finset.Icc 2 K_lo,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)| +
            |∑ k ∈ Finset.Ioc K_lo K,
              chiFourReal k * ArithmeticFunction.vonMangoldt k *
                (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)| :=
            abs_add_le _ _
        _ ≤ (3 + C_band) * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
            linarith only [hlo_bd, hband_bd]
        _ ≤ C * (X : ℝ) ^ (2499 / 5000 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hX2499_nn
  · have hX_lt : (X : ℝ) < X₀ := lt_of_not_ge hX_big
    have h1 := abs_sum_chiFourReal_vonMangoldt_shifted_Icc_le_three_mul_t172 X K β
    have hpow_split : (X : ℝ) ^ (47 / 83 : ℝ) =
        (X : ℝ) ^ (27583 / 415000 : ℝ) * (X : ℝ) ^ (2499 / 5000 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX_rpow : (X : ℝ) ^ (27583 / 415000 : ℝ) ≤ X₀ ^ (27583 / 415000 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le hX_lt.le (by norm_num)
    have hC_le : 3 * X₀ ^ (27583 / 415000 : ℝ) ≤ C := le_max_left _ _
    calc |∑ k ∈ Finset.Icc 2 K,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)|
        ≤ 3 * (K : ℝ) := h1
      _ ≤ 3 * (X : ℝ) ^ (47 / 83 : ℝ) := by linarith only [hK_le]
      _ = 3 * ((X : ℝ) ^ (27583 / 415000 : ℝ) * (X : ℝ) ^ (2499 / 5000 : ℝ)) := by rw [hpow_split]
      _ = (3 * (X : ℝ) ^ (27583 / 415000 : ℝ)) * (X : ℝ) ^ (2499 / 5000 : ℝ) := by ring
      _ ≤ (3 * X₀ ^ (27583 / 415000 : ℝ)) * (X : ℝ) ^ (2499 / 5000 : ℝ) := by gcongr
      _ ≤ C * (X : ℝ) ^ (2499 / 5000 : ℝ) := mul_le_mul_of_nonneg_right hC_le hX2499_nn

private lemma period_four_diff_rewrite_t172 (X k : ℕ) (hk : 1 ≤ k) :
    ((((X / k + 3) / 4 : ℕ) : ℝ) - (((X / k + 1) / 4 : ℕ) : ℝ)) =
      1 / 2 -
        (Int.fract (((X : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2) +
        (Int.fract (((X : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2) := by
  have nat_div_eq : ∀ A B : ℕ, 0 < B →
      ((A / B : ℕ) : ℝ) = (A : ℝ) / (B : ℝ) - Int.fract ((A : ℝ) / (B : ℝ)) := by
    intro A B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    rw [Int.fract_div_natCast_eq_div_natCast_mod]
    have hdmR : (B : ℝ) * ((A / B : ℕ) : ℝ) + ((A % B : ℕ) : ℝ) = (A : ℝ) := by
      exact_mod_cast Nat.div_add_mod A B
    field_simp [hB_pos.ne']
    linarith only [hdmR]
  have hdiv3 := chiFourReal_mul_and_period_four_sum.2.2 X k 3 hk
  have hdiv1 := chiFourReal_mul_and_period_four_sum.2.2 X k 1 hk
  rw [hdiv3, hdiv1, nat_div_eq (X + 3 * k) (4 * k) (by omega),
    nat_div_eq (X + 1 * k) (4 * k) (by omega)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have harg3 : ((X + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) = ((X : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ) := by
    push_cast; field_simp [hk_pos.ne']
  have harg1 : ((X + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) = ((X : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ) := by
    push_cast; field_simp [hk_pos.ne']
  rw [harg3, harg1]
  ring

/-- **T172.2 (`O(p_n^{2499/5000})` Period-`4` `χ_{-4}`-Twisted Short-Interval Sawtooth Difference Bound)**:
Bounds the `χ_{-4}`-twisted period-`4` floor-difference sum up to `⌊p_n^{47/83}⌋` by `C * p_n^{2499/5000} = o(H)`. -/
theorem exists_abs_sum_chiFour_vonMangoldt_period_four_diff_le_of_typeI
    (hTypeI_chi : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * chiFourReal b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |∑ k ∈ Finset.Icc 2 (Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))),
        chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (((((counterexampleUpper n / k + 3) / 4 : ℕ) : ℝ) -
              (((counterexampleUpper n / k + 1) / 4 : ℕ) : ℝ)) -
            ((((nthPrime n / k + 3) / 4 : ℕ) : ℝ) -
              (((nthPrime n / k + 1) / 4 : ℕ) : ℝ)))| ≤
        C * (nthPrime n : ℝ) ^ (2499 / 5000 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_sum_chiFour_vonMangoldt_shifted_fract_le_of_typeI hTypeI_chi
  refine ⟨8 * C₀, by positivity, fun n ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (47 / 83 : ℝ))
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : 1 ≤ p := by omega
  have hU_eq : U = p + H := by
    dsimp only [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hU1 : 1 ≤ U := by omega
  have hU_le_3p : U ≤ 3 * p := by
    have hH_le : (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
      have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
      rw [hH_def]; push_cast
      linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]
    have hsqrt_le : 2 * Real.sqrt (p : ℝ) + 1 ≤ 2 * (p : ℝ) := by
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ (2 * (p : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]
        nlinarith only [hp2R]
      nlinarith only [hsq, Real.sqrt_nonneg (p : ℝ), hp2R]
    have hH_le_2p : H ≤ 2 * p := by exact_mod_cast (hH_le.trans hsqrt_le)
    omega
  have hK1_le_p : (K₁ : ℝ) ≤ (p : ℝ) ^ (47 / 83 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK1_le_U : (K₁ : ℝ) ≤ (U : ℝ) ^ (47 / 83 : ℝ) :=
    hK1_le_p.trans (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp_le_U) (by norm_num))
  have heq :
      (∑ k ∈ Finset.Icc 2 K₁,
        chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (((((U / k + 3) / 4 : ℕ) : ℝ) - (((U / k + 1) / 4 : ℕ) : ℝ)) -
            ((((p / k + 3) / 4 : ℕ) : ℝ) - (((p / k + 1) / 4 : ℕ) : ℝ)))) =
        -(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) +
          (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)) +
          (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) -
          (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [period_four_diff_rewrite_t172 U k hk1, period_four_diff_rewrite_t172 p k hk1]
    ring
  have hU3 := hC₀ U K₁ (3 / 4) hU1 hK1_le_U
  have hU1' := hC₀ U K₁ (1 / 4) hU1 hK1_le_U
  have hp3 := hC₀ p K₁ (3 / 4) hp1 hK1_le_p
  have hp1' := hC₀ p K₁ (1 / 4) hp1 hK1_le_p
  have hU_rpow : (U : ℝ) ^ (2499 / 5000 : ℝ) ≤ 3 * (p : ℝ) ^ (2499 / 5000 : ℝ) := by
    have h1 : (U : ℝ) ^ (2499 / 5000 : ℝ) ≤ (3 * (p : ℝ)) ^ (2499 / 5000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_3p) (by norm_num)
    have h2 : (3 * (p : ℝ)) ^ (2499 / 5000 : ℝ) =
        (3 : ℝ) ^ (2499 / 5000 : ℝ) * (p : ℝ) ^ (2499 / 5000 : ℝ) :=
      Real.mul_rpow (by norm_num) hp_pos.le
    have h3 : (3 : ℝ) ^ (2499 / 5000 : ℝ) ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by norm_num : (2499 / 5000 : ℝ) ≤ 1)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hp_pos.le _))
  rw [heq]
  have t1 := abs_sub
    (-(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) +
        (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)) +
        (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)))
    (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2))
  have t2 := abs_add_le
    (-(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)) +
        (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2)))
    (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((p : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2))
  have t3 := abs_add_le
    (-(∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (3 / 4 : ℝ)) - 1 / 2)))
    (∑ k ∈ Finset.Icc 2 K₁, chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (Int.fract (((U : ℝ) / 4) / (k : ℝ) + (1 / 4 : ℝ)) - 1 / 2))
  rw [abs_neg] at t3
  have hU_mul : C₀ * (U : ℝ) ^ (2499 / 5000 : ℝ) ≤ 3 * C₀ * (p : ℝ) ^ (2499 / 5000 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hU_rpow hC₀_pos.le
    linarith only [this]
  linarith only [t1, t2, t3, hU3, hU1', hp3, hp1', hU_mul]

/-- **T172.3 (Discharge of `T170.4`'s `hchi_frac` — Simultaneous `(9 / 20) * H` `1 (mod 4)` & `3 (mod 4)` Gateways)**:
Discharges `hchi_frac` in `exists_mod_four_split_odd_chebyshev_gateways_of_chiFour_frac` from `hTypeI_chi`. -/
theorem exists_unconditional_mod_four_split_odd_forty_seven_eighty_thirds_gateways_of_typeI
    (hTypeI_chi : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * chiFourReal b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) :
    (∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
            (fun k ↦ (d * k) % 4 = 1),
          ArithmeticFunction.vonMangoldt k) -
          (andricaSpan n : ℝ) / (2 * (d : ℝ)))) ≤
        (9 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n) ∧
    (∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
            (fun k ↦ (d * k) % 4 = 3),
          ArithmeticFunction.vonMangoldt k) -
          (andricaSpan n : ℝ) / (2 * (d : ℝ)))) ≤
        (9 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n) := by
  obtain ⟨C, _hC_pos, hC⟩ :=
    exists_abs_sum_chiFour_vonMangoldt_period_four_diff_le_of_typeI hTypeI_chi
  refine exists_mod_four_split_odd_chebyshev_gateways_of_chiFour_frac ?_
  intro ε hε
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_delta_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 5000 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5000)).comp hp_atTop
  have hev := hp_delta_atTop.eventually_ge_atTop (C / (2 * ε))
  refine hev.mono fun n hn ↦ ?_
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_nthPrime n))
  have h1 := hC n
  have hH_gt : 2 * Real.sqrt (nthPrime n : ℝ) < (andricaSpan n : ℝ) := by
    have hH_def : andricaSpan n = 1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ := rfl
    rw [hH_def]; push_cast
    linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (nthPrime n : ℝ))]
  have hp_sqrt_eq : Real.sqrt (nthPrime n : ℝ) =
      (nthPrime n : ℝ) ^ (1 / 5000 : ℝ) * (nthPrime n : ℝ) ^ (2499 / 5000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    norm_num
  have hC_le : C * (nthPrime n : ℝ) ^ (2499 / 5000 : ℝ) ≤ ε * (2 * Real.sqrt (nthPrime n : ℝ)) := by
    have hA : C ≤ (2 * ε) * (nthPrime n : ℝ) ^ (1 / 5000 : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * ε)
      have h3 : (2 * ε) * (C / (2 * ε)) = C := by field_simp [hε.ne']
      linarith only [h2, h3]
    have hB := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hp_pos.le (2499 / 5000 : ℝ))
    rw [mul_assoc, ← hp_sqrt_eq] at hB
    linarith only [hB]
  have hε_nn : 0 ≤ ε := hε.le
  linarith only [h1, hC_le, hH_gt, mul_le_mul_of_nonneg_left hH_gt.le hε_nn]

/-- **T172.4 (100%-Unconditional `47 / 83` `χ_{-4}`-Twisted Shifted Von Mangoldt Sawtooth Theorem)**:
Specializes `T172.1` with `norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le` (`T171.2`). -/
theorem exists_abs_sum_chiFour_vonMangoldt_shifted_fract_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (X K : ℕ) (β : ℝ),
      1 ≤ X → (K : ℝ) ≤ (X : ℝ) ^ (47 / 83 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          chiFourReal k * ArithmeticFunction.vonMangoldt k *
            (Int.fract (((X : ℝ) / 4) / (k : ℝ) + β) - 1 / 2)| ≤
        C * (X : ℝ) ^ (2499 / 5000 : ℝ) :=
  exists_abs_sum_chiFour_vonMangoldt_shifted_fract_le_of_typeI
    (fun w hD hDB hB2 hy0 hwnn hwB hwmono ↦
      norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le w hD hDB hB2 hy0 hwnn hwB hwmono)

/-- **T172.5 (100%-Unconditional `O(p_n^{2499/5000})` Period-`4` `χ_{-4}` Short-Interval Sawtooth Difference Bound)**:
Specializes `T172.2` with `norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le` (`T171.2`). -/
theorem exists_abs_sum_chiFour_vonMangoldt_period_four_diff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |∑ k ∈ Finset.Icc 2 (Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))),
        chiFourReal k * ArithmeticFunction.vonMangoldt k *
          (((((counterexampleUpper n / k + 3) / 4 : ℕ) : ℝ) -
              (((counterexampleUpper n / k + 1) / 4 : ℕ) : ℝ)) -
            ((((nthPrime n / k + 3) / 4 : ℕ) : ℝ) -
              (((nthPrime n / k + 1) / 4 : ℕ) : ℝ)))| ≤
        C * (nthPrime n : ℝ) ^ (2499 / 5000 : ℝ) :=
  exists_abs_sum_chiFour_vonMangoldt_period_four_diff_le_of_typeI
    (fun w hD hDB hB2 hy0 hwnn hwB hwmono ↦
      norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le w hD hDB hB2 hy0 hwnn hwB hwmono)

/-- **T172.6 (100%-Unconditional Simultaneous `(9 / 20) * H` `1 (mod 4)` & `3 (mod 4)` Split Odd-Divisor `47 / 83` Gateways)**:
Discharges `hchi_frac` in `T170.4` unconditionally via `T171.2` + `T172.3`. -/
theorem exists_unconditional_mod_four_split_odd_forty_seven_eighty_thirds_gateways :
    (∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
            (fun k ↦ (d * k) % 4 = 1),
          ArithmeticFunction.vonMangoldt k) -
          (andricaSpan n : ℝ) / (2 * (d : ℝ)))) ≤
        (9 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n) ∧
    (∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      (∑ d ∈ (Finset.Icc 3 D₁).filter Odd,
        ((∑ k ∈ (Finset.Ioc (nthPrime n / d) (counterexampleUpper n / d)).filter
            (fun k ↦ (d * k) % 4 = 3),
          ArithmeticFunction.vonMangoldt k) -
          (andricaSpan n : ℝ) / (2 * (d : ℝ)))) ≤
        (9 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n) :=
  exists_unconditional_mod_four_split_odd_forty_seven_eighty_thirds_gateways_of_typeI
    (fun w hD hDB hB2 hy0 hwnn hwB hwmono ↦
      norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le w hD hDB hB2 hy0 hwnn hwB hwmono)

end Andrica
