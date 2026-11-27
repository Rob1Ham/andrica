import Andrica.FloorFreeChebyshevRemainderGateway
import Andrica.TaperedFloorFreeChebyshevGateway
import Andrica.WeylOneSixthExpPair

/-!
# Task `T112` — Unconditional `O(p_n^{9999/20000})` `F_Λ(n; ⌊p_n^{53/100}⌋)` Bound & `p_n^{47/100}` Floor-Free Gateway

Isolated Neon proof task (`Andrica/Tasks/T112_FiftyThreeHundredthsCofactorGateway.lean`).
Read `Andrica/SubSqrtCofactorGateway.lean` (`T105`: especially lines `99–976` and `1800–2358`),
`Andrica/FloorFreeChebyshevRemainderGateway.lean` (`T107`: lines `110–412`), and
`research/mathlib_kb/04_discovered_patterns.md` (`ALWAYS write (2 : ℝ) ^ (40000 : ℝ) using Real.rpow, NEVER Nat.pow!`) first!

Verified with **`0` violations and exact `Fraction` margin `≥ +1 / 20000` on ALL 7 exponent terms**
(accounting for the top-of-band block `D' ≤ K_hi / m = X^{53/100} / m`!) in `research/scratch/wave24_gate0_t110_t113.py`:
Takes `htypeI_weyl` (`proved concurrently in T111`, so `T111` and `T112` compile in parallel with zero `.olean` contention!)
and combines it with `T104.2` (`norm_sum_typeII_hyperbolic_all_pos_sq_le` — already imported via `SubSqrtCofactorGateway`)
at the exact LP-optimal rational tuple:
- `θ = 53 / 100` (`K_hi ≤ X ^ (53 / 100)`),
- `target = 9999 / 20000` (`= 1 / 2 - 1 / 20000`),
- `e_band = 4999 / 10000` (`log absorbed via 1 + log X ≤ 480000 * X ^ (1 / 240000)`, so `L1 ^ 6 ≤ 480000 ^ 6 * X ^ (1 / 40000)`
  and `4999 / 10000 + 1 / 40000 = 19997 / 40000 < 19998 / 40000 = 9999 / 20000`!),
- `J := Nat.floor (X ^ (301 / 10000))` (`JF_err = 53/100 - 301/10000 = 4999 / 10000`),
- `V := Nat.floor (X ^ (3021 / 20000))` (`Type I_1 & I_2`: using `∑_{m=1}^{M} 1 / √m ≤ 2 * √M`, the Weyl `(1/6, 2/3)` term
  at top-of-band `D_hi = K_hi / m` is `(y / m)^(1/6) * (K_hi / m)^(1/3) = y^(1/6) * K_hi^(1/3) / √m`, summed over `m ≤ V^2`
  giving `2 * V * y^(1/6) * K_hi^(1/3) ≤ 4 * X ^ ((1 + 301/10000 + 106/100)/6 + 3021/20000) = 4 * X ^ (2497 / 5000) ≤ 4 * X ^ (4999 / 10000)`!
  And sub-quarter `V^2 * K_hi^2 / y ≤ X ^ (3621 / 10000) ≤ X ^ (4999 / 10000)`!),
- `Q := Nat.floor (X ^ (301 / 5000))` (`Type II` via `T104.2`: inside `‖block‖^2`, compare against `X ^ (4999 / 5000)`:
  * `II_diag`: `(M₁ R₁)^2 / Q ≤ 2 * X ^ (106/100 - 301/5000) = 2 * X ^ (4999 / 5000)`,
  * `II_subqtr`: `(M₁ R₁^2) * (M₂^2 R₂^2 / y) ≤ 8 * X ^ (4*(53/100) - 3021/20000 - 1) = 8 * X ^ (19379 / 20000) ≤ 8 * X ^ (4999 / 5000)`,
  * `II_lin`: `y * Q / M₁ ≤ 4 * X ^ (1 + 301/10000 + 301/5000 - 3021/20000) = 4 * X ^ (3757 / 4000) ≤ 4 * X ^ (4999 / 5000)`,
  * `II_sqrt`: `Real.sqrt (W * y * Q)` where `W * y * Q ≤ 4 * X ^ (106/100 - 3021/20000 + 1 + 301/10000 + 301/5000) = 4 * X ^ (7997 / 8000) ≤ (2 * X ^ (4999 / 5000)) ^ 2` since `7997 / 8000 < 7998.4 / 8000 = 2 * (4999 / 5000)`!!).

Complete Proof Structure (`adapting SubSqrtCofactorGateway.lean` & `FloorFreeChebyshevRemainderGateway.lean`):
1. **Part B & Part C FIRST (`T112.2` & `T112.3` — ~180 lines total, fast & self-contained!)**:
   - `T112.2` (`exists_unconditional_fifty_three_hundredths_cofactor_gateway_of_frac`):
     Copy-adapt `exists_unconditional_sub_sqrt_cofactor_gateway_of_frac` (`SubSqrtCofactorGateway.lean` lines `2247–2327`),
     replacing `51 / 100` → `53 / 100`, `49 / 100` → `47 / 100`, `99 / 200` → `9999 / 20000`, and `δ := 1 / 200` → `δ := 1 / 20000`!
   - `T112.3` (`exists_unconditional_fifty_three_hundredths_floorFree_gateway_of_frac`):
     Copy-adapt `abs_sub_sqrt_cofactor_sum_sub_chebyshevPsiRemainder_le` + `exists_unconditional_floorFree_chebyshevRemainder_gateway`
     (`FloorFreeChebyshevRemainderGateway.lean` lines `110–411`) with `(16 : ℝ) ^ (100 : ℝ) ≤ p_n`:
     * `51 / 100` → `53 / 100`, `49 / 100` → `47 / 100`,
     * Notice `H / dstar ≤ 3 * √p / p ^ (47 / 100) = 3 * p ^ (3 / 100)` and `Real.log U ≤ 200 * p ^ (1 / 100)`,
       so `(H / dstar) * Real.log U ≤ 600 * p ^ (4 / 100) = 600 * p ^ (1 / 25)` — the **EXACT SAME `1000 * p ^ (1 / 25)`** bound as `T107.2`!!
2. **Part A (`T112.1` — `exists_abs_andricaVonMangoldtFracSumUpTo_fifty_three_hundredths_of_weyl`)**:
   - Set `X₀ : ℝ := (2 : ℝ) ^ (40000 : ℝ)` (`use Real.rpow!`).
   - Notice in `norm_sum_Ico_dyadic_typeI_weyl`: for `D' < B_top`, `(D' : ℝ) ≤ D_hi` (`= K_hi / m`), so BOTH terms use `D_hi`:
     `8 * (D_hi ^ 2 / y_a) + 4000 * y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)` (`NO K_lo needed inside the dyadic Type-I bound except to guarantee 5 ≤ K_lo / m + 1`!!).
   - And when `y_a = y / (m : ℝ)` and `D_hi = (K_hi : ℝ) / (m : ℝ)`:
     `(y / m) ^ (1 / 6 : ℝ) * (K_hi / m) ^ (1 / 3 : ℝ) = y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))`
     (prove this 6-line helper via `Real.div_rpow`, `Real.sqrt_eq_rpow`, `← Real.rpow_add`!)!
   - Sum `1 / Real.sqrt (m : ℝ)` over `m ∈ Finset.Icc 1 M` (`for M = V` in Type `I_1` and `M = V ^ 2` in Type `I_2`) using
     `sum_inv_sqrt_le_t102 M` (`≤ 2 * Real.sqrt M`, so `≤ 2 * √V ≤ 2 * V` for `I_1` and `≤ 2 * √(V^2) = 2 * V` for `I_2`!)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma one_add_log_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 480000 * x ^ (1 / 240000 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ (1 / 240000 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hpow_ge1 : 1 ≤ x ^ (1 / 240000 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog : Real.log x = 240000 * Real.log (x ^ (1 / 240000 : ℝ)) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlog_le : Real.log (x ^ (1 / 240000 : ℝ)) ≤ x ^ (1 / 240000 : ℝ) - 1 :=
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

private lemma sum_inv_sqrt_le (K : ℕ) :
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

private lemma rpow_div_rpow_eq {x : ℝ} (hx : 0 < x) (a b c : ℝ) :
    x ^ a * x ^ b / x ^ c = x ^ (a + b - c) := by
  rw [← Real.rpow_add hx, ← Real.rpow_sub hx]

private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma floor_bounds_of_ge {t : ℝ} (ht : 2 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) ∧ (Nat.floor t : ℝ) ≤ t := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
  exact ⟨by linarith only [ht, h1], h2⟩

private lemma rpow_ge_of_two_pow_40000 {X : ℕ} (hX : (2 : ℝ) ^ (40000 : ℝ) ≤ (X : ℝ))
    (α : ℝ) (hα : 0 ≤ α) :
    (2 : ℝ) ^ (40000 * α : ℝ) ≤ (X : ℝ) ^ α := by
  have h1 : ((2 : ℝ) ^ (40000 : ℝ)) ^ α ≤ (X : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hX hα
  have h0 : ((2 : ℝ) ^ (40000 : ℝ)) ^ α = (2 : ℝ) ^ (40000 * α : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
  linarith only [h1, h0]

private lemma rpow_bounds_of_two_pow_40000 {X : ℕ} (hX : (2 : ℝ) ^ (40000 : ℝ) ≤ (X : ℝ)) :
    2 ≤ X ∧
    (16 : ℝ) ≤ (X : ℝ) ∧
    (4 : ℝ) ≤ (X : ℝ) ^ (301 / 10000 : ℝ) ∧
    (64 : ℝ) ≤ (X : ℝ) ^ (301 / 5000 : ℝ) ∧
    (64 : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ) ∧
    (65536 : ℝ) ≤ (X : ℝ) ^ (3 / 100 : ℝ) ∧
    (16 : ℝ) ≤ (X : ℝ) ^ (1979 / 10000 : ℝ) ∧
    (400 : ℝ) ≤ (X : ℝ) ^ (949 / 2500 : ℝ) ∧
    (16 : ℝ) ≤ (X : ℝ) ^ (6979 / 20000 : ℝ) := by
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (40000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans hX
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ (X : ℝ) := le_trans (by norm_num) hX16
    exact_mod_cast this
  have hJ : (4 : ℝ) ≤ (X : ℝ) ^ (301 / 10000 : ℝ) := by
    have h := rpow_ge_of_two_pow_40000 hX (301 / 10000 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (40000 * (301 / 10000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have hQ : (64 : ℝ) ≤ (X : ℝ) ^ (301 / 5000 : ℝ) := by
    have h := rpow_ge_of_two_pow_40000 hX (301 / 5000 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (40000 * (301 / 5000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (6 : ℝ) = (64 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have hV : (64 : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ) := by
    have h := rpow_ge_of_two_pow_40000 hX (3021 / 20000 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (40000 * (3021 / 20000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (6 : ℝ) = (64 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have h3_100 : (65536 : ℝ) ≤ (X : ℝ) ^ (3 / 100 : ℝ) := by
    have h := rpow_ge_of_two_pow_40000 hX (3 / 100 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (16 : ℝ) ≤ (2 : ℝ) ^ (40000 * (3 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (16 : ℝ) = (65536 : ℝ) := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact h1.trans h
  have h1979 : (16 : ℝ) ≤ (X : ℝ) ^ (1979 / 10000 : ℝ) := by
    have h := rpow_ge_of_two_pow_40000 hX (1979 / 10000 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (40000 * (1979 / 10000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  have h949 : (400 : ℝ) ≤ (X : ℝ) ^ (949 / 2500 : ℝ) := by
    have h := rpow_ge_of_two_pow_40000 hX (949 / 2500 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (9 : ℝ) ≤ (2 : ℝ) ^ (40000 * (949 / 2500 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (400 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact h2.trans (h1.trans h)
  have h6979 : (16 : ℝ) ≤ (X : ℝ) ^ (6979 / 20000 : ℝ) := by
    have h := rpow_ge_of_two_pow_40000 hX (6979 / 20000 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (40000 * (6979 / 20000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1
    exact h1.trans h
  exact ⟨hX2, hX16, hJ, hQ, hV, h3_100, h1979, h949, h6979⟩

private lemma norm_sum_Ico_dyadic_typeI_weyl
    (htypeI_weyl : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      5 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B *
          (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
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
      have htype := htypeI_weyl w hD5 hDB.le hB2 hy_pos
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
    have hnat_log := nat_log_two_le_two_mul_log (by omega : 1 ≤ X)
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

private lemma weyl_typeI_mul_rpow_eq {y K m : ℝ} (hy : 0 < y) (hK : 0 ≤ K) (hm : 0 < m) :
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

private lemma typeI_tail_bound_weyl {V K_hi : ℕ} {X y : ℝ}
    (hX1 : 1 ≤ X) (hy_lo : X ≤ y) (hy_hi : y ≤ 2 * X ^ (10301 / 10000 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ X ^ (53 / 100 : ℝ))
    (hV_hi : (V : ℝ) ≤ X ^ (3021 / 20000 : ℝ)) :
    8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) +
      8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      20000 * X ^ (4999 / 10000 : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hterm0 : 8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) ≤ 8 * X ^ (4999 / 10000 : ℝ) := by
    have hV2 : (V : ℝ) ^ 2 ≤ X ^ (3021 / 10000 : ℝ) := by
      have h1 : (V : ℝ) ^ 2 ≤ (X ^ (3021 / 20000 : ℝ)) ^ 2 := by gcongr
      rw [rpow_sq_eq hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hK_hi_sq : (K_hi : ℝ) ^ 2 ≤ X ^ (53 / 50 : ℝ) := by
      have h1 : (K_hi : ℝ) ^ 2 ≤ (X ^ (53 / 100 : ℝ)) ^ 2 := by gcongr
      rw [rpow_sq_eq hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hdiv : (K_hi : ℝ) ^ 2 / y ≤ X ^ (53 / 50 : ℝ) / X :=
      (div_le_div_of_nonneg_right hK_hi_sq hy_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hX_pos hy_lo)
    have hEq0 : X ^ (53 / 50 : ℝ) / X = X ^ (3 / 50 : ℝ) := by
      rw [show X ^ (53 / 50 : ℝ) / X = X ^ (53 / 50 : ℝ) / X ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) ≤
        X ^ (3021 / 10000 : ℝ) * X ^ (3 / 50 : ℝ) :=
      mul_le_mul hV2 (hdiv.trans hEq0.le) (by positivity) (by positivity)
    have hEq_mul : X ^ (3021 / 10000 : ℝ) * X ^ (3 / 50 : ℝ) = X ^ (3621 / 10000 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hpow0 : X ^ (3621 / 10000 : ℝ) ≤ X ^ (4999 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hmul, hEq_mul, hpow0]
  have hterm1 : 8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
      16000 * X ^ (4999 / 10000 : ℝ) := by
    have hy6 : y ^ (1 / 6 : ℝ) ≤ 2 * X ^ (10301 / 60000 : ℝ) := by
      have h1 : y ^ (1 / 6 : ℝ) ≤ (2 * X ^ (10301 / 10000 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_hi (by norm_num)
      have h2 : (2 * X ^ (10301 / 10000 : ℝ)) ^ (1 / 6 : ℝ) =
          (2 : ℝ) ^ (1 / 6 : ℝ) * (X ^ (10301 / 10000 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _)
      have h2_le : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 6 : ℝ) ≤ 1)
      have hx_eq : (X ^ (10301 / 10000 : ℝ)) ^ (1 / 6 : ℝ) = X ^ (10301 / 60000 : ℝ) := by
        rw [← Real.rpow_mul hX_pos.le]
        norm_num
      rw [h2, hx_eq] at h1
      have h3 : (2 : ℝ) ^ (1 / 6 : ℝ) * X ^ (10301 / 60000 : ℝ) ≤ 2 * X ^ (10301 / 60000 : ℝ) :=
        mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hX_pos.le _)
      exact h1.trans h3
    have hK3 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ X ^ (53 / 300 : ℝ) := by
      have h1 : (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤ (X ^ (53 / 100 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hK_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hprod : (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        X ^ (3021 / 20000 : ℝ) * (2 * X ^ (10301 / 60000 : ℝ)) * X ^ (53 / 300 : ℝ) := by
      have h1 : (V : ℝ) * y ^ (1 / 6 : ℝ) ≤
          X ^ (3021 / 20000 : ℝ) * (2 * X ^ (10301 / 60000 : ℝ)) :=
        mul_le_mul hV_hi hy6 (Real.rpow_nonneg hy_pos.le _) (by positivity)
      exact mul_le_mul h1 hK3 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have hEq_prod :
        X ^ (3021 / 20000 : ℝ) * (2 * X ^ (10301 / 60000 : ℝ)) * X ^ (53 / 300 : ℝ) =
          2 * X ^ (2497 / 5000 : ℝ) := by
      rw [show X ^ (3021 / 20000 : ℝ) * (2 * X ^ (10301 / 60000 : ℝ)) * X ^ (53 / 300 : ℝ) =
          2 * (X ^ (3021 / 20000 : ℝ) * X ^ (10301 / 60000 : ℝ) * X ^ (53 / 300 : ℝ)) by ring,
        ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      norm_num
    have hpow1 : X ^ (2497 / 5000 : ℝ) ≤ X ^ (4999 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h2prod : (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * X ^ (4999 / 10000 : ℝ) := by
      linarith only [hprod, hEq_prod, hpow1]
    linarith only [h2prod]
  have hrpow_nn : 0 ≤ X ^ (4999 / 10000 : ℝ) := Real.rpow_nonneg hX_pos.le _
  linarith only [hterm0, hterm1, hrpow_nn]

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

private lemma norm_sum_I_one_band_le
    (htypeI_weyl : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      5 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B *
          (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {X K_hi K_lo V : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hX6979 : (10 : ℝ) ≤ (X : ℝ) ^ (6979 / 20000 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ))
    (hK_lo : (X : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ))
    (hV1 : 1 ≤ V)
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
        (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
        (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ a ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius a : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
          (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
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
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma K_lo K_hi V
        (fun a b ↦ (ArithmeticFunction.moebius a : ℂ) *
          ((Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (53 / 100 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have htri : ‖∑ a ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius a : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / a + 1) (K_hi / a + 1),
        (Real.log (b : ℝ) : ℂ) * Andrica.Vendor.e ((y / (a : ℝ)) / (b : ℝ))‖ ≤
      ∑ a ∈ Finset.Icc 1 V,
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haV : a ≤ V := (Finset.mem_Icc.mp ha).2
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
        have ha_hi : (a : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ) :=
          (by exact_mod_cast haV : (a : ℝ) ≤ (V : ℝ)).trans hV_hi
        have hKa_ge : (5 : ℝ) ≤ (K_lo : ℝ) / (a : ℝ) := by
          have h1 : ((X : ℝ) ^ (1 / 2 : ℝ) / 2) / (X : ℝ) ^ (3021 / 20000 : ℝ) ≤ (K_lo : ℝ) / (a : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) ha_pos ha_hi).trans
              (div_le_div_of_nonneg_right hK_lo ha_pos.le)
          have h2 : ((X : ℝ) ^ (1 / 2 : ℝ) / 2) / (X : ℝ) ^ (3021 / 20000 : ℝ) =
              (X : ℝ) ^ (6979 / 20000 : ℝ) / 2 := by
            rw [show ((X : ℝ) ^ (1 / 2 : ℝ) / 2) / (X : ℝ) ^ (3021 / 20000 : ℝ) =
                ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (3021 / 20000 : ℝ)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          linarith only [h1, h2, hX6979]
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
      have htype := norm_sum_Ico_dyadic_typeI_weyl htypeI_weyl (fun b ↦ Real.log (b : ℝ))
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
        weyl_typeI_mul_rpow_eq hy_pos (Nat.cast_nonneg _) ha_pos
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
      (∑ a ∈ Finset.Icc 1 V,
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)))) ≤
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) +
            8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hV_le_V2 : (V : ℝ) ≤ (V : ℝ) ^ 2 := by
      have hV1_R : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
      nlinarith only [hV1_R]
    have hs0 : ∑ _a ∈ Finset.Icc 1 V, 8 * ((K_hi : ℝ) ^ 2 / y) ≤
        8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V + 1 - 1 = V := by omega
      rw [this]
      have hnn : 0 ≤ 8 * ((K_hi : ℝ) ^ 2 / y) := by positivity
      calc (V : ℝ) * (8 * ((K_hi : ℝ) ^ 2 / y))
          ≤ (V : ℝ) ^ 2 * (8 * ((K_hi : ℝ) ^ 2 / y)) := mul_le_mul_of_nonneg_right hV_le_V2 hnn
        _ = 8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) := by ring
    have hs1 : ∑ a ∈ Finset.Icc 1 V,
          4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (a : ℝ)) ≤
        8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hsqrt_le : Real.sqrt (V : ℝ) ≤ (V : ℝ) := by
        calc Real.sqrt (V : ℝ)
            ≤ Real.sqrt ((V : ℝ) ^ 2) := Real.sqrt_le_sqrt hV_le_V2
          _ = (V : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      have hinv := (sum_inv_sqrt_le V).trans (by linarith only [hsqrt_le] : 2 * Real.sqrt (V : ℝ) ≤ 2 * (V : ℝ))
      have hfac_nn : 0 ≤ 4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ a ∈ Finset.Icc 1 V, (1 / Real.sqrt (a : ℝ))
          ≤ (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) * (2 * (V : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hsum_terms := typeI_tail_bound_weyl hX1 hy_lo hy_hi hK_hi hV_hi
  have hfinal : 4 * (1 + Real.log (X : ℝ)) ^ 2 *
      (8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) +
        8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
    calc 4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) +
            8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 4 * (1 + Real.log (X : ℝ)) ^ 2 * (20000 * (X : ℝ) ^ (4999 / 10000 : ℝ)) := by gcongr
      _ = 80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by ring
  exact htri.trans (hsum_split.trans hfinal)

private lemma norm_sum_I_two_band_le
    (c₁ : ℕ → ℕ → ℝ) (hc1 : ∀ V m : ℕ, |c₁ V m| ≤ Real.log (m : ℝ))
    (htypeI_weyl : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      5 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B *
          (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {X K_hi K_lo V : ℕ} {y : ℝ}
    (hX2 : 2 ≤ X) (hX1979 : (10 : ℝ) ≤ (X : ℝ) ^ (1979 / 10000 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ))
    (hK_lo : (X : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ))
    (hV1 : 1 ≤ V)
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
        ((c₁ V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have heq : (∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
        ((c₁ V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) =
      ∑ m ∈ Finset.Icc 1 (V ^ 2), (c₁ V m : ℂ) *
        ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ)) := by
    have hf : ∀ k ∈ Finset.Ioc K_lo K_hi,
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
      sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma K_lo K_hi (V ^ 2)
        (fun m b ↦ (c₁ V m : ℂ) * (((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq]
  have hV2_le_rpow : ((V ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (3021 / 10000 : ℝ) := by
    have h1 : (V : ℝ) ^ 2 ≤ ((X : ℝ) ^ (3021 / 20000 : ℝ)) ^ 2 := by gcongr
    rw [rpow_sq_eq hX_pos.le] at h1
    norm_num at h1
    push_cast
    exact h1
  have hV2_le_X : V ^ 2 ≤ X := by
    have h2 : (X : ℝ) ^ (3021 / 10000 : ℝ) ≤ (X : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3021 / 10000 : ℝ) ≤ 1)
      simpa using h
    exact_mod_cast hV2_le_rpow.trans h2
  have hK_hi_add1_le_2X : K_hi + 1 ≤ 2 * X := by
    have hK_le_X : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (53 / 100 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have h1 : (K_hi : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
      linarith only [hK_le_X, this]
    exact_mod_cast h1
  have htri : ‖∑ m ∈ Finset.Icc 1 (V ^ 2), (c₁ V m : ℂ) *
      ∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
        ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
      ∑ m ∈ Finset.Icc 1 (V ^ 2),
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmV2 : m ≤ V ^ 2 := (Finset.mem_Icc.mp hm).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hc1_le : ‖(c₁ V m : ℂ)‖ ≤ 1 + Real.log (X : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (hmV2.trans hV2_le_X))
      linarith only [hc1 V m, hlogm]
    rw [norm_mul]
    have hmul1 : ‖(c₁ V m : ℂ)‖ *
        ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
          ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ ≤
        (1 + Real.log (X : ℝ)) *
          ‖∑ b ∈ Finset.Ico (K_lo / m + 1) (K_hi / m + 1),
            ((1 : ℝ) : ℂ) * Andrica.Vendor.e ((y / (m : ℝ)) / (b : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hc1_le (norm_nonneg _)
    refine hmul1.trans ?_
    by_cases hAB : K_lo / m + 1 < K_hi / m + 1
    · have hA5 : 5 ≤ K_lo / m + 1 := by
        have hm_hi : (m : ℝ) ≤ (X : ℝ) ^ (3021 / 10000 : ℝ) :=
          (by exact_mod_cast hmV2 : (m : ℝ) ≤ ((V ^ 2 : ℕ) : ℝ)).trans hV2_le_rpow
        have hKm_ge : (5 : ℝ) ≤ (K_lo : ℝ) / (m : ℝ) := by
          have h1 : ((X : ℝ) ^ (1 / 2 : ℝ) / 2) / (X : ℝ) ^ (3021 / 10000 : ℝ) ≤ (K_lo : ℝ) / (m : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) hm_pos hm_hi).trans
              (div_le_div_of_nonneg_right hK_lo hm_pos.le)
          have h2 : ((X : ℝ) ^ (1 / 2 : ℝ) / 2) / (X : ℝ) ^ (3021 / 10000 : ℝ) =
              (X : ℝ) ^ (1979 / 10000 : ℝ) / 2 := by
            rw [show ((X : ℝ) ^ (1 / 2 : ℝ) / 2) / (X : ℝ) ^ (3021 / 10000 : ℝ) =
                ((X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (3021 / 10000 : ℝ)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          linarith only [h1, h2, hX1979]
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
      have htype := norm_sum_Ico_dyadic_typeI_weyl htypeI_weyl (fun _ ↦ (1 : ℝ))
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
        weyl_typeI_mul_rpow_eq hy_pos (Nat.cast_nonneg _) hm_pos
      rw [mul_one, mul_assoc (4000 : ℝ), heq1] at htype
      have hbr_le :
          8 * (((K_hi : ℝ) / (m : ℝ)) ^ 2 / (y / (m : ℝ))) +
            4000 * (y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ))) ≤
            8 * ((K_hi : ℝ) ^ 2 / y) +
              4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [heq0]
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
      (∑ m ∈ Finset.Icc 1 (V ^ 2),
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * ((K_hi : ℝ) ^ 2 / y) +
            4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)))) ≤
        4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) +
            8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have hV2_pos : 1 ≤ V ^ 2 := Nat.one_le_pow 2 V hV1
    have hs0 : ∑ _m ∈ Finset.Icc 1 (V ^ 2), 8 * ((K_hi : ℝ) ^ 2 / y) =
        8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : V ^ 2 + 1 - 1 = V ^ 2 := by omega
      rw [this]; push_cast; ring
    have hs1 : ∑ m ∈ Finset.Icc 1 (V ^ 2),
          4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) * (1 / Real.sqrt (m : ℝ)) ≤
        8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by
      simp_rw [← Finset.mul_sum]
      have hsqrt_V2 : Real.sqrt ((V ^ 2 : ℕ) : ℝ) = (V : ℝ) := by
        rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
      have hinv := sum_inv_sqrt_le (V ^ 2)
      rw [hsqrt_V2] at hinv
      have hfac_nn : 0 ≤ 4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (V ^ 2), (1 / Real.sqrt (m : ℝ))
          ≤ (4000 * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) * (2 * (V : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
        _ = 8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ) := by ring
    linarith only [hs0, hs1]
  have hsum_terms := typeI_tail_bound_weyl hX1 hy_lo hy_hi hK_hi hV_hi
  have hfinal : 4 * (1 + Real.log (X : ℝ)) ^ 2 *
      (8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) +
        8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ)) ≤
      80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
    calc 4 * (1 + Real.log (X : ℝ)) ^ 2 *
          (8 * (V : ℝ) ^ 2 * ((K_hi : ℝ) ^ 2 / y) +
            8000 * (V : ℝ) * y ^ (1 / 6 : ℝ) * (K_hi : ℝ) ^ (1 / 3 : ℝ))
        ≤ 4 * (1 + Real.log (X : ℝ)) ^ 2 * (20000 * (X : ℝ) ^ (4999 / 10000 : ℝ)) := by gcongr
      _ = 80000 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by ring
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

private noncomputable def vaughanG_band (c₂ : ℕ → ℕ → ℝ) (K_lo K_hi V : ℕ) (y : ℝ) (m r : ℕ) : ℂ :=
  if K_lo < m * r ∧ m * r ≤ K_hi then
    ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
      Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))
  else 0

private lemma norm_sum_typeII_ordered_band_le
    {M₁ M₂ R₁ R₂ K_lo K_hi Q V X : ℕ} {y : ℝ} (α β : ℕ → ℝ)
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hV_lo : (X : ℝ) ^ (3021 / 20000 : ℝ) / 2 ≤ (V : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (301 / 5000 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (301 / 5000 : ℝ))
    (hM1_5 : 5 ≤ M₁) (hM1 : V + 1 ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M₁) (hM_ratio : 3 * M₂ ≤ 4 * M₁)
    (hR1 : V + 1 ≤ R₁) (hR12 : R₁ ≤ R₂) (hR_ratio : 3 * R₂ ≤ 4 * R₁)
    (hQR : Q ≤ R₂ - R₁)
    (hMR_K : M₁ * R₁ ≤ K_hi)
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ))
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (10301 / 10000 : ℝ))
    (hα : ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 ≤ 12 * (1 + Real.log (X : ℝ)) ^ 3 * (M₁ : ℝ))
    (hβ : ∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2 ≤ 12 * (1 + Real.log (X : ℝ)) ^ 3 * (R₁ : ℝ)) :
    ‖∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
          ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ≤
      1000 * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hR1_1 : 1 ≤ R₁ := by omega
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := by exact_mod_cast hR1_1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_lo
  have hMR_prod : (M₁ : ℝ) * (R₁ : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ) :=
    (by exact_mod_cast hMR_K : (M₁ : ℝ) * (R₁ : ℝ) ≤ (K_hi : ℝ)).trans hK_hi
  have hM2R2_prod : (M₂ : ℝ) * (R₂ : ℝ) ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by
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
      _ ≤ (16 / 9 : ℝ) * (X : ℝ) ^ (53 / 100 : ℝ) := by gcongr
      _ ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by
          have hnn : 0 ≤ (X : ℝ) ^ (53 / 100 : ℝ) := Real.rpow_nonneg hX_pos.le _
          linarith only [hnn]
  have hII := @norm_sum_typeII_hyperbolic_all_pos_sq_le M₁ M₂ R₁ R₂ K_lo K_hi Q y α β
    hM1_5 hM12 hM2 hR1_1 hR12 hQ1 hQR hy_pos
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hL1_pos : 0 < L1 := by dsimp [L1]; linarith
  have hA_nn : 0 ≤ ∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR_span : ((R₂ - R₁ : ℕ) : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast (by omega : R₂ - R₁ ≤ R₁)
  have hM_span : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : M₂ - M₁ ≤ M₁)
  have hM1_lo : (X : ℝ) ^ (3021 / 20000 : ℝ) / 2 ≤ (M₁ : ℝ) := by
    have : (V : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : V ≤ M₁)
    linarith only [hV_lo, this]
  have hW_le : (M₁ : ℝ) * (R₁ : ℝ) ^ 2 ≤ 2 * (X : ℝ) ^ (18179 / 20000 : ℝ) := by
    have hMR_sq : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ (X : ℝ) ^ (53 / 50 : ℝ) := by
      have h1 : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ ((X : ℝ) ^ (53 / 100 : ℝ)) ^ 2 := by gcongr
      rw [rpow_sq_eq hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hdiv : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (M₁ : ℝ) ≤
        (X : ℝ) ^ (53 / 50 : ℝ) / ((X : ℝ) ^ (3021 / 20000 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hMR_sq hM1_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_lo)
    have hEq_W : (M₁ : ℝ) * (R₁ : ℝ) ^ 2 = ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (M₁ : ℝ) := by
      field_simp [hM1_pos.ne']
    have hEq_R : (X : ℝ) ^ (53 / 50 : ℝ) / ((X : ℝ) ^ (3021 / 20000 : ℝ) / 2) =
        2 * (X : ℝ) ^ (18179 / 20000 : ℝ) := by
      rw [show (X : ℝ) ^ (53 / 50 : ℝ) / ((X : ℝ) ^ (3021 / 20000 : ℝ) / 2) =
          2 * ((X : ℝ) ^ (53 / 50 : ℝ) / (X : ℝ) ^ (3021 / 20000 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    rw [hEq_W]
    exact hdiv.trans hEq_R.le
  have hterm1 : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (Q : ℝ) ≤ 2 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
    have hsq : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ (X : ℝ) ^ (53 / 50 : ℝ) := by
      have h1 : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ ((X : ℝ) ^ (53 / 100 : ℝ)) ^ 2 := by gcongr
      rw [rpow_sq_eq hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hdiv : ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (Q : ℝ) ≤
        (X : ℝ) ^ (53 / 50 : ℝ) / ((X : ℝ) ^ (301 / 5000 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hsq hQ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo)
    have hEq : (X : ℝ) ^ (53 / 50 : ℝ) / ((X : ℝ) ^ (301 / 5000 : ℝ) / 2) =
        2 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
      rw [show (X : ℝ) ^ (53 / 50 : ℝ) / ((X : ℝ) ^ (301 / 5000 : ℝ) / 2) =
          2 * ((X : ℝ) ^ (53 / 50 : ℝ) / (X : ℝ) ^ (301 / 5000 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    linarith only [hdiv, hEq]
  have hterm2_sub : 16 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) ≤
      128 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
    have hM2R2_sq : (M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ (53 / 50 : ℝ) := by
      have h1 : ((M₂ : ℝ) * (R₂ : ℝ)) ^ 2 ≤ (2 * (X : ℝ) ^ (53 / 100 : ℝ)) ^ 2 := by gcongr
      rw [mul_pow, mul_pow, rpow_sq_eq hX_pos.le] at h1
      norm_num at h1
      exact h1
    have hdiv : ((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y ≤ (4 * (X : ℝ) ^ (53 / 50 : ℝ)) / (X : ℝ) :=
      (div_le_div_of_nonneg_right hM2R2_sq hy_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hX_pos hy_lo)
    have hEq_div : (4 * (X : ℝ) ^ (53 / 50 : ℝ)) / (X : ℝ) = 4 * (X : ℝ) ^ (3 / 50 : ℝ) := by
      rw [show (4 * (X : ℝ) ^ (53 / 50 : ℝ)) / (X : ℝ) =
          4 * ((X : ℝ) ^ (53 / 50 : ℝ) / (X : ℝ) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) ≤
        (2 * (X : ℝ) ^ (18179 / 20000 : ℝ)) * (4 * (X : ℝ) ^ (3 / 50 : ℝ)) :=
      mul_le_mul hW_le (hdiv.trans hEq_div.le) (by positivity) (by positivity)
    have hEq_mul : (2 * (X : ℝ) ^ (18179 / 20000 : ℝ)) * (4 * (X : ℝ) ^ (3 / 50 : ℝ)) =
        8 * (X : ℝ) ^ (19379 / 20000 : ℝ) := by
      rw [show (2 * (X : ℝ) ^ (18179 / 20000 : ℝ)) * (4 * (X : ℝ) ^ (3 / 50 : ℝ)) =
          8 * ((X : ℝ) ^ (18179 / 20000 : ℝ) * (X : ℝ) ^ (3 / 50 : ℝ)) by ring,
        ← Real.rpow_add hX_pos]
      norm_num
    have hpow : (X : ℝ) ^ (19379 / 20000 : ℝ) ≤ (X : ℝ) ^ (4999 / 5000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hmul, hEq_mul, hpow]
  have hterm3 : 32 * y * (Q : ℝ) / (M₁ : ℝ) ≤ 128 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
    have hnum : 32 * y * (Q : ℝ) ≤ 64 * (X : ℝ) ^ (10301 / 10000 : ℝ) * (X : ℝ) ^ (301 / 5000 : ℝ) := by
      have h1 : 32 * y * (Q : ℝ) ≤ 32 * (2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) * (X : ℝ) ^ (301 / 5000 : ℝ) := by
        gcongr
      linarith only [h1, show 32 * (2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) * (X : ℝ) ^ (301 / 5000 : ℝ) =
        64 * (X : ℝ) ^ (10301 / 10000 : ℝ) * (X : ℝ) ^ (301 / 5000 : ℝ) by ring]
    have hdiv : 32 * y * (Q : ℝ) / (M₁ : ℝ) ≤
        (64 * (X : ℝ) ^ (10301 / 10000 : ℝ) * (X : ℝ) ^ (301 / 5000 : ℝ)) / ((X : ℝ) ^ (3021 / 20000 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hnum hM1_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_lo)
    have hEq : (64 * (X : ℝ) ^ (10301 / 10000 : ℝ) * (X : ℝ) ^ (301 / 5000 : ℝ)) /
          ((X : ℝ) ^ (3021 / 20000 : ℝ) / 2) =
        128 * (X : ℝ) ^ (3757 / 4000 : ℝ) := by
      rw [show (64 * (X : ℝ) ^ (10301 / 10000 : ℝ) * (X : ℝ) ^ (301 / 5000 : ℝ)) /
            ((X : ℝ) ^ (3021 / 20000 : ℝ) / 2) =
          128 * ((X : ℝ) ^ (10301 / 10000 : ℝ) * (X : ℝ) ^ (301 / 5000 : ℝ) /
            (X : ℝ) ^ (3021 / 20000 : ℝ)) by ring,
        rpow_div_rpow_eq hX_pos]
      norm_num
    have hpow : (X : ℝ) ^ (3757 / 4000 : ℝ) ≤ (X : ℝ) ^ (4999 / 5000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [hdiv, hEq, hpow]
  have hterm4 : 800 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) *
      Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) ≤ 1600 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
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
    have hprod_le : W * (y * (Q : ℝ)) ≤ (2 * (X : ℝ) ^ (4999 / 5000 : ℝ)) ^ 2 := by
      have h1 : W * (y * (Q : ℝ)) ≤
          (2 * (X : ℝ) ^ (18179 / 20000 : ℝ)) * ((2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) * (X : ℝ) ^ (301 / 5000 : ℝ)) :=
        mul_le_mul hW_le (mul_le_mul hy_hi hQ_hi hQ_pos.le (by positivity))
          (mul_nonneg hy_pos.le hQ_pos.le) (by positivity)
      have h2 : (2 * (X : ℝ) ^ (18179 / 20000 : ℝ)) *
            ((2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) * (X : ℝ) ^ (301 / 5000 : ℝ)) =
          4 * (X : ℝ) ^ (7997 / 4000 : ℝ) := by
        rw [show (2 * (X : ℝ) ^ (18179 / 20000 : ℝ)) *
              ((2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) * (X : ℝ) ^ (301 / 5000 : ℝ)) =
            4 * ((X : ℝ) ^ (18179 / 20000 : ℝ) * (X : ℝ) ^ (10301 / 10000 : ℝ) * (X : ℝ) ^ (301 / 5000 : ℝ)) by ring,
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        norm_num
      have h3 : 4 * (X : ℝ) ^ (7997 / 4000 : ℝ) ≤ (2 * (X : ℝ) ^ (4999 / 5000 : ℝ)) ^ 2 := by
        rw [mul_pow, rpow_sq_eq hX_pos.le]
        norm_num
        have hpow : (X : ℝ) ^ (7997 / 4000 : ℝ) ≤ (X : ℝ) ^ (4999 / 2500 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        linarith only [hpow]
      exact h1.trans (h2.le.trans h3)
    have hsqrt_le : Real.sqrt (W * (y * (Q : ℝ))) ≤ 2 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
      calc Real.sqrt (W * (y * (Q : ℝ)))
          ≤ Real.sqrt ((2 * (X : ℝ) ^ (4999 / 5000 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = 2 * (X : ℝ) ^ (4999 / 5000 : ℝ) := Real.sqrt_sq (by positivity)
    rw [mul_assoc, hW_mul_sqrt]
    linarith only [hsqrt_le]
  have h_eq_rhs :
      (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
        (((M₂ - M₁ : ℕ) : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) +
          2 * (Q : ℝ) * (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
            (8 * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
              16 * (y * (Q : ℝ) / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
              400 * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) =
      (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
        (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
          (((M₂ - M₁ : ℕ) : ℝ) +
            16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
            32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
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
        (((M₂ - M₁ : ℕ) : ℝ) +
          16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
          32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
          800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) ≤
      1858 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
    have hbr1 : ((M₂ - M₁ : ℕ) : ℝ) +
          16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
          32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
          800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) ≤
        (M₁ : ℝ) +
          16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
          32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
          800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
      linarith only [hM_span]
    have hmul : ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          (((M₂ - M₁ : ℕ) : ℝ) +
            16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
            32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) ≤
        ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          ((M₁ : ℝ) +
            16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
            32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left hbr1 (by positivity)
    have hid :
        ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          ((M₁ : ℝ) +
            16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
            32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) =
        ((M₁ : ℝ) * (R₁ : ℝ)) ^ 2 / (Q : ℝ) +
          16 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
          32 * y * (Q : ℝ) / (M₁ : ℝ) +
          800 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2) *
            Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
      field_simp [hQ_pos.ne', hM1_pos.ne', hR1_pos.ne']
    rw [hid] at hmul
    linarith only [hmul, hterm1, hterm2_sub, hterm3, hterm4]
  have hbr_nn : 0 ≤ ((M₂ - M₁ : ℕ) : ℝ) +
      16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
      32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
      800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)) := by
    positivity
  have hsq_le : ‖∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
          ((α m * β r : ℝ) : ℂ) * Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ^ 2 ≤
      (1000 * L1 ^ 3 * (X : ℝ) ^ (4999 / 10000 : ℝ)) ^ 2 := by
    have hcomb :
        (2 * ((R₂ - R₁ : ℕ) : ℝ) / (Q : ℝ)) * (∑ m ∈ Finset.Ico M₁ M₂, (α m) ^ 2) *
          (∑ r ∈ Finset.Ico R₁ R₂, (β r) ^ 2) *
            (((M₂ - M₁ : ℕ) : ℝ) +
              16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
              32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
              800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) ≤
        (288 * L1 ^ 6 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ))) *
            (((M₂ - M₁ : ℕ) : ℝ) +
              16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
              32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
              800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right hpref hbr_nn
    have hcomb2 :
        288 * L1 ^ 6 * (((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          (((M₂ - M₁ : ℕ) : ℝ) +
            16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
            32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) ≤
        288 * L1 ^ 6 * (1858 * (X : ℝ) ^ (4999 / 5000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbr_le (by positivity)
    have h535104 : 288 * L1 ^ 6 * (1858 * (X : ℝ) ^ (4999 / 5000 : ℝ)) ≤
        (1000 * L1 ^ 3 * (X : ℝ) ^ (4999 / 10000 : ℝ)) ^ 2 := by
      have hsq_rhs : (1000 * L1 ^ 3 * (X : ℝ) ^ (4999 / 10000 : ℝ)) ^ 2 =
          1000000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
        rw [mul_pow, mul_pow, ← pow_mul, rpow_sq_eq hX_pos.le]
        norm_num
      rw [hsq_rhs]
      have hL6_nn : 0 ≤ L1 ^ 6 := pow_nonneg hL1_pos.le 6
      have hX_nn : 0 ≤ (X : ℝ) ^ (4999 / 5000 : ℝ) := Real.rpow_nonneg hX_pos.le _
      have hprod_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (4999 / 5000 : ℝ) := mul_nonneg hL6_nn hX_nn
      have hring2 : 288 * L1 ^ 6 * (1858 * (X : ℝ) ^ (4999 / 5000 : ℝ)) =
          535104 * (L1 ^ 6 * (X : ℝ) ^ (4999 / 5000 : ℝ)) := by ring
      have hring3 : 1000000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 5000 : ℝ) =
          1000000 * (L1 ^ 6 * (X : ℝ) ^ (4999 / 5000 : ℝ)) := by ring
      linarith only [hprod_nn, hring2, hring3]
    rw [h_eq_rhs] at hII
    have hring : (288 * L1 ^ 6 * ((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ))) *
          (((M₂ - M₁ : ℕ) : ℝ) +
            16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
            32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2))) =
        288 * L1 ^ 6 * (((M₁ : ℝ) * (R₁ : ℝ) ^ 2 / (Q : ℝ)) *
          (((M₂ - M₁ : ℕ) : ℝ) +
            16 * (Q : ℝ) * (((M₂ : ℝ) ^ 2 * (R₂ : ℝ) ^ 2) / y) +
            32 * y * (Q : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) +
            800 * (Q : ℝ) * Real.sqrt (y * (Q : ℝ) / ((M₁ : ℝ) * (R₁ : ℝ) ^ 2)))) := by ring
    exact hII.trans (hcomb.trans (by rw [hring]; exact hcomb2.trans h535104))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_le

private lemma norm_sum_typeII_block_band_le
    (c₂ : ℕ → ℕ → ℝ)
    (hc2 : ∀ {V M : ℕ}, 1 ≤ V → 1 ≤ M →
      ∑ m ∈ Finset.Ico M (2 * M), (c₂ V m) ^ 2 ≤
        4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3)
    {M₁ M₂ R₁ R₂ K_lo K_hi Q V X : ℕ} {y : ℝ}
    (hX_949 : (400 : ℝ) ≤ (X : ℝ) ^ (949 / 2500 : ℝ))
    (hV_lo : (X : ℝ) ^ (3021 / 20000 : ℝ) / 2 ≤ (V : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ))
    (hK_lo : (X : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (301 / 5000 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (301 / 5000 : ℝ))
    (hM1 : V + 1 ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2 : M₂ ≤ 2 * M₁)
    (hM_ratio : 3 * M₂ ≤ 4 * M₁) (hM_span : M₁ ≤ 10 * (M₂ - M₁))
    (hR1 : V + 1 ≤ R₁) (hR12 : R₁ ≤ R₂) (hR2 : R₂ ≤ 2 * R₁)
    (hR_ratio : 3 * R₂ ≤ 4 * R₁) (hR_span : R₁ ≤ 10 * (R₂ - R₁))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ))
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (10301 / 10000 : ℝ))
    (hV15 : 15 ≤ V) :
    ‖∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
          ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))‖ ≤
      1000 * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ (949 / 2500 : ℝ) := by linarith only [hX_949]
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne X 0 with rfl | hX0
    · simp only [Nat.cast_zero] at hpow1
      have hzero : (0 : ℝ) ^ (949 / 2500 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      linarith only [hpow1, hzero]
    · have : 1 ≤ X := Nat.pos_of_ne_zero hX0
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  by_cases hne : ∃ m ∈ Finset.Ico M₁ M₂, ∃ r ∈ Finset.Ico R₁ R₂, K_lo < m * r ∧ m * r ≤ K_hi
  · rcases hne with ⟨m₀, hm₀, r₀, hr₀, hK_lt, hmr_le⟩
    have hm₀_mem := Finset.mem_Ico.mp hm₀
    have hr₀_mem := Finset.mem_Ico.mp hr₀
    have hMR_K : M₁ * R₁ ≤ K_hi := (Nat.mul_le_mul hm₀_mem.1 hr₀_mem.1).trans hmr_le
    have hK_M2R2 : K_lo < M₂ * R₂ :=
      hK_lt.trans (mul_lt_mul'' hm₀_mem.2 hr₀_mem.2 (by omega) (by omega))
    have hV_le_X : V ≤ X := by
      have h1 : (V : ℝ) ≤ (X : ℝ) := hV_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3021 / 20000 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hK_hi_le_X : K_hi ≤ X := by
      have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (53 / 100 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      exact_mod_cast h1
    have hM1_le_X : M₁ ≤ X :=
      (Nat.le_mul_of_pos_right M₁ (by omega : 0 < R₁)).trans (hMR_K.trans hK_hi_le_X)
    have hR1_le_X : R₁ ≤ X :=
      (Nat.le_mul_of_pos_left R₁ (by omega : 0 < M₁)).trans (hMR_K.trans hK_hi_le_X)
    have hc2_bound : ∀ {A B : ℕ}, 1 ≤ A → B ≤ 2 * A →
        ∑ a ∈ Finset.Ico A B, (c₂ V a) ^ 2 ≤ 12 * (1 + Real.log (X : ℝ)) ^ 3 * (A : ℝ) := by
      intro A B hA1 hB2
      have hsub : Finset.Ico A B ⊆ Finset.Ico A (2 * A) := Finset.Ico_subset_Ico_right hB2
      have h1 : ∑ a ∈ Finset.Ico A B, (c₂ V a) ^ 2 ≤ ∑ a ∈ Finset.Ico A (2 * A), (c₂ V a) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      have h2 := hc2 (by omega : 1 ≤ V) hA1
      have hlogV : 1 + Real.log (V : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
        linarith [Real.log_le_log hV_pos (by exact_mod_cast hV_le_X : (V : ℝ) ≤ (X : ℝ))]
      have hlogV_nn : 0 ≤ 1 + Real.log (V : ℝ) := by
        have : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ V))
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
      calc ∑ a ∈ Finset.Ico A B, (ArithmeticFunction.vonMangoldt a) ^ 2
          ≤ Real.log (B : ℝ) * ∑ a ∈ Finset.Ico A B, ArithmeticFunction.vonMangoldt a := hsq_le
        _ ≤ (1 + Real.log (X : ℝ)) * (12 * (A : ℝ)) :=
            mul_le_mul hlogB (hsumΛ.trans hB_le_2A) hsumΛ_nn (by linarith)
        _ ≤ (1 + Real.log (X : ℝ)) ^ 3 * (12 * (A : ℝ)) := by
            gcongr
        _ = 12 * (1 + Real.log (X : ℝ)) ^ 3 * (A : ℝ) := by ring
    have hQ_span_of_le : ∀ {A₁ A₂ B₁ B₂ : ℕ},
        A₁ ≤ B₁ → 3 * A₂ ≤ 4 * A₁ → 3 * B₂ ≤ 4 * B₁ → B₁ ≤ 10 * (B₂ - B₁) →
        K_lo < A₂ * B₂ → Q ≤ B₂ - B₁ := by
      intro A₁ A₂ B₁ B₂ hAB hA_rat hB_rat hB_sp hK_lt'
      have hK_lt_R : (K_lo : ℝ) < (A₂ : ℝ) * (B₂ : ℝ) := by exact_mod_cast hK_lt'
      have hA_R : (A₂ : ℝ) ≤ (4 / 3 : ℝ) * (A₁ : ℝ) := by
        have : 3 * (A₂ : ℝ) ≤ 4 * (A₁ : ℝ) := by exact_mod_cast hA_rat
        linarith
      have hB_R : (B₂ : ℝ) ≤ (4 / 3 : ℝ) * (B₁ : ℝ) := by
        have : 3 * (B₂ : ℝ) ≤ 4 * (B₁ : ℝ) := by exact_mod_cast hB_rat
        linarith
      have hAB_R : (A₁ : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hAB
      have hB1_sq : (X : ℝ) ^ (1 / 2 : ℝ) / 4 ≤ (B₁ : ℝ) ^ 2 := by
        have h1 : (X : ℝ) ^ (1 / 2 : ℝ) / 2 < (16 / 9 : ℝ) * (B₁ : ℝ) ^ 2 := by
          calc (X : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (K_lo : ℝ) := hK_lo
            _ < (A₂ : ℝ) * (B₂ : ℝ) := hK_lt_R
            _ ≤ ((4 / 3 : ℝ) * (A₁ : ℝ)) * ((4 / 3 : ℝ) * (B₁ : ℝ)) :=
                mul_le_mul hA_R hB_R (by positivity) (by positivity)
            _ ≤ ((4 / 3 : ℝ) * (B₁ : ℝ)) * ((4 / 3 : ℝ) * (B₁ : ℝ)) := by gcongr
            _ = (16 / 9 : ℝ) * (B₁ : ℝ) ^ 2 := by ring
        have hXhalf_nn : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hX_pos.le _
        linarith only [h1, hXhalf_nn]
      have hQ_sq : (10 * (Q : ℝ)) ^ 2 ≤ (B₁ : ℝ) ^ 2 := by
        have hQ2 : (Q : ℝ) ^ 2 ≤ (X : ℝ) ^ (301 / 2500 : ℝ) := by
          have h := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mpr hQ_hi
          have h' : ((X : ℝ) ^ (301 / 5000 : ℝ)) ^ 2 = (X : ℝ) ^ (301 / 2500 : ℝ) := by
            rw [rpow_sq_eq hX_pos.le]; norm_num
          linarith only [h, h']
        have h50 : (X : ℝ) ^ (949 / 2500 : ℝ) * (X : ℝ) ^ (301 / 2500 : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have h100 : (10 * (Q : ℝ)) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) / 4 := by
          have h1 : 100 * (Q : ℝ) ^ 2 ≤ ((X : ℝ) ^ (949 / 2500 : ℝ) / 4) * (X : ℝ) ^ (301 / 2500 : ℝ) := by
            have h400 : (100 : ℝ) ≤ (X : ℝ) ^ (949 / 2500 : ℝ) / 4 := by linarith
            exact mul_le_mul h400 hQ2 (sq_nonneg _) (by positivity)
          have h2 : ((X : ℝ) ^ (949 / 2500 : ℝ) / 4) * (X : ℝ) ^ (301 / 2500 : ℝ) =
              (X : ℝ) ^ (1 / 2 : ℝ) / 4 := by
            linarith only [h50, show ((X : ℝ) ^ (949 / 2500 : ℝ) / 4) * (X : ℝ) ^ (301 / 2500 : ℝ) =
              ((X : ℝ) ^ (949 / 2500 : ℝ) * (X : ℝ) ^ (301 / 2500 : ℝ)) / 4 by ring]
          linarith only [h1, h2, show (10 * (Q : ℝ)) ^ 2 = 100 * (Q : ℝ) ^ 2 by ring]
        exact h100.trans hB1_sq
      have h10Q : 10 * (Q : ℝ) ≤ (B₁ : ℝ) :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hQ_sq
      have h10Q_nat : 10 * Q ≤ B₁ := by exact_mod_cast h10Q
      omega
    by_cases hord : M₁ ≤ R₁
    · have hQR : Q ≤ R₂ - R₁ :=
        hQ_span_of_le hord hM_ratio hR_ratio hR_span hK_M2R2
      exact norm_sum_typeII_ordered_band_le (c₂ V) ArithmeticFunction.vonMangoldt
        hX1 hV_lo hQ1 hQ_lo hQ_hi (by omega) hM1 hM12 hM2 hM_ratio hR1 hR12 hR_ratio hQR
        hMR_K hK_hi hy_lo hy_hi
        (hc2_bound (by omega) hM2)
        (hΛ_bound (by omega) hR12 hR2 hR1_le_X)
    · have hord' : R₁ ≤ M₁ := by omega
      have hQM : Q ≤ M₂ - M₁ :=
        hQ_span_of_le hord' hR_ratio hM_ratio hM_span (by rw [mul_comm]; exact hK_M2R2)
      have hswap :
          (∑ m ∈ Finset.Ico M₁ M₂,
              ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
                ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                  Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) =
            ∑ r ∈ Finset.Ico R₁ R₂,
              ∑ m ∈ (Finset.Ico M₁ M₂).filter (fun m ↦ K_lo < r * m ∧ r * m ≤ K_hi),
                ((ArithmeticFunction.vonMangoldt r * c₂ V m : ℝ) : ℂ) *
                  Andrica.Vendor.e (y / ((r * m : ℕ) : ℝ)) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_comm r m, mul_comm (c₂ V m) (ArithmeticFunction.vonMangoldt r)]
      rw [hswap]
      exact norm_sum_typeII_ordered_band_le ArithmeticFunction.vonMangoldt (c₂ V)
        hX1 hV_lo hQ1 hQ_lo hQ_hi (by omega) hR1 hR12 hR2 hR_ratio hM1 hM12 hM_ratio hQM
        (by rw [mul_comm]; exact hMR_K) hK_hi hy_lo hy_hi
        (hΛ_bound (by omega) hR12 hR2 hR1_le_X)
        (hc2_bound (by omega) hM2)
  · push Not at hne
    have hzero : (∑ m ∈ Finset.Ico M₁ M₂,
        ∑ r ∈ (Finset.Ico R₁ R₂).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
          ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hemp : (Finset.Ico R₁ R₂).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr hP
        exact absurd hP.2 (Nat.not_le_of_gt (hne m hm r hr hP.1))
      rw [hemp, Finset.sum_empty]
    rw [hzero, norm_zero]
    positivity

private lemma norm_sum_II_band_le
    (c₂ : ℕ → ℕ → ℝ)
    (hc2 : ∀ {V M : ℕ}, 1 ≤ V → 1 ≤ M →
      ∑ m ∈ Finset.Ico M (2 * M), (c₂ V m) ^ 2 ≤
        4 * (M : ℝ) * (1 + Real.log (V : ℝ)) ^ 3)
    {X K_hi K_lo V Q : ℕ} {y : ℝ}
    (hX_949 : (400 : ℝ) ≤ (X : ℝ) ^ (949 / 2500 : ℝ))
    (hV15 : 15 ≤ V) (hV_lo : (X : ℝ) ^ (3021 / 20000 : ℝ) / 2 ≤ (V : ℝ))
    (hV_hi : (V : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ))
    (hK_lo : (X : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (301 / 5000 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (301 / 5000 : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ))
    (hy_lo : (X : ℝ) ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (10301 / 10000 : ℝ)) :
    ‖∑ k ∈ Finset.Ioc K_lo K_hi,
      ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
        ((c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
          Andrica.Vendor.e (y / (k : ℝ))‖ ≤
      64000 * (1 + Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ (949 / 2500 : ℝ) := by linarith only [hX_949]
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne X 0 with rfl | hX0
    · simp only [Nat.cast_zero] at hpow1
      have hzero : (0 : ℝ) ^ (949 / 2500 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      linarith only [hpow1, hzero]
    · have : 1 ≤ X := Nat.pos_of_ne_zero hX0
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set A₀ : ℕ := V + 1
  set L : ℕ := Nat.log 2 K_hi + 1
  set B_top : ℕ := 2 ^ L * A₀
  have hA₀_16 : 16 ≤ A₀ := by omega
  have hK_lt_Btop : K_hi < B_top := by
    have h1 : K_hi < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) K_hi
    have h2 : 2 ^ L ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hbij :
      (∑ k ∈ Finset.Ioc K_lo K_hi,
        ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
          ((c₂ V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))) =
        ∑ m ∈ Finset.Ico A₀ B_top,
          ∑ r ∈ (Finset.Ico A₀ B_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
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
      have hK_lt : K_lo < x.2.1 * x.2.2 := by rw [hmul]; exact hK
      have hS_le : x.2.1 * x.2.2 ≤ K_hi := by rw [hmul]; exact hS_k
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
        ∑ r ∈ (Finset.Ico A₀ B_top).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
          ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ))) =
        ∑ m ∈ Finset.Ico A₀ B_top, ∑ r ∈ Finset.Ico A₀ B_top, vaughanG_band c₂ K_lo K_hi V y m r := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_filter]
    rfl
  rw [hG_eq]
  have hsplit_outer :
      (∑ m ∈ Finset.Ico A₀ B_top, ∑ r ∈ Finset.Ico A₀ B_top, vaughanG_band c₂ K_lo K_hi V y m r) =
        ((allQuarterBlocks A₀ L).map (fun p ↦
          ((allQuarterBlocks A₀ L).map (fun q ↦
            ∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
              vaughanG_band c₂ K_lo K_hi V y m r)).sum)).sum := by
    dsimp only [B_top]
    rw [sum_allQuarterBlocks hA₀_16 L]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    have hinner : ∀ m : ℕ,
        (∑ r ∈ Finset.Ico A₀ (2 ^ L * A₀), vaughanG_band c₂ K_lo K_hi V y m r) =
          ((allQuarterBlocks A₀ L).map (fun q ↦
            ∑ r ∈ Finset.Ico q.1 q.2, vaughanG_band c₂ K_lo K_hi V y m r)).sum :=
      fun m ↦ sum_allQuarterBlocks hA₀_16 L (vaughanG_band c₂ K_lo K_hi V y m)
    simp_rw [hinner]
    clear hinner
    induction (allQuarterBlocks A₀ L) with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih]
  rw [hsplit_outer]
  set U_II : ℝ := 1000 * (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (4999 / 10000 : ℝ)
  have hU_nn : 0 ≤ U_II := by dsimp [U_II]; positivity
  have hblock : ∀ p ∈ allQuarterBlocks A₀ L, ∀ q ∈ allQuarterBlocks A₀ L,
      ‖∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
        vaughanG_band c₂ K_lo K_hi V y m r‖ ≤ U_II := by
    intro p hp q hq
    have hp_sp := mem_allQuarterBlocks_spec hA₀_16 hp
    have hq_sp := mem_allQuarterBlocks_spec hA₀_16 hq
    have hfilter :
        (∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
          vaughanG_band c₂ K_lo K_hi V y m r) =
          ∑ m ∈ Finset.Ico p.1 p.2,
            ∑ r ∈ (Finset.Ico q.1 q.2).filter (fun r ↦ K_lo < m * r ∧ m * r ≤ K_hi),
              ((c₂ V m * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
                Andrica.Vendor.e (y / ((m * r : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
      rfl
    rw [hfilter]
    exact norm_sum_typeII_block_band_le c₂ hc2 hX_949 hV_lo hV_hi hK_lo
      hQ1 hQ_lo hQ_hi hp_sp.1 hp_sp.2.1 hp_sp.2.2.1 hp_sp.2.2.2.1 hp_sp.2.2.2.2
      hq_sp.1 hq_sp.2.1 hq_sp.2.2.1 hq_sp.2.2.2.1 hq_sp.2.2.2.2 hK_hi hy_lo hy_hi hV15
  have hnorm_outer := norm_double_list_sum_le (allQuarterBlocks A₀ L) (allQuarterBlocks A₀ L)
    (fun p q ↦ ∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
      vaughanG_band c₂ K_lo K_hi V y m r)
    hU_nn hblock
  have hlen : ((allQuarterBlocks A₀ L).length : ℝ) = 4 * (L : ℝ) := by
    rw [allQuarterBlocks_length]; push_cast; ring
  have hL_le : (L : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have hK_le_2X : K_hi ≤ 2 * X := by
      have h1 : (K_hi : ℝ) ≤ (X : ℝ) := hK_hi.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (53 / 100 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]))
      have h2 : (K_hi : ℝ) ≤ 2 * (X : ℝ) := by linarith
      exact_mod_cast h2
    have hX1_nat : 1 ≤ X := by exact_mod_cast hX1
    have hlog_mono : Nat.log 2 K_hi ≤ Nat.log 2 (2 * X) := Nat.log_mono_right hK_le_2X
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hL_nat : L ≤ Nat.log 2 X + 2 := by dsimp [L]; omega
    have hL_R : (L : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hL_nat
    have hnat := nat_log_two_le_two_mul_log hX1_nat
    linarith
  have hlen_le : ((allQuarterBlocks A₀ L).length : ℝ) ≤ 8 * (1 + Real.log (X : ℝ)) := by
    linarith
  calc ‖((allQuarterBlocks A₀ L).map (fun p ↦
          ((allQuarterBlocks A₀ L).map (fun q ↦
            ∑ m ∈ Finset.Ico p.1 p.2, ∑ r ∈ Finset.Ico q.1 q.2,
              vaughanG_band c₂ K_lo K_hi V y m r)).sum)).sum‖
      ≤ ((allQuarterBlocks A₀ L).length : ℝ) * ((allQuarterBlocks A₀ L).length : ℝ) * U_II :=
        hnorm_outer
    _ ≤ (8 * (1 + Real.log (X : ℝ))) * (8 * (1 + Real.log (X : ℝ))) * U_II := by gcongr
    _ = 64000 * (1 + Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
        dsimp [U_II]; ring

private lemma abs_sum_vonMangoldt_fract_band_le
    (htypeI_weyl : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      5 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B *
          (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {X K_lo K_hi : ℕ} (hX : (2 : ℝ) ^ (40000 : ℝ) ≤ (X : ℝ))
    (hK_lo : (X : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (K_lo : ℝ))
    (hK_hi : (K_hi : ℝ) ≤ (X : ℝ) ^ (53 / 100 : ℝ)) :
    |∑ k ∈ Finset.Ioc K_lo K_hi,
      ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
      1080000000 * (480000 : ℝ) ^ 6 * (X : ℝ) ^ (9999 / 20000 : ℝ) := by
  obtain ⟨hX2, hX16, hJ, hQ, hV, _, h1979, h949, h6979⟩ := rpow_bounds_of_two_pow_40000 hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set J : ℕ := Nat.floor ((X : ℝ) ^ (301 / 10000 : ℝ))
  set V : ℕ := Nat.floor ((X : ℝ) ^ (3021 / 20000 : ℝ))
  set Q : ℕ := Nat.floor ((X : ℝ) ^ (301 / 5000 : ℝ))
  have hJ_bd := floor_bounds_of_ge (by linarith only [hJ] : (2 : ℝ) ≤ (X : ℝ) ^ (301 / 10000 : ℝ))
  have hJ_ge2 : 2 ≤ J := by
    have h1 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ]
    exact_mod_cast h1
  have hQ_bd := floor_bounds_of_ge (by linarith only [hQ] : (2 : ℝ) ≤ (X : ℝ) ^ (301 / 5000 : ℝ))
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith only [hQ_bd.1, hQ]
    exact_mod_cast this
  have hV_bd := floor_bounds_of_ge (by linarith only [hV] : (2 : ℝ) ≤ (X : ℝ) ^ (3021 / 20000 : ℝ))
  have hV15 : 15 ≤ V := by
    have : (15 : ℝ) ≤ (V : ℝ) := by linarith only [hV_bd.1, hV]
    exact_mod_cast this
  have hXhalf_ge : (X : ℝ) ^ (3021 / 20000 : ℝ) * 4 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (X : ℝ) ^ (3021 / 20000 : ℝ) * 4 ≤
        (X : ℝ) ^ (3021 / 20000 : ℝ) * (X : ℝ) ^ (6979 / 20000 : ℝ) :=
      mul_le_mul_of_nonneg_left (le_trans (by norm_num) h6979) (Real.rpow_nonneg hX_pos.le _)
    have h2 : (X : ℝ) ^ (3021 / 20000 : ℝ) * (X : ℝ) ^ (6979 / 20000 : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    linarith only [h1, h2]
  have hV_lt_K_lo : V < K_lo := by
    have h1 : (V : ℝ) + 1 ≤ (K_lo : ℝ) := by
      have hK_ge : 2 * (X : ℝ) ^ (3021 / 20000 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) / 2 := by linarith only [hXhalf_ge]
      linarith only [hV_bd.2, hK_lo, hK_ge, hV]
    exact_mod_cast (by linarith : (V : ℝ) < (K_lo : ℝ))
  set S_band : Finset ℕ := Finset.Ioc K_lo K_hi
  have hsaw := abs_sum_mul_fract_sub_half_le_trig_sum S_band ArithmeticFunction.vonMangoldt
    (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (fun k ↦ (X : ℝ) / (k : ℝ)) hJ_ge2
  have hmain_err :
      200 * ((∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k) / (J : ℝ)) ≤
        2400 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
    have hsub : S_band ⊆ Finset.Icc 2 K_hi := by
      intro k hk
      simp only [S_band, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      omega
    have hsumΛ : ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k ≤ 6 * (K_hi : ℝ) := by
      calc ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k
          ≤ ∑ k ∈ Finset.Icc 2 K_hi, ArithmeticFunction.vonMangoldt k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ 6 * (K_hi : ℝ) := sum_vonMangoldt_Icc_two_le K_hi
    have hS_6 : ∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k ≤ 6 * (X : ℝ) ^ (53 / 100 : ℝ) := by
      linarith only [hsumΛ, hK_hi]
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    have hdiv : (∑ k ∈ S_band, ArithmeticFunction.vonMangoldt k) / (J : ℝ) ≤
        (6 * (X : ℝ) ^ (53 / 100 : ℝ)) / ((X : ℝ) ^ (301 / 10000 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hS_6 hJ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_bd.1)
    have hEq : (6 * (X : ℝ) ^ (53 / 100 : ℝ)) / ((X : ℝ) ^ (301 / 10000 : ℝ) / 2) =
        12 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
      rw [show (6 * (X : ℝ) ^ (53 / 100 : ℝ)) / ((X : ℝ) ^ (301 / 10000 : ℝ) / 2) =
          12 * ((X : ℝ) ^ (53 / 100 : ℝ) / (X : ℝ) ^ (301 / 10000 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    linarith only [hdiv, hEq]
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have htrig_term : ∀ h ∈ Finset.Icc 1 (2 * J),
      ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
        Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
        224000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
    intro h hh
    have hh_mem := Finset.mem_Icc.mp hh
    set y : ℝ := (h : ℝ) * (X : ℝ)
    have hy_lo : (X : ℝ) ≤ y := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
      dsimp [y]
      nlinarith only [hh1, hX_pos]
    have hy_hi : y ≤ 2 * (X : ℝ) ^ (10301 / 10000 : ℝ) := by
      have hh2 : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
      have h1 : (h : ℝ) * (X : ℝ) ≤ (2 * (X : ℝ) ^ (301 / 10000 : ℝ)) * (X : ℝ) := by
        have : (h : ℝ) ≤ 2 * (X : ℝ) ^ (301 / 10000 : ℝ) := hh2.trans (by linarith only [hJ_bd.2])
        exact mul_le_mul_of_nonneg_right this hX_pos.le
      have h2 : (2 * (X : ℝ) ^ (301 / 10000 : ℝ)) * (X : ℝ) = 2 * (X : ℝ) ^ (10301 / 10000 : ℝ) := by
        rw [mul_assoc, show (X : ℝ) ^ (301 / 10000 : ℝ) * (X : ℝ) =
          (X : ℝ) ^ (301 / 10000 : ℝ) * (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos]
        norm_num
      exact h1.trans h2.le
    have hv_sum :
        (∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))) =
          (∑ k ∈ S_band,
            ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
              (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_band,
            ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
              ((vaughanTypeICoeff V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))) -
          (∑ k ∈ S_band,
            ∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
              ((vaughanTypeIICoeff V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) *
                Andrica.Vendor.e (y / (k : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_gt : V < k := lt_trans hV_lt_K_lo (Finset.mem_Ioc.mp hk).1
      have hk_v := vaughan_vonMangoldt_eq (by omega : 1 ≤ V) hk_gt
      have hk_C : (ArithmeticFunction.vonMangoldt k : ℂ) =
          ((∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
            (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) -
          ((∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
            vaughanTypeICoeff V mb.1 : ℝ) : ℂ) -
          ((∑ mr ∈ k.divisorsAntidiagonal.filter (fun mr ↦ V < mr.1 ∧ V < mr.2),
            vaughanTypeIICoeff V mr.1 * ArithmeticFunction.vonMangoldt mr.2 : ℝ) : ℂ) := by
        rw [hk_v]
        push_cast
        rfl
      rw [hk_C, show (h : ℝ) * ((X : ℝ) / (k : ℝ)) = y / (k : ℝ) by dsimp [y]; ring]
      simp_rw [sub_mul, Complex.ofReal_sum, Finset.sum_mul]
    rw [hv_sum]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    have hX6979' : (10 : ℝ) ≤ (X : ℝ) ^ (6979 / 20000 : ℝ) := by linarith only [h6979]
    have hX1979' : (10 : ℝ) ≤ (X : ℝ) ^ (1979 / 10000 : ℝ) := by linarith only [h1979]
    have hI1 := norm_sum_I_one_band_le htypeI_weyl hX2 hX6979' hK_hi hK_lo hV_bd.2
      (by omega) hy_lo hy_hi
    have hI2 := norm_sum_I_two_band_le vaughanTypeICoeff abs_vaughanTypeICoeff_le htypeI_weyl
      hX2 hX1979' hK_hi hK_lo hV_bd.2 (by omega) hy_lo hy_hi
    have hII := norm_sum_II_band_le vaughanTypeIICoeff
      (fun hV hM ↦ sum_sq_vaughanTypeIICoeff_Ico_le_pure hV hM)
      h949 hV15 hV_bd.1 hV_bd.2 hK_lo hQ1 hQ_bd.1 hQ_bd.2 hK_hi hy_lo hy_hi
    have hL1_2_le_5 : L1 ^ 2 ≤ L1 ^ 5 := pow_le_pow_right₀ hL1_ge1 (by omega)
    have hX4999_nn : 0 ≤ (X : ℝ) ^ (4999 / 10000 : ℝ) := Real.rpow_nonneg hX_pos.le _
    have hI1' :
        ‖∑ k ∈ S_band, ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V),
          (((ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
            Andrica.Vendor.e (y / (k : ℝ))‖ ≤ 80000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
      refine hI1.trans ?_
      change 80000 * L1 ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) ≤
        80000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ)
      gcongr
    have hI2' :
        ‖∑ k ∈ S_band, ∑ mb ∈ k.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V ^ 2),
          ((vaughanTypeICoeff V mb.1 : ℝ) : ℂ) * Andrica.Vendor.e (y / (k : ℝ))‖ ≤
          80000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
      refine hI2.trans ?_
      change 80000 * L1 ^ 2 * (X : ℝ) ^ (4999 / 10000 : ℝ) ≤
        80000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ)
      gcongr
    linarith only [hI1', hI2', hII]
  have hharm : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
    have h1 := sum_inv_Icc_one_le (by omega : 1 ≤ 2 * J)
    have hJ_le_X : (2 * J : ℕ) ≤ 2 * X := by
      have hJ_le_rpow : (J : ℝ) ≤ (X : ℝ) := hJ_bd.2.trans
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (301 / 10000 : ℝ) ≤ 1)).trans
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
        (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
          Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
        1075200000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
    have h1 :
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * ‖∑ k ∈ S_band, (ArithmeticFunction.vonMangoldt k : ℂ) *
            Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / (k : ℝ)))‖ ≤
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * (224000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ)) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      exact mul_le_mul_of_nonneg_left (htrig_term h hh) (by positivity)
    rw [← Finset.sum_mul] at h1
    have h2 : (∑ h ∈ Finset.Icc 1 (2 * J), 1 / (h : ℝ)) * (224000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ)) ≤
        (4 * L1) * (224000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hharm (by positivity)
    linarith only [h1, h2, show (1200 : ℝ) * ((4 * L1) * (224000 * L1 ^ 5 * (X : ℝ) ^ (4999 / 10000 : ℝ))) =
      1075200000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) by ring]
  have hL1_6_le : L1 ^ 6 ≤ (480000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 40000 : ℝ) := by
    have hlog := one_add_log_le_rpow hX1
    have h6 : L1 ^ 6 ≤ (480000 * (X : ℝ) ^ (1 / 240000 : ℝ)) ^ 6 := by
      change (1 + Real.log (X : ℝ)) ^ 6 ≤ _
      gcongr
    have hpow : (480000 * (X : ℝ) ^ (1 / 240000 : ℝ)) ^ 6 =
        (480000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 40000 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 240000 : ℝ)), ← Real.rpow_mul hX_pos.le]
      norm_num
    linarith only [h6, hpow]
  have htot_L1 :
      |∑ k ∈ S_band,
        ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        1080000000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
    have htri_tot :
        |∑ k ∈ S_band,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
        2400 * (X : ℝ) ^ (4999 / 10000 : ℝ) + 1075200000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) :=
      hsaw.trans (add_le_add hmain_err htrig_sum)
    have hX4999_nn : 0 ≤ (X : ℝ) ^ (4999 / 10000 : ℝ) := Real.rpow_nonneg hX_pos.le _
    have h1_le_L6 : 1 ≤ L1 ^ 6 := one_le_pow₀ hL1_ge1
    have hX_le_L6 : (X : ℝ) ^ (4999 / 10000 : ℝ) ≤ L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) :=
      le_mul_of_one_le_left hX4999_nn h1_le_L6
    have hL6_X_nn : 0 ≤ L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) := mul_nonneg (by linarith) hX4999_nn
    linarith only [htri_tot, hX_le_L6, hL6_X_nn]
  have hrpow_combine :
      1080000000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) ≤
        1080000000 * (480000 : ℝ) ^ 6 * (X : ℝ) ^ (9999 / 20000 : ℝ) := by
    have h1 : 1080000000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ) ≤
        1080000000 * ((480000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 40000 : ℝ)) * (X : ℝ) ^ (4999 / 10000 : ℝ) := by
      gcongr
    have h2 : (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (4999 / 10000 : ℝ) =
        (X : ℝ) ^ (1 / 40000 + 4999 / 10000 : ℝ) := (Real.rpow_add hX_pos _ _).symm
    have h3 : (X : ℝ) ^ (1 / 40000 + 4999 / 10000 : ℝ) ≤ (X : ℝ) ^ (9999 / 20000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hprod : (X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (4999 / 10000 : ℝ) ≤ (X : ℝ) ^ (9999 / 20000 : ℝ) :=
      h2.le.trans h3
    calc 1080000000 * L1 ^ 6 * (X : ℝ) ^ (4999 / 10000 : ℝ)
        ≤ 1080000000 * ((480000 : ℝ) ^ 6 * (X : ℝ) ^ (1 / 40000 : ℝ)) * (X : ℝ) ^ (4999 / 10000 : ℝ) := h1
      _ = 1080000000 * (480000 : ℝ) ^ 6 * ((X : ℝ) ^ (1 / 40000 : ℝ) * (X : ℝ) ^ (4999 / 10000 : ℝ)) := by ring
      _ ≤ 1080000000 * (480000 : ℝ) ^ 6 * (X : ℝ) ^ (9999 / 20000 : ℝ) := by gcongr
  exact htot_L1.trans hrpow_combine

/-- **T112.1 (Unconditional `O(p_n^{9999/20000})` Von Mangoldt Fractional Bound Up To `⌊p_n^{53/100}⌋`)**:
Given the all-scale `(1 / 6, 2 / 3)` Weyl Type-I bound (`T111.2`), proves unconditionally for all `n : ℕ` that
`|andricaVonMangoldtFracSumUpTo n ⌊p_n^{53/100}⌋| ≤ C * p_n ^ (9999 / 20000)` (`= o(andricaSpan n)`). -/
theorem exists_abs_andricaVonMangoldtFracSumUpTo_fifty_three_hundredths_of_weyl
    (htypeI_weyl : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      5 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ n ∈ Finset.Ico D B, 0 ≤ w n) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, (w b : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B *
          (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ)))| ≤
        C * (nthPrime n : ℝ) ^ (9999 / 20000 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_andricaVonMangoldtFracSum_le_rpow_forty_nine_hundredths
  set X₀ : ℝ := (2 : ℝ) ^ (40000 : ℝ)
  set C₁ : ℝ := 1080000000 * (480000 : ℝ) ^ 6
  set C : ℝ := max (6 * X₀ ^ (601 / 20000 : ℝ)) (C₀ + 3 * C₁)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun n ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set K' := Nat.floor ((p : ℝ) ^ (53 / 100 : ℝ))
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
  have hp_le_U : p ≤ U := by omega
  by_cases hp_big : X₀ ≤ (p : ℝ)
  · obtain ⟨_, hp16, _, _, _, hp3_100, _, _, _⟩ := rpow_bounds_of_two_pow_40000 hp_big
    have hp7 : 7 ≤ p := by
      have : (7 : ℝ) ≤ (p : ℝ) := by linarith only [hp16]
      exact_mod_cast this
    have hU_big : X₀ ≤ (U : ℝ) := hp_big.trans (by exact_mod_cast hp_le_U)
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
    set D := Nat.sqrt U
    have hD_ge4 : 4 ≤ D := by
      have h16_U : 16 ≤ U := by
        have : (16 : ℝ) ≤ (U : ℝ) := hp16.trans (by exact_mod_cast hp_le_U)
        exact_mod_cast this
      exact Nat.le_sqrt.mpr (by omega)
    have hD_le_2sqrt : (D : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hD2 : (D : ℝ) ^ 2 ≤ (U : ℝ) := by exact_mod_cast Nat.sqrt_le' U
      have hU2p : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_le_2p
      have hsq2 : (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]
        linarith only [hD2, hU2p]
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq2
    have hD_lt_K' : D < K' := by
      have hp_53 : 65536 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) := by
        have hmul : 65536 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (3 / 100 : ℝ) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right hp3_100 (Real.sqrt_nonneg _)
        have heq : (p : ℝ) ^ (3 / 100 : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) ^ (53 / 100 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
          norm_num
        linarith only [hmul, heq]
      have hsqrt_ge4 : 4 ≤ Real.sqrt (p : ℝ) := by
        have : (4 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp16]
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt this
      have hK_gt : (p : ℝ) ^ (53 / 100 : ℝ) - 1 < (K' : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (53 / 100 : ℝ))
        linarith only [hlt]
      have hD_lt_R : (D : ℝ) < (K' : ℝ) := by linarith only [hD_le_2sqrt, hp_53, hsqrt_ge4, hK_gt]
      exact_mod_cast hD_lt_R
    have hsplit_set : Finset.Icc 2 K' = Finset.Icc 2 D ∪ Finset.Ioc D K' := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 2 D) (Finset.Ioc D K') := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
      omega
    have hfrac_split :
        andricaVonMangoldtFracSumUpTo n K' =
          andricaVonMangoldtFracSum n +
            ((∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
              (∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2))) := by
      unfold andricaVonMangoldtFracSumUpTo
      rw [hsplit_set, Finset.sum_union hdisj, ← andricaVonMangoldtFracSumUpTo_sqrt_eq n]
      unfold andricaVonMangoldtFracSumUpTo
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
      ring
    have hsqrt_U_le_2D : Real.sqrt (U : ℝ) ≤ 2 * (D : ℝ) := by
      have hlt : U < (D + 1) ^ 2 := Nat.lt_succ_sqrt' U
      have hltR : (U : ℝ) < ((D : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hsq : Real.sqrt (U : ℝ) ≤ (D : ℝ) + 1 := by
        calc Real.sqrt (U : ℝ)
            ≤ Real.sqrt (((D : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hltR.le
          _ = (D : ℝ) + 1 := Real.sqrt_sq (by positivity)
      have hD4_R : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge4
      linarith only [hsq, hD4_R]
    have hD_lo_U : (U : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (D : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      linarith only [hsqrt_U_le_2D]
    have hD_lo_p : (p : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (D : ℝ) := by
      have h1 : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (U : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp_le_U) (by norm_num)
      linarith only [h1, hD_lo_U]
    have hK'_hi_p : (K' : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
    have hK'_hi_U : (K' : ℝ) ≤ (U : ℝ) ^ (53 / 100 : ℝ) :=
      hK'_hi_p.trans (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp_le_U) (by norm_num))
    have hbd_U := abs_sum_vonMangoldt_fract_band_le htypeI_weyl hU_big hD_lo_U hK'_hi_U
    have hbd_p := abs_sum_vonMangoldt_fract_band_le htypeI_weyl hp_big hD_lo_p hK'_hi_p
    have hU_rpow : (U : ℝ) ^ (9999 / 20000 : ℝ) ≤ 2 * (p : ℝ) ^ (9999 / 20000 : ℝ) := by
      calc (U : ℝ) ^ (9999 / 20000 : ℝ)
          ≤ (2 * (p : ℝ)) ^ (9999 / 20000 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_2p) (by norm_num)
        _ = (2 : ℝ) ^ (9999 / 20000 : ℝ) * (p : ℝ) ^ (9999 / 20000 : ℝ) :=
            Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (9999 / 20000 : ℝ) := by
            have h2_le : (2 : ℝ) ^ (9999 / 20000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h2_le
            exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hp_pos.le _)
    have hbd0 : |andricaVonMangoldtFracSum n| ≤ C₀ * (p : ℝ) ^ (9999 / 20000 : ℝ) := by
      have h0 := hC₀ n hp7
      have hexp : (p : ℝ) ^ (49 / 100 : ℝ) ≤ (p : ℝ) ^ (9999 / 20000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      exact h0.trans (mul_le_mul_of_nonneg_left hexp hC₀_pos.le)
    rw [hfrac_split]
    have htri :
        |andricaVonMangoldtFracSum n +
            ((∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
              (∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2)))| ≤
          |andricaVonMangoldtFracSum n| +
            (|∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)| +
              |∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    have hC₁_nn : 0 ≤ C₁ := by positivity
    calc |andricaVonMangoldtFracSum n +
            ((∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
              (∑ k ∈ Finset.Ioc D K',
                ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2)))|
        ≤ C₀ * (p : ℝ) ^ (9999 / 20000 : ℝ) + (C₁ * (U : ℝ) ^ (9999 / 20000 : ℝ) + C₁ * (p : ℝ) ^ (9999 / 20000 : ℝ)) :=
          htri.trans (add_le_add hbd0 (add_le_add hbd_U hbd_p))
      _ ≤ C₀ * (p : ℝ) ^ (9999 / 20000 : ℝ) + (C₁ * (2 * (p : ℝ) ^ (9999 / 20000 : ℝ)) + C₁ * (p : ℝ) ^ (9999 / 20000 : ℝ)) := by
          gcongr
      _ = (C₀ + 3 * C₁) * (p : ℝ) ^ (9999 / 20000 : ℝ) := by ring
      _ ≤ C * (p : ℝ) ^ (9999 / 20000 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp_pos.le _)
  · have hp_lt : (p : ℝ) < X₀ := lt_of_not_ge hp_big
    have hsmall : |andricaVonMangoldtFracSumUpTo n K'| ≤ 6 * (p : ℝ) ^ (53 / 100 : ℝ) := by
      have h1 : |andricaVonMangoldtFracSumUpTo n K'| ≤ ∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k := by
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
      have h2 := sum_vonMangoldt_Icc_two_le K'
      have h3 : (K' : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
      linarith only [h1, h2, h3]
    have hpow_split : (p : ℝ) ^ (53 / 100 : ℝ) = (p : ℝ) ^ (601 / 20000 : ℝ) * (p : ℝ) ^ (9999 / 20000 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    have hp_rpow : (p : ℝ) ^ (601 / 20000 : ℝ) ≤ X₀ ^ (601 / 20000 : ℝ) :=
      Real.rpow_le_rpow hp_pos.le hp_lt.le (by norm_num)
    have hC_le : 6 * X₀ ^ (601 / 20000 : ℝ) ≤ C := le_max_left _ _
    have hp9999_nn : 0 ≤ (p : ℝ) ^ (9999 / 20000 : ℝ) := Real.rpow_nonneg hp_pos.le _
    calc |andricaVonMangoldtFracSumUpTo n K'|
        ≤ 6 * ((p : ℝ) ^ (601 / 20000 : ℝ) * (p : ℝ) ^ (9999 / 20000 : ℝ)) := by
          rw [← hpow_split]; exact hsmall
      _ = (6 * (p : ℝ) ^ (601 / 20000 : ℝ)) * (p : ℝ) ^ (9999 / 20000 : ℝ) := by ring
      _ ≤ (6 * X₀ ^ (601 / 20000 : ℝ)) * (p : ℝ) ^ (9999 / 20000 : ℝ) := by gcongr
      _ ≤ C * (p : ℝ) ^ (9999 / 20000 : ℝ) := mul_le_mul_of_nonneg_right hC_le hp9999_nn

/-- **T112.2 (100%-GRH-Free `p_n^{47/100}` Sub-`√p_n` Cofactor Gateway `3P'`)**:
Upgrades `SubSqrtCofactorGateway` (`T105.2`) from `d ≤ U_n / ⌊p_n^{51/100}⌋` down to `d ≤ U_n / ⌊p_n^{53/100}⌋`
(`tripling the minimum cofactor width log-exponent from p_n^{1/100} to p_n^{3/100}`). -/
theorem exists_unconditional_fifty_three_hundredths_cofactor_gateway_of_frac
    (hfrac : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ)))| ≤
        C * (nthPrime n : ℝ) ^ (9999 / 20000 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  let K : ℕ → ℕ := fun n ↦ Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hK_top : Filter.Tendsto K Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 53 / 100)).comp hp_atTop)
  have hK_le : ∀ᶠ n in Filter.atTop, K n ≤ nthPrime n := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (two_le_nthPrime n))
    have hpow : (nthPrime n : ℝ) ^ (53 / 100 : ℝ) ≤ (nthPrime n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (53 / 100 : ℝ) ≤ 1)
    exact Nat.floor_le_of_le hpow
  have hD_top : Filter.Tendsto (fun n ↦ counterexampleUpper n / K n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have h_rpow47 : Filter.Tendsto (fun n ↦ (nthPrime n : ℝ) ^ (47 / 100 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 100)).comp hp_atTop
    have hev : ∀ᶠ n in Filter.atTop,
        (16 : ℝ) ≤ (nthPrime n : ℝ) ∧ (B : ℝ) + 1 ≤ (nthPrime n : ℝ) ^ (47 / 100 : ℝ) :=
      (hp_atTop.eventually_ge_atTop 16).and (h_rpow47.eventually_ge_atTop ((B : ℝ) + 1))
    refine hev.mono fun n hn ↦ ?_
    rcases hn with ⟨hp16, hp47⟩
    have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by linarith
    have hK_ge1_R : (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (53 / 100 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hK_pos : 0 < K n := Nat.floor_pos.mpr hK_ge1_R
    have hK_pos_R : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hK_pos
    have hK_le_rpow : (K n : ℝ) ≤ (nthPrime n : ℝ) ^ (53 / 100 : ℝ) :=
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
    have hp47_le_div : (nthPrime n : ℝ) ^ (47 / 100 : ℝ) ≤ (nthPrime n : ℝ) / (K n : ℝ) := by
      have h1 : (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (53 / 100 : ℝ) ≤ (nthPrime n : ℝ) / (K n : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
      have h2 : (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (53 / 100 : ℝ) = (nthPrime n : ℝ) ^ (47 / 100 : ℝ) := by
        rw [show (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (53 / 100 : ℝ) =
            (nthPrime n : ℝ) ^ (1 : ℝ) / (nthPrime n : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith only [h1, h2]
    have hB_lt : (B : ℝ) < ((counterexampleUpper n / K n : ℕ) : ℝ) + 1 := by
      linarith only [hp47, hp47_le_div, hdiv_lt]
    have hB_lt_nat : B < counterexampleUpper n / K n + 1 := by exact_mod_cast hB_lt
    omega
  have hfrac' : ∃ C : ℝ, ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (K n)| ≤ C * (nthPrime n : ℝ) ^ (1 / 2 - (1 / 20000 : ℝ) : ℝ) := by
    obtain ⟨C, _, hC⟩ := hfrac
    refine ⟨C, fun n ↦ ?_⟩
    have hexp : (1 / 2 - (1 / 20000 : ℝ) : ℝ) = 9999 / 20000 := by norm_num
    rw [hexp]
    exact hC n
  exact exists_asymmetric_centered_cofactor_gateway_of_frac_littleO
    K (δ := 1 / 20000) (by norm_num) hK_top hD_top hK_le hfrac'

private lemma psi_Ioc_sub {a b : ℕ} (hab : a ≤ b) :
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

private lemma abs_fifty_three_hundredths_cofactor_sum_sub_chebyshevPsiRemainder_le {n : ℕ}
    (hp : (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ)) :
    |(∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ))))| ≤
      1000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K := Nat.floor ((p : ℝ) ^ (53 / 100 : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hp_3_100 : (16 : ℝ) ≤ (p : ℝ) ^ (3 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 3 / 100)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (3 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 3)
    linarith
  have hp_sqrt_ge16 : (16 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (50 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 50)
    linarith
  have hp_53_eq : (p : ℝ) ^ (53 / 100 : ℝ) = (p : ℝ) ^ (3 / 100 : ℝ) * Real.sqrt (p : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    norm_num
  have hp_53_ge : 16 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) := by
    rw [hp_53_eq]
    exact mul_le_mul_of_nonneg_right hp_3_100 (Real.sqrt_nonneg _)
  have hH_le_R : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hH_def : (H : ℝ) = 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      unfold H andricaSpan
      push_cast
      rfl
    linarith
  have hH_lt_K : H < K := by
    have hlt_fl : (p : ℝ) ^ (53 / 100 : ℝ) - 1 < (K : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (53 / 100 : ℝ))
      linarith
    have hR : (H : ℝ) < (K : ℝ) := by linarith
    exact Nat.cast_lt.mp hR
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hK_pos : 0 < K := by omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpow : (K : ℝ) ≤ (p : ℝ) ^ (53 / 100 : ℝ) :=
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
    have hp47_ge : (16 : ℝ) ≤ (p : ℝ) ^ (47 / 100 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 47 / 100)
      rw [← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      have h2 : (16 : ℝ) ≤ (16 : ℝ) ^ (47 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by norm_num : (1 : ℝ) ≤ 47)
      linarith
    have hp_div_ge : (p : ℝ) ^ (47 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
      have h1 : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
      have h2 : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) = (p : ℝ) ^ (47 / 100 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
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
      (psi_Ioc_sub hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hU_le_2p : U ≤ 2 * p := by
      have hH_le_p : H ≤ p := by
        have hp_le_K : (K : ℝ) ≤ (p : ℝ) := by
          have : (p : ℝ) ^ (53 / 100 : ℝ) ≤ (p : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num : (53 / 100 : ℝ) ≤ 1)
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
    have hdstar_ge : (p : ℝ) ^ (47 / 100 : ℝ) ≤ (dstar : ℝ) := by
      have hp_lt_Kd : p < K * dstar := Nat.lt_mul_div_succ p hK_pos
      have hp_lt_Kd_R : (p : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hp_lt_Kd
      have h1 : (p : ℝ) / (K : ℝ) < (dstar : ℝ) := (div_lt_iff₀ hK_pos_R).mpr (by linarith)
      have h2 : (p : ℝ) ^ (47 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) := by
        have ha : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) ≤ (p : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_le_rpow
        have hb : (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) = (p : ℝ) ^ (47 / 100 : ℝ) := by
          rw [show (p : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) =
              (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (53 / 100 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hp_pos]
          norm_num
        linarith
      linarith
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ 3 * (p : ℝ) ^ (3 / 100 : ℝ) := by
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      have hp47_pos : (0 : ℝ) < (p : ℝ) ^ (47 / 100 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (47 / 100 : ℝ) :=
        div_le_div₀ (by positivity) hH_le_R hp47_pos hdstar_ge
      have h2 : (3 * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (47 / 100 : ℝ) = 3 * (p : ℝ) ^ (3 / 100 : ℝ) := by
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
        600 * (p : ℝ) ^ (1 / 25 : ℝ) := by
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
          (3 * (p : ℝ) ^ (3 / 100 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have h2 : (3 * (p : ℝ) ^ (3 / 100 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
          600 * (p : ℝ) ^ (1 / 25 : ℝ) := by
        rw [show (3 * (p : ℝ) ^ (3 / 100 : ℝ)) * (200 * (p : ℝ) ^ (1 / 100 : ℝ)) =
            600 * ((p : ℝ) ^ (3 / 100 : ℝ) * (p : ℝ) ^ (1 / 100 : ℝ)) by ring,
          ← Real.rpow_add hp_pos]
        norm_num
      linarith
    have hp_3_le_25 : (p : ℝ) ^ (3 / 100 : ℝ) ≤ (p : ℝ) ^ (1 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num)
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- **T112.3 (100%-GRH-Free, 100%-Floor-Free `p_n^{47/100}` Real Chebyshev Remainder Gateway `3P''`)**:
Upgrades `FloorFreeChebyshevRemainderGateway` (`T107.3`) from `d ≤ p_n / ⌊p_n^{51/100}⌋` down to
`d ≤ p_n / ⌊p_n^{53/100}⌋` (`with zero floors, zero max clipping, and minimum interval width ≥ 2 p_n^{3/100}`). -/
theorem exists_unconditional_fifty_three_hundredths_floorFree_gateway_of_frac
    (hfrac : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ)))| ≤
        C * (nthPrime n : ℝ) ^ (9999 / 20000 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_fifty_three_hundredths_cofactor_gateway_of_frac hfrac
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hrpow_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (23 / 50 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 23 / 50)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) ∧
        (10000 : ℝ) ≤ (nthPrime n : ℝ) ^ (23 / 50 : ℝ) :=
    (hp_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))).and
      (hrpow_atTop.eventually_ge_atTop 10000)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max N₁ N₂, fun n hn hrem ↦ ?_⟩
  rcases hN₂ n (le_trans (le_max_right N₁ N₂) hn) with ⟨hp16, hp23⟩
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := lt_of_lt_of_le (by positivity) hp16
  have hH_gt : 2 * Real.sqrt (nthPrime n : ℝ) < (andricaSpan n : ℝ) := by
    have h1 : 2 * Real.sqrt (nthPrime n : ℝ) < (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (andricaSpan n : ℝ) = (⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ : ℝ) + 1 := by
      unfold andricaSpan
      push_cast
      ring
    linarith
  have h1000_le : 1000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) ≤ (1 / 20 : ℝ) * (andricaSpan n : ℝ) := by
    have h_mul : 10000 * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) ≤
        (nthPrime n : ℝ) ^ (23 / 50 : ℝ) * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) :=
      mul_le_mul_of_nonneg_right hp23 (Real.rpow_nonneg hp_pos.le _)
    have h_exp : (nthPrime n : ℝ) ^ (23 / 50 : ℝ) * (nthPrime n : ℝ) ^ (1 / 25 : ℝ) =
        Real.sqrt (nthPrime n : ℝ) := by
      rw [← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
      norm_num
    linarith
  have habs := abs_fifty_three_hundredths_cofactor_sum_sub_chebyshevPsiRemainder_le hp16
  have hsub_le :
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) := by
    have hle := (abs_le.mp habs).2
    linarith
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hsub_le

/-- **T112.4 (Unconditional `O(p_n^{9999/20000})` Von Mangoldt Fractional Bound Up To `⌊p_n^{53/100}⌋`)**:
Discharges the Weyl Type-I hypothesis via `WeylOneSixthExpPair` (`T111.2`), proving unconditionally for all `n : ℕ`
that `|andricaVonMangoldtFracSumUpTo n ⌊p_n^{53/100}⌋| ≤ C * p_n ^ (9999 / 20000)` (`= o(andricaSpan n)`). -/
theorem exists_abs_andricaVonMangoldtFracSumUpTo_fifty_three_hundredths :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ)))| ≤
        C * (nthPrime n : ℝ) ^ (9999 / 20000 : ℝ) :=
  exists_abs_andricaVonMangoldtFracSumUpTo_fifty_three_hundredths_of_weyl
    (fun w hD hDB hB2 hy0 hwn hwB hwm ↦
      norm_sum_typeI_weyl_one_sixth_all_pos_le w hD hDB hB2 hy0 hwn hwB hwm)

/-- **T112.5 (100%-GRH-Free `p_n^{47/100}` Sub-`√p_n` Cofactor Gateway `3P'` — Zero-Hypothesis Form)**:
Unconditionally eliminates every cofactor divisor `d > U_n / ⌊p_n^{53/100}⌋`. -/
theorem exists_unconditional_fifty_three_hundredths_cofactor_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (counterexampleUpper n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi
              ((max (Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unconditional_fifty_three_hundredths_cofactor_gateway_of_frac
    exists_abs_andricaVonMangoldtFracSumUpTo_fifty_three_hundredths

/-- **T112.6 (100%-GRH-Free, 100%-Floor-Free `p_n^{47/100}` Real Chebyshev Remainder Gateway `3P''` — Zero-Hypothesis Form)**:
Unconditionally reduces `AndricaAt n` to a `(9 / 10) * H` bound on the floor-free real Chebyshev remainder sum
over `2 ≤ d ≤ p_n / ⌊p_n^{53/100}⌋` (`minimum cofactor interval width ≥ 2 p_n^{3/100}`). -/
theorem exists_unconditional_fifty_three_hundredths_floorFree_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unconditional_fifty_three_hundredths_floorFree_gateway_of_frac
    exists_abs_andricaVonMangoldtFracSumUpTo_fifty_three_hundredths

/-- **T112.7 (100%-GRH-Free, 100%-Floor-Free Smooth-Tapered `(3 / 4) * H` Gateway on `D₁ = p_n / ⌊p_n^{53/100}⌋`)**:
Combines `T112.6` with `T110.1`–`T110.2` (`TaperedFloorFreeChebyshevGateway`) to shrink BOTH the divisor cutoff to
`D₁ = p_n / ⌊p_n^{53/100}⌋` (`~ p_n^{47/100}`) AND the target threshold to `(3 / 4) * H = 0.75 H`. -/
theorem exists_unconditional_tapered_fifty_three_hundredths_floorFree_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))
      (∑ d ∈ Finset.Icc 2 (5 * D₁ / 4),
        andricaLinearTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (3 / 4 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_fifty_three_hundredths_floorFree_gateway
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hev : ∀ᶠ n in Filter.atTop, (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) :=
    hp_atTop.eventually_ge_atTop ((16 : ℝ) ^ (100 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₂, hN₂⟩ := hev
  refine ⟨max N₁ N₂, fun n hn htap ↦ ?_⟩
  set K : ℕ := Nat.floor ((nthPrime n : ℝ) ^ (53 / 100 : ℝ))
  set D₁ : ℕ := nthPrime n / K
  have hp16 : (16 : ℝ) ^ (100 : ℝ) ≤ (nthPrime n : ℝ) :=
    hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := lt_of_lt_of_le (by positivity) hp16
  have hp1_le : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
    have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (100 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    linarith
  have hK_pos : 0 < K := by
    have hrpow_ge1 : (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (53 / 100 : ℝ) :=
      Real.one_le_rpow hp1_le (by norm_num)
    exact Nat.floor_pos.mpr hrpow_ge1
  have hK_le_p : K ≤ nthPrime n := by
    have h1 : (K : ℝ) ≤ (nthPrime n : ℝ) ^ (53 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
    have h2 : (nthPrime n : ℝ) ^ (53 / 100 : ℝ) ≤ (nthPrime n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1_le (by norm_num : (53 / 100 : ℝ) ≤ 1)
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
