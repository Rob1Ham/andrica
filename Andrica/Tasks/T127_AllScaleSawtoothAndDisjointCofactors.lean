import Andrica.SmoothTypeISubThreeQuarters
import Andrica.MinimalCounterexampleAndContiguity

/-!
# Task `T127` — Pairwise-Disjoint Cofactor Windows Below `⌊p_n / H⌋` & Unified All-Scale `O(X^{11/24})` Smooth Sawtooth Bound

Isolated Neon proof task (`Andrica/Tasks/T127_AllScaleSawtoothAndDisjointCofactors.lean`).
Read `Andrica/MinimalCounterexampleAndContiguity.lean` (`T120.3`: `cofactor_window_contiguous_of_mul_ge`),
`Andrica/HyperbolicKusminLandauDivisor.lean` (`lines 700–1065` for the sub-`√X` sawtooth bound),
`Andrica/SmoothTypeISubThreeQuarters.lean` (`T102.3`: `exists_abs_sum_sawtooth_Ioc_sqrt_le_rpow_eleven_twenty_fourths`),
and `research/mathlib_kb/04_discovered_patterns.md` first!

Verified with **`0` violations** across all adversarial `(p, H, u₁, u₂)` and prime sweeps in
`research/scratch/wave28_balanced_semiprime_and_bilinear.py` and `research/scratch/wave28_gate0_t126_t129.py`:
1. `cofactor_upper_div_le_lower_div_below_div_span`:
   Exact mirror complement to `T120.3`: whenever `1 ≤ u₁ < u₂ ≤ nthPrime n / andricaSpan n`,
   `counterexampleUpper n / u₂ ≤ nthPrime n / u₁` holds for **all** `n` with zero rounding exceptions!
2. `cofactor_windows_pairwise_disjoint_below_div_span`:
   Deduces that all cofactor windows `Finset.Ioc (p_n / u) (U_n / u)` for `1 ≤ u ≤ nthPrime n / andricaSpan n`
   are strictly pairwise disjoint!
3. `exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths`:
   Unifies `T93` (`below √X`, error `O(X^{3/8})`) and `T102` (`above √X up to X^{2/3}`, error `O(X^{11/24})`)
   into a **single universal (`∀ X A B : ℕ`, `1 ≤ X`, `B ≤ X^{2/3}`) smooth sawtooth bound** on `Finset.Ioc A B`!

Complete Proof Guide:
1. **`cofactor_upper_div_le_lower_div_below_div_span` (~20 lines)**:
   - Set `p := nthPrime n`, `H := andricaSpan n`, `U := counterexampleUpper n`, `q := p / u₁`.
   - Note `U = p + H` (`by rw [counterexampleUpper_eq]; unfold andricaSpan; omega`).
   - Since `u₁ + 1 ≤ u₂` and `u₂ ≤ p / H`, `(u₁ + 1) * H ≤ u₂ * H ≤ p` (`Nat.mul_le_mul_right` + `Nat.div_mul_le_self`), i.e., `u₁ * H + H ≤ p` (`and 1 ≤ H` from `unfold andricaSpan; omega`).
   - By `Nat.lt_mul_div_succ p (by omega : 0 < u₁)`, `p < u₁ * (q + 1)`.
   - Claim `H ≤ q`: if `q < H`, then `q + 1 ≤ H`, so `u₁ * (q + 1) ≤ u₁ * H < u₁ * H + H ≤ p`, contradicting `p < u₁ * (q + 1)` (`nlinarith`)!
   - Therefore `U = p + H < u₁ * (q + 1) + (q + 1) = (u₁ + 1) * (q + 1) ≤ u₂ * (q + 1)` (`by nlinarith` since `u₁ + 1 ≤ u₂`)!
   - By `Nat.div_lt_iff_lt_mul (by omega : 0 < u₂)`, `U / u₂ < q + 1`, so `U / u₂ ≤ q = p / u₁` (`omega`)!

2. **`cofactor_windows_pairwise_disjoint_below_div_span` (~10 lines)**:
   - `rw [Finset.disjoint_left]; intro k hk₁ hk₂; rw [Finset.mem_Ioc] at hk₁ hk₂` + `have := cofactor_upper_div_le_lower_div_below_div_span hu₁ hlt hu₂; omega`!

3. **`exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths` (~150 lines)**:
   - First prove a helper `exists_abs_sum_sawtooth_Ioc_zero_le` for `Finset.Ioc 0 M` (`with 1 ≤ X` and `(M : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ)`):
     * Split `Finset.Ioc 0 M = Finset.Ioc 0 (min M (Nat.sqrt X)) ∪ Finset.Ioc (Nat.sqrt X) M` (`disjoint union: if M ≤ Nat.sqrt X, second is empty; if Nat.sqrt X < M, min M (Nat.sqrt X) = Nat.sqrt X, Finset.Ioc_union_Ioc_eq_Ioc`!).
     * On `Finset.Ioc (Nat.sqrt X) M`: if `M ≤ Nat.sqrt X`, sum is `0`; if `Nat.sqrt X < M`, apply `exists_abs_sum_sawtooth_Ioc_sqrt_le_rpow_eleven_twenty_fourths` (`T102.3`, ALREADY imported from `SmoothTypeISubThreeQuarters`!) directly!
     * On `Finset.Ioc 0 S` where `S := min M (Nat.sqrt X)` (`so S ≤ Nat.sqrt X`, hence `(S : ℝ) ≤ Real.sqrt (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ)`):
       - Separate `d = 1` (`|Int.fract ((X : ℝ) / 1) - 1 / 2| ≤ 1 / 2 ≤ (X : ℝ) ^ (11 / 24 : ℝ)` since `1 ≤ X`!).
       - For `Finset.Ico 2 (S + 1)`: if `X < 7`, `S ≤ 2`, sum has `≤ 2` terms of `|·| ≤ 1/2`, bounded by `1 ≤ (X : ℝ) ^ (11 / 24 : ℝ)`.
       - If `7 ≤ X`: adapt `abs_sum_sawtooth_div_le` from `Andrica/HyperbolicKusminLandauDivisor.lean` (`lines 700–1065`, feeding `abs_sum_fract_sub_half_le_trig_sum` from `T92.1` + `norm_sum_e_div_dyadic_le` from `T93.1`, BOTH already public and imported!), giving `≤ 27188002 * (X : ℝ) ^ (3 / 8 : ℝ) ≤ 27188002 * (X : ℝ) ^ (11 / 24 : ℝ)` (`Real.rpow_le_rpow_of_exponent_le`, `3 / 8 ≤ 11 / 24`)!
   - Deduce general `Finset.Ioc A B`:
     * If `B ≤ A`, `Finset.Ioc A B = ∅`, sum is `0`, `positivity`.
     * If `A < B`, then `(A : ℝ) ≤ (B : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ)` and `Finset.Ioc A B = Finset.Ioc 0 B \ Finset.Ioc 0 A` (`with Finset.Ioc 0 A ⊆ Finset.Ioc 0 B`), so `∑_{Ioc A B} = ∑_{Ioc 0 B} - ∑_{Ioc 0 A}` (`Finset.sum_sdiff`), bounded by `2 * C₀ * (X : ℝ) ^ (11 / 24 : ℝ)`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T127.1 (Exact Cofactor Window Separation Below `⌊p_n / H⌋`)**:
Whenever `1 ≤ u₁ < u₂ ≤ nthPrime n / andricaSpan n`, `counterexampleUpper n / u₂ ≤ nthPrime n / u₁`. -/
theorem cofactor_upper_div_le_lower_div_below_div_span {n u₁ u₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hlt : u₁ < u₂) (hu₂ : u₂ ≤ nthPrime n / andricaSpan n) :
    counterexampleUpper n / u₂ ≤ nthPrime n / u₁ := by
  set p := nthPrime n
  set H := andricaSpan n
  set U := counterexampleUpper n
  set q := p / u₁
  have hH_pos : 1 ≤ H := by
    dsimp [H]
    unfold andricaSpan
    omega
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hu2H_le_p : u₂ * H ≤ p :=
    (Nat.mul_le_mul_right H hu₂).trans (Nat.div_mul_le_self p H)
  have hu1H_le_p : u₁ * H + H ≤ p := by
    calc u₁ * H + H = (u₁ + 1) * H := by ring
      _ ≤ u₂ * H := Nat.mul_le_mul_right H hlt
      _ ≤ p := hu2H_le_p
  have hp_lt : p < u₁ * (q + 1) := Nat.lt_mul_div_succ p (by omega : 0 < u₁)
  have hH_le_q : H ≤ q := by
    by_contra hq_lt
    push Not at hq_lt
    have hmul : u₁ * (q + 1) ≤ u₁ * H := Nat.mul_le_mul_left u₁ hq_lt
    omega
  have hU_lt : U < u₂ * (q + 1) := by
    have h1 : U < (u₁ + 1) * (q + 1) := by
      have hmul_eq : u₁ * (q + 1) + (q + 1) = (u₁ + 1) * (q + 1) := by ring
      omega
    have h2 : (u₁ + 1) * (q + 1) ≤ u₂ * (q + 1) := Nat.mul_le_mul_right (q + 1) hlt
    omega
  have hdiv_lt : U / u₂ < q + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < u₂)).mpr (by rw [mul_comm]; exact hU_lt)
  omega

/-- **T127.2 (Pairwise Disjointness of All Cofactor Windows `u ≤ ⌊p_n / H⌋`)**:
For `1 ≤ u₁ < u₂ ≤ nthPrime n / andricaSpan n`, the cofactor intervals `Ioc (p_n / u₁) (U_n / u₁)`
and `Ioc (p_n / u₂) (U_n / u₂)` are disjoint. -/
theorem cofactor_windows_pairwise_disjoint_below_div_span {n u₁ u₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hlt : u₁ < u₂) (hu₂ : u₂ ≤ nthPrime n / andricaSpan n) :
    Disjoint (Finset.Ioc (nthPrime n / u₁) (counterexampleUpper n / u₁))
      (Finset.Ioc (nthPrime n / u₂) (counterexampleUpper n / u₂)) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [Finset.mem_Ioc] at hk₁ hk₂
  have hle := cofactor_upper_div_le_lower_div_below_div_span hu₁ hlt hu₂
  omega

private lemma sqrt_pow_of_nonneg_t127 {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    Real.sqrt (a ^ k) = (Real.sqrt a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih, pow_succ]

private lemma sum_inv_sqrt_le_t127 (K : ℕ) :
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

private lemma sum_geom_inv_sqrt_two_le_t127 (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / Real.sqrt 2) ^ m ≤ 4 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hr_nonneg : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
    have hsum_eq :
        (∑ x ∈ Finset.range M, (1 / Real.sqrt 2 : ℝ) ^ (x + 1)) =
          (1 / Real.sqrt 2 : ℝ) * ∑ x ∈ Finset.range M, (1 / Real.sqrt 2 : ℝ) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ']
    rw [hsum_eq]
    have h4r : 4 * (1 / Real.sqrt 2 : ℝ) ≤ 3 := by
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [mul_one_div, div_le_iff₀ hsq2_pos]
      have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hmul : (1 / Real.sqrt 2 : ℝ) * (∑ x ∈ Finset.range M, (1 / Real.sqrt 2 : ℝ) ^ x) ≤
        (1 / Real.sqrt 2 : ℝ) * 4 := mul_le_mul_of_nonneg_left ih hr_nonneg
    linarith

private lemma sum_geom_inv_fourth_root_two_le_t127 (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ m ≤ 7 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hr_nonneg : 0 ≤ (1 / Real.sqrt (Real.sqrt 2) : ℝ) := by positivity
    have hsum_eq :
        (∑ x ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ (x + 1)) =
          (1 / Real.sqrt (Real.sqrt 2) : ℝ) *
            ∑ x ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ']
    rw [hsum_eq]
    have h7r : 7 * (1 / Real.sqrt (Real.sqrt 2) : ℝ) ≤ 6 := by
      have hpos1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hpos2 : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hpos1
      rw [mul_one_div, div_le_iff₀ hpos2]
      have hle1 : (49 : ℝ) ≤ 36 * Real.sqrt 2 := by
        have hsq : (49 : ℝ) ^ 2 ≤ (36 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hle2 : (7 : ℝ) ^ 2 ≤ (6 * Real.sqrt (Real.sqrt 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hpos1.le]
        linarith
      nlinarith
    have hmul : (1 / Real.sqrt (Real.sqrt 2) : ℝ) *
          (∑ x ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2) : ℝ) ^ x) ≤
        (1 / Real.sqrt (Real.sqrt 2) : ℝ) * 7 := mul_le_mul_of_nonneg_left ih hr_nonneg
    linarith

private lemma sum_Ico_dyadic_prefix_t127 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top) (g : ℕ → ℝ) (k : ℕ) :
    ∑ d ∈ Finset.Ico D₀ (min B_top (2 ^ k * D₀)), g d =
      ∑ m ∈ Finset.range k,
        ∑ d ∈ Finset.Ico (min B_top (2 ^ m * D₀)) (min B_top (2 ^ (m + 1) * D₀)), g d := by
  induction k with
  | zero =>
    simp [min_eq_right hDB]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : D₀ ≤ min B_top (2 ^ k * D₀) := by
      refine le_min hDB ?_
      exact Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) k)
    have h2 : min B_top (2 ^ k * D₀) ≤ min B_top (2 ^ (k + 1) * D₀) := by
      refine min_le_min_left B_top ?_
      exact Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    exact (Finset.sum_Ico_consecutive g h1 h2).symm

private lemma abs_sum_sawtooth_dyadic_block_le_t127
    (hsaw : ∀ (S : Finset ℕ) (f : ℕ → ℝ) {J : ℕ}, 2 ≤ J →
      |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
        200 * ((S.card : ℝ) / (J : ℝ)) +
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖)
    {x D B : ℕ} (hx : 7 ≤ x) (hD_pos_nat : 1 ≤ D) (hDB : D ≤ B) (hB2 : B ≤ 2 * D)
    (hx_lt_D3 : (x : ℝ) < (D : ℝ) ^ 3)
    (hD_le_2sqrt : (D : ℝ) ≤ 2 * Real.sqrt (x : ℝ)) :
    |∑ d ∈ Finset.Ico D B, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      77000 * Real.sqrt ((x : ℝ) / (D : ℝ)) +
        1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hsqrt_x_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hsqrt_D_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  set R : ℝ := (D : ℝ) * Real.sqrt (D : ℝ) / Real.sqrt (x : ℝ)
  have hR_gt_one : 1 < R := by
    dsimp [R]
    rw [one_lt_div hsqrt_x_pos]
    have hsq_eq : Real.sqrt ((D : ℝ) ^ 3) = (D : ℝ) * Real.sqrt (D : ℝ) := by
      rw [show (D : ℝ) ^ 3 = (D : ℝ) ^ 2 * (D : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hD_pos.le]
    rw [← hsq_eq]
    exact Real.sqrt_lt_sqrt hx_pos.le hx_lt_D3
  set J : ℕ := Nat.floor R + 1
  have hJ2 : 2 ≤ J := by
    have h1 : 1 ≤ Nat.floor R := Nat.le_floor hR_gt_one.le
    omega
  have hR_lt_J : R < (J : ℝ) := by
    dsimp [J]
    push_cast
    exact Nat.lt_floor_add_one R
  have hJ_le_2R : (J : ℝ) ≤ 2 * R := by
    dsimp [J]
    have hfl : (Nat.floor R : ℝ) ≤ R := Nat.floor_le (by positivity)
    push_cast
    linarith
  have hsaw_bd := hsaw (Finset.Ico D B) (fun d ↦ (x : ℝ) / (d : ℝ)) hJ2
  have hterm1 : 200 * (((Finset.Ico D B).card : ℝ) / (J : ℝ)) ≤
      200 * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
    have hcard_le : ((Finset.Ico D B).card : ℝ) ≤ (D : ℝ) := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : B - D ≤ D)
    have hD_div_J : (D : ℝ) / (J : ℝ) ≤ Real.sqrt ((x : ℝ) / (D : ℝ)) := by
      calc (D : ℝ) / (J : ℝ)
          ≤ (D : ℝ) / R := div_le_div_of_nonneg_left hD_pos.le (by linarith) hR_lt_J.le
        _ = Real.sqrt (x : ℝ) / Real.sqrt (D : ℝ) := by
            dsimp [R]
            field_simp [hD_pos.ne', hsqrt_D_pos.ne', hsqrt_x_pos.ne']
        _ = Real.sqrt ((x : ℝ) / (D : ℝ)) := (Real.sqrt_div hx_pos.le (D : ℝ)).symm
    have hdiv_le : ((Finset.Ico D B).card : ℝ) / (J : ℝ) ≤ (D : ℝ) / (J : ℝ) :=
      div_le_div_of_nonneg_right hcard_le (by positivity)
    linarith
  have hy_base : (D : ℝ) ^ 2 / 4 ≤ (x : ℝ) := by
    have hsq : (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (x : ℝ)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    rw [mul_pow, Real.sq_sqrt hx_pos.le] at hsq
    linarith
  have hsum_h_bd :
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))‖ ≤
          64 * Real.sqrt ((x : ℝ) / (D : ℝ)) +
            1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
    have hterm_h : ∀ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))‖ ≤
          16 * ((x : ℝ) / (D : ℝ) ^ 2) +
            400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hy_h : (D : ℝ) ^ 2 / 4 ≤ (h : ℝ) * (x : ℝ) := by
        calc (D : ℝ) ^ 2 / 4 ≤ (x : ℝ) := hy_base
          _ = 1 * (x : ℝ) := (one_mul _).symm
          _ ≤ (h : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_right h1_le_h hx_pos.le
      have hcongr :
          (∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))) =
            ∑ d ∈ Finset.Ico D B, Andrica.Vendor.e (((h : ℝ) * (x : ℝ)) / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring_nf
      rw [hcongr]
      have hdy := norm_sum_e_div_dyadic_le hD_pos_nat hDB hB2 hy_h
      have hmul := mul_le_mul_of_nonneg_left hdy (by positivity : 0 ≤ 1 / (h : ℝ))
      have hrhs_eq :
          (1 / (h : ℝ)) * (16 * (((h : ℝ) * (x : ℝ)) / (D : ℝ) ^ 2) +
              400 * Real.sqrt (((h : ℝ) * (x : ℝ)) / (D : ℝ))) =
            16 * ((x : ℝ) / (D : ℝ) ^ 2) +
              400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
        have hsqrt_split : Real.sqrt (((h : ℝ) * (x : ℝ)) / (D : ℝ)) =
            Real.sqrt (h : ℝ) * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
          rw [mul_div_assoc, Real.sqrt_mul hh_pos.le]
        rw [hsqrt_split]
        have hsqrt_h_sq : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) :=
          Real.mul_self_sqrt hh_pos.le
        have hsqrt_h_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
        field_simp [hh_pos.ne', hD_pos.ne', hsqrt_h_pos.ne']
        calc Real.sqrt (h : ℝ) * ((h : ℝ) * 16 * (x : ℝ) +
                (D : ℝ) ^ 2 * 400 * Real.sqrt (h : ℝ) * Real.sqrt ((x : ℝ) / (D : ℝ)))
            = (h : ℝ) * (16 * (x : ℝ) * Real.sqrt (h : ℝ)) +
                (D : ℝ) ^ 2 * 400 * (Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ)) *
                  Real.sqrt ((x : ℝ) / (D : ℝ)) := by ring
          _ = (h : ℝ) * (16 * (x : ℝ) * Real.sqrt (h : ℝ) +
                (D : ℝ) ^ 2 * 400 * Real.sqrt ((x : ℝ) / (D : ℝ))) := by
              rw [hsqrt_h_sq]; ring
      linarith [hmul, hrhs_eq]
    have hsum1 :
        ∑ _h ∈ Finset.Icc 1 (2 * J), (16 * ((x : ℝ) / (D : ℝ) ^ 2)) ≤
          64 * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard_eq : 2 * J + 1 - 1 = 2 * J := by omega
      rw [hcard_eq, Nat.cast_mul, Nat.cast_ofNat]
      calc (2 * (J : ℝ)) * (16 * ((x : ℝ) / (D : ℝ) ^ 2))
          ≤ (2 * (2 * R)) * (16 * ((x : ℝ) / (D : ℝ) ^ 2)) := by
            gcongr
        _ = 64 * Real.sqrt ((x : ℝ) / (D : ℝ)) := by
            dsimp [R]
            rw [Real.sqrt_div hx_pos.le (D : ℝ)]
            field_simp [hD_pos.ne', hsqrt_D_pos.ne', hsqrt_x_pos.ne']
            rw [Real.sq_sqrt hD_pos.le, Real.sq_sqrt hx_pos.le]
            ring
    have hsum2 :
        ∑ h ∈ Finset.Icc 1 (2 * J),
            (400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ))) ≤
          1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
      rw [← Finset.mul_sum]
      have hinv_bd : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ)) ≤
          4 * Real.sqrt R := by
        have h1 := sum_inv_sqrt_le_t127 (2 * J)
        have h2 : Real.sqrt ((2 * J : ℕ) : ℝ) ≤ Real.sqrt (4 * R) := by
          refine Real.sqrt_le_sqrt ?_
          push_cast
          linarith
        have h4R : Real.sqrt (4 * R) = 2 * Real.sqrt R := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        linarith
      have hmul_bd :
          400 * Real.sqrt ((x : ℝ) / (D : ℝ)) *
              ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ)) ≤
            400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (4 * Real.sqrt R) :=
        mul_le_mul_of_nonneg_left hinv_bd (by positivity)
      have hprod_eq :
          400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (4 * Real.sqrt R) =
            1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
        have hinner : Real.sqrt ((x : ℝ) / (D : ℝ)) * Real.sqrt R =
            Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity : 0 ≤ (x : ℝ) / (D : ℝ))]
          have harg : ((x : ℝ) / (D : ℝ)) * R = Real.sqrt (x : ℝ) * Real.sqrt (D : ℝ) := by
            dsimp [R]
            have hx_sq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
              Real.mul_self_sqrt hx_pos.le
            field_simp [hD_pos.ne', hsqrt_x_pos.ne']
            nlinarith [hx_sq]
          rw [harg, Real.sqrt_mul (Real.sqrt_nonneg _)]
        calc 400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (4 * Real.sqrt R)
            = 1600 * (Real.sqrt ((x : ℝ) / (D : ℝ)) * Real.sqrt R) := by ring
          _ = 1600 * (Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ))) := by
              rw [hinner]
          _ = 1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) := by ring
      linarith
    calc ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ Finset.Ico D B, Andrica.Vendor.e ((h : ℝ) * ((x : ℝ) / (d : ℝ)))‖
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
            (16 * ((x : ℝ) / (D : ℝ) ^ 2) +
              400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ))) :=
          Finset.sum_le_sum hterm_h
      _ = (∑ _h ∈ Finset.Icc 1 (2 * J), 16 * ((x : ℝ) / (D : ℝ) ^ 2)) +
            ∑ h ∈ Finset.Icc 1 (2 * J),
              400 * Real.sqrt ((x : ℝ) / (D : ℝ)) * (1 / Real.sqrt (h : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ 64 * Real.sqrt ((x : ℝ) / (D : ℝ)) +
            1600 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) :=
          add_le_add hsum1 hsum2
  linarith

private lemma abs_sum_sawtooth_div_le_t127
    (hsaw : ∀ (S : Finset ℕ) (f : ℕ → ℝ) {J : ℕ}, 2 ≤ J →
      |∑ d ∈ S, (Int.fract (f d) - 1 / 2)| ≤
        200 * ((S.card : ℝ) / (J : ℝ)) +
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S, Andrica.Vendor.e ((h : ℝ) * f d)‖)
    {x S_max : ℕ} (hx : 7 ≤ x) (hS : (S_max : ℝ) ≤ 2 * Real.sqrt (x : ℝ)) :
    |∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      27188002 * (x : ℝ) ^ (3 / 8 : ℝ) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  set D₀ : ℕ := Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ)) + 1
  have hx13_ge1 : 1 ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
  have hD₀_ge2 : 2 ≤ D₀ := by
    have h1 : 1 ≤ Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ)) := Nat.le_floor hx13_ge1
    omega
  have hx13_lt_D₀ : (x : ℝ) ^ (1 / 3 : ℝ) < (D₀ : ℝ) := by
    dsimp [D₀]
    push_cast
    exact Nat.lt_floor_add_one _
  have hD₀_le_2x13 : (D₀ : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [D₀]
    have hfl : (Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (by positivity)
    push_cast
    linarith
  have hx13_le_x38 : (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
  have hsmall_bd : ∀ B_s : ℕ, B_s ≤ D₀ →
      |∑ d ∈ Finset.Ico 2 B_s, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        2 * (x : ℝ) ^ (3 / 8 : ℝ) := by
    intro B_s hBs
    have hterm_bd : ∀ d ∈ Finset.Ico 2 B_s, |Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2| ≤ 1 / 2 := by
      intro d _
      have h0 : 0 ≤ Int.fract ((x : ℝ) / (d : ℝ)) := Int.fract_nonneg _
      have h1 : Int.fract ((x : ℝ) / (d : ℝ)) < 1 := Int.fract_lt_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |∑ d ∈ Finset.Ico 2 B_s, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)|
        ≤ ∑ d ∈ Finset.Ico 2 B_s, |Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Ico 2 B_s, (1 / 2 : ℝ) := Finset.sum_le_sum hterm_bd
      _ = ((Finset.Ico 2 B_s).card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((B_s - 2 : ℕ) : ℝ) * (1 / 2) := by rw [Nat.card_Ico]
      _ ≤ (D₀ : ℝ) := by
          have h1 : ((B_s - 2 : ℕ) : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (by omega : B_s - 2 ≤ D₀)
          have h2 : 0 ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀
          linarith
      _ ≤ 2 * (x : ℝ) ^ (1 / 3 : ℝ) := hD₀_le_2x13
      _ ≤ 2 * (x : ℝ) ^ (3 / 8 : ℝ) := by linarith
  by_cases hS_lt_D₀ : S_max + 1 ≤ D₀
  · exact (hsmall_bd (S_max + 1) hS_lt_D₀).trans (by
      have : 0 ≤ (x : ℝ) ^ (3 / 8 : ℝ) := by positivity
      linarith)
  · have hD₀_le_S : D₀ ≤ S_max := by omega
    have hsplit :
        ∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2) =
          (∑ d ∈ Finset.Ico 2 D₀, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)) +
            ∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2) :=
      (Finset.sum_Ico_consecutive _ hD₀_ge2 (by omega : D₀ ≤ S_max + 1)).symm
    set q : ℕ := S_max / D₀
    have hq_pos : 1 ≤ q := Nat.div_pos hD₀_le_S (by omega)
    set k : ℕ := Nat.log 2 q
    set M : ℕ := k + 1
    have h2k_le_q : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have hq_lt_2M : q < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) q
    have h2kD₀_le_S : 2 ^ k * D₀ ≤ S_max := by
      calc 2 ^ k * D₀ ≤ q * D₀ := Nat.mul_le_mul_right D₀ h2k_le_q
        _ ≤ S_max := Nat.div_mul_le_self S_max D₀
    have hS1_le_2MD₀ : S_max + 1 ≤ 2 ^ M * D₀ := by
      have h1 : S_max < (q + 1) * D₀ := by
        have hdm := Nat.div_add_mod S_max D₀
        have hmod := Nat.mod_lt S_max (by omega : 0 < D₀)
        rw [show S_max / D₀ = q from rfl] at hdm
        nlinarith
      have h2 : (q + 1) * D₀ ≤ 2 ^ M * D₀ := Nat.mul_le_mul_right D₀ hq_lt_2M
      omega
    have hdyadic := sum_Ico_dyadic_prefix_t127 D₀ (S_max + 1) (by omega)
      (fun d ↦ Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2) M
    rw [min_eq_left hS1_le_2MD₀] at hdyadic
    have hblock_bd : ∀ m ∈ Finset.range M,
        |∑ d ∈ Finset.Ico (min (S_max + 1) (2 ^ m * D₀))
              (min (S_max + 1) (2 ^ (m + 1) * D₀)),
            (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
          77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ)) * (1 / Real.sqrt 2) ^ m +
            1920000 * Real.sqrt (Real.sqrt (x : ℝ)) *
              Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hm_le_k : m ≤ k := by omega
      have hDm_le_S : 2 ^ m * D₀ ≤ S_max := by
        calc 2 ^ m * D₀ ≤ 2 ^ k * D₀ :=
              Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) hm_le_k)
          _ ≤ S_max := h2kD₀_le_S
      rw [min_eq_right (by omega : 2 ^ m * D₀ ≤ S_max + 1)]
      set D := 2 ^ m * D₀
      set B := min (S_max + 1) (2 ^ (m + 1) * D₀)
      have hD1 : 1 ≤ D := by
        dsimp [D]
        exact Nat.succ_le_of_lt (mul_pos (pow_pos (by norm_num) m) (by omega))
      have hDB : D ≤ B := by
        refine le_min (by omega) ?_
        exact Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
      have hB2 : B ≤ 2 * D := by
        refine (min_le_right _ _).trans_eq ?_
        dsimp [D]
        ring
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hD₀_le_D : (D₀ : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) m) : D₀ ≤ D)
      have hx_lt_D3 : (x : ℝ) < (D : ℝ) ^ 3 := by
        have h1 : (x : ℝ) = ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          norm_num
        rw [h1]
        have hlt_D : (x : ℝ) ^ (1 / 3 : ℝ) < (D : ℝ) := lt_of_lt_of_le hx13_lt_D₀ hD₀_le_D
        exact pow_lt_pow_left₀ hlt_D (by positivity) (by norm_num)
      have hD_le_2sqrt : (D : ℝ) ≤ 2 * Real.sqrt (x : ℝ) :=
        (Nat.cast_le.mpr hDm_le_S).trans hS
      have hblk := abs_sum_sawtooth_dyadic_block_le_t127 hsaw hx hD1 hDB hB2 hx_lt_D3 hD_le_2sqrt
      have hsqrt_xD : Real.sqrt ((x : ℝ) / (D : ℝ)) =
          Real.sqrt ((x : ℝ) / (D₀ : ℝ)) * (1 / Real.sqrt 2) ^ m := by
        have hD_eq : (D : ℝ) = (2 : ℝ) ^ m * (D₀ : ℝ) := by dsimp [D]; push_cast; ring
        rw [hD_eq, mul_comm ((2 : ℝ) ^ m) (D₀ : ℝ), div_mul_eq_div_div,
          Real.sqrt_div (by positivity), sqrt_pow_of_nonneg_t127 (by norm_num) m,
          div_eq_mul_inv, one_div, ← inv_pow]
      have hD_rel : (D : ℝ) * (2 : ℝ) ^ (k - m) ≤ (S_max : ℝ) := by
        have hk_eq : k = m + (k - m) := (Nat.add_sub_cancel' hm_le_k).symm
        have hnat : D * 2 ^ (k - m) ≤ S_max := by
          calc D * 2 ^ (k - m) = 2 ^ m * D₀ * 2 ^ (k - m) := rfl
            _ = (2 ^ m * 2 ^ (k - m)) * D₀ := by ring
            _ = 2 ^ k * D₀ := by rw [← pow_add, ← hk_eq]
            _ ≤ S_max := h2kD₀_le_S
        exact_mod_cast hnat
      have hsqrt4_D : Real.sqrt (Real.sqrt (D : ℝ)) ≤
          Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m) := by
        have h1 : Real.sqrt (D : ℝ) * (Real.sqrt 2) ^ (k - m) ≤ Real.sqrt (S_max : ℝ) := by
          rw [← sqrt_pow_of_nonneg_t127 (by norm_num) (k - m), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by simpa [Nat.cast_pow] using hD_rel)
        have h2 : Real.sqrt (Real.sqrt (D : ℝ)) * (Real.sqrt (Real.sqrt 2)) ^ (k - m) ≤
            Real.sqrt (Real.sqrt (S_max : ℝ)) := by
          rw [← sqrt_pow_of_nonneg_t127 (Real.sqrt_nonneg _) (k - m),
            ← Real.sqrt_mul (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt h1
        have hpow_pos : 0 < (Real.sqrt (Real.sqrt 2)) ^ (k - m) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
        exact h2
      rw [hsqrt_xD] at hblk
      have hmul2 : 1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (D : ℝ)) ≤
          1920000 * Real.sqrt (Real.sqrt (x : ℝ)) *
            (Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) :=
        mul_le_mul_of_nonneg_left hsqrt4_D (by positivity)
      linarith
    have hsqrt_xD₀_le : Real.sqrt ((x : ℝ) / (D₀ : ℝ)) ≤ (x : ℝ) ^ (3 / 8 : ℝ) := by
      have hdiv_le : (x : ℝ) / (D₀ : ℝ) ≤ (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_left hx_pos.le (by positivity) hx13_lt_D₀.le
      have hpow_eq : (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) = (x : ℝ) ^ (2 / 3 : ℝ) := by
        calc (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ)
            = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (-(1 / 3 : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
          _ = (x : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add hx_pos]
              norm_num
      have hsqrt_le : Real.sqrt ((x : ℝ) / (D₀ : ℝ)) ≤ Real.sqrt ((x : ℝ) ^ (2 / 3 : ℝ)) :=
        Real.sqrt_le_sqrt (hdiv_le.trans_eq hpow_eq)
      have hsqrt_eq : Real.sqrt ((x : ℝ) ^ (2 / 3 : ℝ)) = (x : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
        norm_num
      exact hsqrt_le.trans (hsqrt_eq.le.trans hx13_le_x38)
    have hSmax_root4 : Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ)) ≤
        2 * (x : ℝ) ^ (3 / 8 : ℝ) := by
      have hS_le : Real.sqrt (Real.sqrt (S_max : ℝ)) ≤
          Real.sqrt (Real.sqrt (2 : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ))) := by
        rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hS)
      have hsqrt4_2 : Real.sqrt (Real.sqrt (2 : ℝ)) ≤ 2 := by
        have h1 : Real.sqrt (2 : ℝ) ≤ 2 := by
          have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : Real.sqrt (Real.sqrt (2 : ℝ)) ≤ Real.sqrt (2 : ℝ) :=
          Real.sqrt_le_sqrt h1
        linarith
      have hx_38 : Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ))) =
          (x : ℝ) ^ (3 / 8 : ℝ) := by
        simp_rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
        rw [← Real.rpow_add hx_pos]
        norm_num
      calc Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ))
          ≤ Real.sqrt (Real.sqrt (x : ℝ)) *
              (Real.sqrt (Real.sqrt (2 : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ)))) :=
            mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ ≤ Real.sqrt (Real.sqrt (x : ℝ)) * (2 * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ)))) := by
            gcongr
        _ = 2 * (Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ)))) := by
            ring
        _ = 2 * (x : ℝ) ^ (3 / 8 : ℝ) := by rw [hx_38]
    have hsum_refl :
        (∑ m ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) =
          ∑ j ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ j := by
      refine Finset.sum_nbij' (fun m ↦ k - m) (fun j ↦ k - j) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro m hm; rw [Finset.mem_range] at hm; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro _ _; rfl
    have hdyadic_abs :
        |∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| ≤
          27188000 * (x : ℝ) ^ (3 / 8 : ℝ) := by
      calc |∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)|
          = |∑ m ∈ Finset.range M,
              ∑ d ∈ Finset.Ico (min (S_max + 1) (2 ^ m * D₀))
                    (min (S_max + 1) (2 ^ (m + 1) * D₀)),
                  (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| := by rw [hdyadic]
        _ ≤ ∑ m ∈ Finset.range M,
              |∑ d ∈ Finset.Ico (min (S_max + 1) (2 ^ m * D₀))
                    (min (S_max + 1) (2 ^ (m + 1) * D₀)),
                  (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range M,
              (77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ)) * (1 / Real.sqrt 2) ^ m +
                1920000 * Real.sqrt (Real.sqrt (x : ℝ)) *
                  Real.sqrt (Real.sqrt (S_max : ℝ)) * (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) :=
            Finset.sum_le_sum hblock_bd
        _ = (77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ))) *
                (∑ m ∈ Finset.range M, (1 / Real.sqrt 2) ^ m) +
              (1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ))) *
                (∑ m ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ (k - m)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (77000 * (x : ℝ) ^ (3 / 8 : ℝ)) * 4 +
              (1920000 * (2 * (x : ℝ) ^ (3 / 8 : ℝ))) * 7 := by
            rw [hsum_refl]
            have hg1 := sum_geom_inv_sqrt_two_le_t127 M
            have hg2 := sum_geom_inv_fourth_root_two_le_t127 M
            have hA : 77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ)) ≤ 77000 * (x : ℝ) ^ (3 / 8 : ℝ) :=
              by linarith
            have hB : 1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ)) ≤
                1920000 * (2 * (x : ℝ) ^ (3 / 8 : ℝ)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hSmax_root4 (by norm_num)
            have htermA : (77000 * Real.sqrt ((x : ℝ) / (D₀ : ℝ))) *
                  (∑ m ∈ Finset.range M, (1 / Real.sqrt 2) ^ m) ≤
                (77000 * (x : ℝ) ^ (3 / 8 : ℝ)) * 4 :=
              mul_le_mul hA hg1 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            have htermB : (1920000 * Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (S_max : ℝ))) *
                  (∑ j ∈ Finset.range M, (1 / Real.sqrt (Real.sqrt 2)) ^ j) ≤
                (1920000 * (2 * (x : ℝ) ^ (3 / 8 : ℝ))) * 7 :=
              mul_le_mul hB hg2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            linarith
        _ = 27188000 * (x : ℝ) ^ (3 / 8 : ℝ) := by ring
    have hsmall := hsmall_bd D₀ le_rfl
    calc |∑ d ∈ Finset.Ico 2 (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)|
        = |(∑ d ∈ Finset.Ico 2 D₀, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)) +
            ∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| := by
          rw [hsplit]
      _ ≤ |∑ d ∈ Finset.Ico 2 D₀, (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| +
            |∑ d ∈ Finset.Ico D₀ (S_max + 1), (Int.fract ((x : ℝ) / (d : ℝ)) - 1 / 2)| :=
          abs_add_le _ _
      _ ≤ 2 * (x : ℝ) ^ (3 / 8 : ℝ) + 27188000 * (x : ℝ) ^ (3 / 8 : ℝ) :=
          add_le_add hsmall hdyadic_abs
      _ = 27188002 * (x : ℝ) ^ (3 / 8 : ℝ) := by ring

private lemma abs_sum_sawtooth_Ioc_zero_sqrt_le_t127 {X S : ℕ} (hX : 1 ≤ X)
    (hS : S ≤ Nat.sqrt X) :
    |∑ d ∈ Finset.Ioc 0 S, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
      27188003 * (X : ℝ) ^ (11 / 24 : ℝ) := by
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX11_ge1 : 1 ≤ (X : ℝ) ^ (11 / 24 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Finset.Ioc_eq_empty_of_le (le_refl 0), Finset.sum_empty, abs_zero]
    positivity
  · have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS0
    by_cases hX7 : X < 7
    · have hS_le2 : S ≤ 2 := by
        have hsqrt_lt : Nat.sqrt X < 3 := Nat.sqrt_lt'.mpr (by omega)
        omega
      have hterm_bd : ∀ d ∈ Finset.Ioc 0 S, |Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2| ≤ 1 / 2 := by
        intro d _
        have h0 : 0 ≤ Int.fract ((X : ℝ) / (d : ℝ)) := Int.fract_nonneg _
        have h1 : Int.fract ((X : ℝ) / (d : ℝ)) < 1 := Int.fract_lt_one _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |∑ d ∈ Finset.Ioc 0 S, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
          ≤ ∑ d ∈ Finset.Ioc 0 S, |Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Ioc 0 S, (1 / 2 : ℝ) := Finset.sum_le_sum hterm_bd
        _ = ((Finset.Ioc 0 S).card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (S : ℝ) * (1 / 2) := by rw [Nat.card_Ioc, Nat.sub_zero]
        _ ≤ 1 := by
            have h1 : (S : ℝ) ≤ 2 := by exact_mod_cast hS_le2
            linarith
        _ ≤ 27188003 * (X : ℝ) ^ (11 / 24 : ℝ) := by linarith
    · have hX7' : 7 ≤ X := by omega
      have hIoc_eq : Finset.Ioc 0 S = insert 1 (Finset.Ico 2 (S + 1)) := by
        ext d
        rw [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Ico]
        omega
      have h1_not_mem : (1 : ℕ) ∉ Finset.Ico 2 (S + 1) := by
        rw [Finset.mem_Ico]
        omega
      rw [hIoc_eq, Finset.sum_insert h1_not_mem]
      have hterm1 : |Int.fract ((X : ℝ) / ((1 : ℕ) : ℝ)) - 1 / 2| ≤ 1 / 2 := by
        have h0 : 0 ≤ Int.fract ((X : ℝ) / ((1 : ℕ) : ℝ)) := Int.fract_nonneg _
        have h1 : Int.fract ((X : ℝ) / ((1 : ℕ) : ℝ)) < 1 := Int.fract_lt_one _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hS_le_2sqrt : (S : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
        have hsq : (S : ℝ) ^ 2 ≤ (X : ℝ) := by
          have hnat : S ^ 2 ≤ X := (Nat.pow_le_pow_left hS 2).trans (Nat.sqrt_le' X)
          exact_mod_cast hnat
        have h1 : (S : ℝ) ≤ Real.sqrt (X : ℝ) := Real.le_sqrt_of_sq_le hsq
        have h2 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
        linarith
      have htail := abs_sum_sawtooth_div_le_t127
        (fun S' f' {_} hJ ↦ abs_sum_fract_sub_half_le_trig_sum S' f' hJ) hX7' hS_le_2sqrt
      have h38_le : (X : ℝ) ^ (3 / 8 : ℝ) ≤ (X : ℝ) ^ (11 / 24 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      calc |Int.fract ((X : ℝ) / ((1 : ℕ) : ℝ)) - 1 / 2 +
              ∑ d ∈ Finset.Ico 2 (S + 1), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
          ≤ |Int.fract ((X : ℝ) / ((1 : ℕ) : ℝ)) - 1 / 2| +
              |∑ d ∈ Finset.Ico 2 (S + 1), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| :=
            abs_add_le _ _
        _ ≤ 1 / 2 + 27188002 * (X : ℝ) ^ (3 / 8 : ℝ) := add_le_add hterm1 htail
        _ ≤ 1 * (X : ℝ) ^ (11 / 24 : ℝ) + 27188002 * (X : ℝ) ^ (11 / 24 : ℝ) := by
            linarith
        _ = 27188003 * (X : ℝ) ^ (11 / 24 : ℝ) := by ring

/-- **T127.3 (Unified All-Scale `O(X^{11/24})` Smooth Sawtooth Discrepancy Up To `X^{2/3}`)**:
Combines `T93` (`≤ √X`) and `T102` (`(√X, X^{2/3}]`) to bound `|∑_{d ∈ Ioc A B} (fract(X/d) - 1/2)| ≤ C * X^{11/24}`
uniformly across **all** `A, B : ℕ` with `(B : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem exists_abs_sum_sawtooth_Ioc_all_le_rpow_eleven_twenty_fourths :
    ∃ C : ℝ, 0 < C ∧ ∀ X A B : ℕ, 1 ≤ X →
      (B : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) →
      |∑ d ∈ Finset.Ioc A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        C * (X : ℝ) ^ (11 / 24 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_sum_sawtooth_Ioc_sqrt_le_rpow_eleven_twenty_fourths
  set C₀ : ℝ := C₁ + 27188003
  have hC₀_pos : 0 < C₀ := by linarith
  have hzero : ∀ X M : ℕ, 1 ≤ X → (M : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) →
      |∑ d ∈ Finset.Ioc 0 M, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| ≤
        C₀ * (X : ℝ) ^ (11 / 24 : ℝ) := by
    intro X M hX hM
    have hX11_nonneg : 0 ≤ (X : ℝ) ^ (11 / 24 : ℝ) := by positivity
    by_cases hM_le : M ≤ Nat.sqrt X
    · have h1 := abs_sum_sawtooth_Ioc_zero_sqrt_le_t127 hX hM_le
      have h2 : 27188003 * (X : ℝ) ^ (11 / 24 : ℝ) ≤ C₀ * (X : ℝ) ^ (11 / 24 : ℝ) := by
        dsimp [C₀]
        nlinarith
      exact h1.trans h2
    · have hsqrt_lt : Nat.sqrt X < M := Nat.lt_of_not_le hM_le
      have hunion : Finset.Ioc 0 M = Finset.Ioc 0 (Nat.sqrt X) ∪ Finset.Ioc (Nat.sqrt X) M := by
        ext d
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Ioc 0 (Nat.sqrt X)) (Finset.Ioc (Nat.sqrt X) M) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_Ioc] at hd1 hd2
        omega
      rw [hunion, Finset.sum_union hdisj]
      have h1 := abs_sum_sawtooth_Ioc_zero_sqrt_le_t127 hX (le_refl (Nat.sqrt X))
      have h2 := hC₁ X M hX hM
      calc |∑ d ∈ Finset.Ioc 0 (Nat.sqrt X), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) +
              ∑ d ∈ Finset.Ioc (Nat.sqrt X) M, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
          ≤ |∑ d ∈ Finset.Ioc 0 (Nat.sqrt X), (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| +
              |∑ d ∈ Finset.Ioc (Nat.sqrt X) M, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| :=
            abs_add_le _ _
        _ ≤ 27188003 * (X : ℝ) ^ (11 / 24 : ℝ) + C₁ * (X : ℝ) ^ (11 / 24 : ℝ) :=
            add_le_add h1 h2
        _ = C₀ * (X : ℝ) ^ (11 / 24 : ℝ) := by dsimp [C₀]; ring
  refine ⟨2 * C₀, by linarith, fun X A B hX hB ↦ ?_⟩
  by_cases hBA : B ≤ A
  · rw [Finset.Ioc_eq_empty_of_le hBA, Finset.sum_empty, abs_zero]
    positivity
  · have hAB : A < B := Nat.lt_of_not_le hBA
    have hA : (A : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) :=
      (by exact_mod_cast hAB.le : (A : ℝ) ≤ (B : ℝ)).trans hB
    have hunion : Finset.Ioc 0 B = Finset.Ioc 0 A ∪ Finset.Ioc A B := by
      ext d
      rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Ioc 0 A) (Finset.Ioc A B) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_Ioc] at hd1 hd2
      omega
    have hsum_eq :
        ∑ d ∈ Finset.Ioc A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) =
          (∑ d ∈ Finset.Ioc 0 B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)) -
            ∑ d ∈ Finset.Ioc 0 A, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) := by
      have hadd :
          ∑ d ∈ Finset.Ioc 0 B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) =
            (∑ d ∈ Finset.Ioc 0 A, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)) +
              ∑ d ∈ Finset.Ioc A B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2) := by
        rw [hunion, Finset.sum_union hdisj]
      linarith
    rw [hsum_eq]
    calc |(∑ d ∈ Finset.Ioc 0 B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)) -
            ∑ d ∈ Finset.Ioc 0 A, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)|
        ≤ |∑ d ∈ Finset.Ioc 0 B, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| +
            |∑ d ∈ Finset.Ioc 0 A, (Int.fract ((X : ℝ) / (d : ℝ)) - 1 / 2)| :=
          abs_sub _ _
      _ ≤ C₀ * (X : ℝ) ^ (11 / 24 : ℝ) + C₀ * (X : ℝ) ^ (11 / 24 : ℝ) :=
          add_le_add (hzero X B hX hB) (hzero X A hX hA)
      _ = (2 * C₀) * (X : ℝ) ^ (11 / 24 : ℝ) := by ring

end Andrica
