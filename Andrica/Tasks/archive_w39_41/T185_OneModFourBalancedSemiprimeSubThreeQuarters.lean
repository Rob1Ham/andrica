import Andrica.OddSelbergWeightsAndModFourDivisibility
import Andrica.OptimalSeventeenThirtiethsWeylGateway
import Andrica.SuperPolylogWidthBalancedSemiprimeGateway
import Andrica.OneModFourAnnulusSemiprimeGateway
import Andrica.PrimesInAP

/-!
# Task `T185` — Explicit Sub-`1` (`< 3 / 4`) Upper Bound on `(1, 1 mod 4)` Balanced Semiprimes & Parameter-Free `Gateway 3Y''`

Isolated Neon proof task (`Andrica/Tasks/T185_OneModFourBalancedSemiprimeSubThreeQuarters.lean`).
Read `Andrica/OddSelbergWeightsAndModFourDivisibility.lean` (`T181.1`–`T181.3`: `selbergOddWeight`, `card_Ioc_mod_four_eq_one_dvd_eq`),
`Andrica/UnconditionalChiFourSawtoothAndSplitGateways.lean` (`T172`, single-band sawtooth + Vaughan + Type-I/Type-II template),
`Andrica/OptimalSeventeenThirtiethsWeylGateway.lean` (`T180.1`: `card_divisors_le_const_mul_rpow_of_pos`),
`Andrica/SuperPolylogWidthBalancedSemiprimeGateway.lean` (`T141.2`: `exists_polylog_collar_semiprime_card_le`),
`Andrica/OneModFourAnnulusSemiprimeGateway.lean` (`T161.3`: `andricaAt_of_one_mod_four_sifted_card_gt_semiprimes`), and
`Andrica/PrimesInAP.lean` (`lines 111–138` for `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`) first!

Gate-0 verified with **`0` violations** (`C_upper = 0.740807 < 3 / 4 = 0.75 < 1` at `M = 12` slices, `b_max + v_exp = 0.2604 < 2 / 5`)
in `research/scratch/wave39_gate0_and_endgame_synthesis.py`:
Breaks Wave 29's `1.0053 > 1` rational sieve wall and upgrades `T164.4`'s `O(H / log p_n)` (`C ≈ 230,400`) to an
**explicit `< 3 / 4 < 1` upper bound** (`≤ (3 / 4) * H / Real.log p_n`) on `(1, 1 mod 4)` balanced semiprime pairs,
eliminating the semiprime count completely from `Endgame Gateway 3Y`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-! ### Part 0: Shared Elementary & Abel-Summation Utilities -/

private lemma one_add_log_le_rpow_1000000_t185 {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 1000000 * x ^ (1 / 1000000 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ (1 / 1000000 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hlog : Real.log x = 1000000 * Real.log (x ^ (1 / 1000000 : ℝ)) := by
    rw [Real.log_rpow hx_pos]; ring
  have hlog_le : Real.log (x ^ (1 / 1000000 : ℝ)) ≤ x ^ (1 / 1000000 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  linarith

private lemma sum_vonMangoldt_Icc_two_le_t185 (S : ℕ) :
    ∑ k ∈ Finset.Icc 2 S, ArithmeticFunction.vonMangoldt k ≤ 6 * (S : ℝ) := by
  have hpsi_eq : ∑ k ∈ Finset.Icc 2 S, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (S : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rcases eq_or_ne S 0 with rfl | hS
    · simp
    · have hIoc : Finset.Ioc 0 S = insert 1 (Finset.Icc 2 S) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega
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

private lemma sum_inv_Icc_one_le_t185 {N : ℕ} (hN : 1 ≤ N) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ≤ 3 + Real.log (N : ℝ) := by
  have h1 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (by norm_num : 1 ≤ 1)
  have hγ : Real.eulerMascheroniConstant ≤ 2 := by
    have h1' : |(1 : ℝ) - Real.log (1 : ℝ) - Real.eulerMascheroniConstant| ≤ 1 := by simpa using h1
    rw [Real.log_one] at h1'
    linarith [(abs_le.mp h1').1]
  have hN_bound := (abs_le.mp (abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hN)).2
  have hinv_le : 1 / (N : ℝ) ≤ 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_le_self (by norm_num) hN1
  linarith

private lemma sum_inv_sqrt_le_t185 (K : ℕ) :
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
      push_cast; ring
    have hstep : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb_pos]
      have h1 : (b + a) * (b - a) = 1 := by linear_combination hsq_diff
      have h2 : (b + a) * (b - a) ≤ (2 * b) * (b - a) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hab)
      linarith
    linarith

private lemma nat_log_two_le_two_mul_log_t185 {B : ℕ} (hB : 1 ≤ B) :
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

private lemma sum_Ico_dyadic_prefix_complex_t185 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top)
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

private lemma sum_Ico_pure_dyadic_complex_t185 (A₀ L : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.Ico A₀ (2 ^ L * A₀), f x =
      ∑ j ∈ Finset.range L, ∑ x ∈ Finset.Ico (2 ^ j * A₀) (2 ^ (j + 1) * A₀), f x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : A₀ ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) L)
    have h2 : 2 ^ L * A₀ ≤ 2 ^ (L + 1) * A₀ := by rw [pow_succ', mul_assoc]; omega
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

private lemma sum_Ico_pure_dyadic_real_t185 (A₀ L : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.Ico A₀ (2 ^ L * A₀), f x =
      ∑ j ∈ Finset.range L, ∑ x ∈ Finset.Ico (2 ^ j * A₀) (2 ^ (j + 1) * A₀), f x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : A₀ ≤ 2 ^ L * A₀ := Nat.le_mul_of_pos_left A₀ (pow_pos (by norm_num) L)
    have h2 : 2 ^ L * A₀ ≤ 2 ^ (L + 1) * A₀ := by rw [pow_succ', mul_assoc]; omega
    exact (Finset.sum_Ico_consecutive f h1 h2).symm

private lemma rpow_sq_eq_t185 {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma floor_bounds_of_ge_t185 {t : ℝ} (ht : 2 ≤ t) :
    t / 2 ≤ (Nat.floor t : ℝ) ∧ (Nat.floor t : ℝ) ≤ t := by
  have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
  have h2 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (by linarith)
  exact ⟨by linarith only [ht, h1], h2⟩

private lemma rpow_ge_of_two_pow_200000_t185 {X : ℕ} (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ))
    (α : ℝ) (hα : 0 ≤ α) :
    (2 : ℝ) ^ (200000 * α : ℝ) ≤ (X : ℝ) ^ α := by
  have h1 : ((2 : ℝ) ^ (200000 : ℝ)) ^ α ≤ (X : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hX hα
  have h0 : ((2 : ℝ) ^ (200000 : ℝ)) ^ α = (2 : ℝ) ^ (200000 * α : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
  linarith only [h1, h0]

private lemma psi_sub_theta_le_t185 (x : ℝ) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by
  rcases le_total x 1 with h | h
  · rw [Chebyshev.theta_eq_zero_of_le_one h, Chebyshev.psi_eq_zero_of_le_one h, sub_self]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  · have hbound (n : ℕ) (hn : 2 ≤ n) :
        Chebyshev.psi (x ^ (1 / (n : ℝ))) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      grw [Chebyshev.psi_le_const_mul_self (by positivity), Real.sqrt_eq_rpow x]
      gcongr
      norm_cast
    linarith [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,
      hbound 2 (le_refl _), hbound 3 (by simp), hbound 5 (by simp)]

private lemma sum_biUnion_le_t185 {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 : ∑ x ∈ t i ∪ s.biUnion t, f x ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
      have h_ui := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have h_inter_nn : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := by
        refine Finset.sum_nonneg fun x hx ↦ hf x ?_
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
      linarith only [h_ui, h_inter_nn]
    have h2 : ∑ x ∈ s.biUnion t, f x ≤ ∑ j ∈ s, ∑ x ∈ t j, f x :=
      ih fun x hx ↦ hf x (by
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
    linarith only [h1, h2]

private lemma sum_Ioc_abel_eq_t185 (A : ℕ) (f g : ℕ → ℝ) :
    ∀ n : ℕ, A ≤ n →
      ∑ k ∈ Finset.Ioc A n, f k * g k =
        f n * (∑ k ∈ Finset.Ioc A n, g k) +
          ∑ k ∈ Finset.Ico (A + 1) n, (f k - f (k + 1)) * (∑ j ∈ Finset.Ioc A k, g j) := by
  intro n han
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n han' ih =>
    rcases eq_or_lt_of_le han' with rfl | hlt
    · have h1 : Finset.Ioc A (A + 1) = {A + 1} := Nat.Ioc_succ_singleton A
      have h2 : Finset.Ico (A + 1) (A + 1) = ∅ := Finset.Ico_self (A + 1)
      simp [h1, h2]
    · have h1 : Finset.Ioc A (n + 1) = insert (n + 1) (Finset.Ioc A n) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot1 : n + 1 ∉ Finset.Ioc A n := by simp
      have h2 : Finset.Ico (A + 1) (n + 1) = insert n (Finset.Ico (A + 1) n) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : n ∉ Finset.Ico (A + 1) n := by simp
      rw [h1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1,
        h2, Finset.sum_insert hnot2]
      ring

private lemma abs_sum_Ioc_antitone_mul_le_t185 {A B : ℕ} (hAB : A < B) (f g : ℕ → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hf_nn : 0 ≤ f B)
    (hf_anti : ∀ k ∈ Finset.Ico (A + 1) B, f (k + 1) ≤ f k)
    (hS : ∀ t ∈ Finset.Ioc A B, |∑ k ∈ Finset.Ioc A t, g k| ≤ E) :
    |∑ k ∈ Finset.Ioc A B, f k * g k| ≤ f (A + 1) * E := by
  have htel_raw : ∀ M : ℕ, A + 1 ≤ M →
      ∑ k ∈ Finset.Ico (A + 1) M, (f k - f (k + 1)) = f (A + 1) - f M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ihm =>
      have hIco : Finset.Ico (A + 1) (m + 1) = insert m (Finset.Ico (A + 1) m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Ico (A + 1) m := by simp
      rw [hIco, Finset.sum_insert hnot, ihm]
      ring
  rw [sum_Ioc_abel_eq_t185 A f g B hAB.le]
  have hS_B : |∑ k ∈ Finset.Ioc A B, g k| ≤ E :=
    hS B (Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩)
  have h1 : |f B * (∑ k ∈ Finset.Ioc A B, g k)| ≤ f B * E := by
    rw [abs_mul, abs_of_nonneg hf_nn]
    exact mul_le_mul_of_nonneg_left hS_B hf_nn
  have h2 : |∑ k ∈ Finset.Ico (A + 1) B, (f k - f (k + 1)) * (∑ j ∈ Finset.Ioc A k, g j)| ≤
      ∑ k ∈ Finset.Ico (A + 1) B, (f k - f (k + 1)) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_mem := Finset.mem_Ico.mp hk
    have hdiff_nn : 0 ≤ f k - f (k + 1) := sub_nonneg.mpr (hf_anti k hk)
    have hSk : |∑ j ∈ Finset.Ioc A k, g j| ≤ E :=
      hS k (Finset.mem_Ioc.mpr ⟨by omega, hk_mem.2.le⟩)
    rw [abs_mul, abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_left hSk hdiff_nn
  have htel : ∑ k ∈ Finset.Ico (A + 1) B, (f k - f (k + 1)) * E = (f (A + 1) - f B) * E := by
    rw [← Finset.sum_mul, htel_raw B (by omega)]
  calc |f B * (∑ k ∈ Finset.Ioc A B, g k) +
          ∑ k ∈ Finset.Ico (A + 1) B, (f k - f (k + 1)) * (∑ j ∈ Finset.Ioc A k, g j)|
      ≤ |f B * (∑ k ∈ Finset.Ioc A B, g k)| +
          |∑ k ∈ Finset.Ico (A + 1) B, (f k - f (k + 1)) * (∑ j ∈ Finset.Ioc A k, g j)| :=
        abs_add_le _ _
    _ ≤ f B * E + (f (A + 1) - f B) * E := by linarith only [h1, h2, htel]
    _ = f (A + 1) * E := by ring

/-! ### Part 1: Self-Contained Finite Jackson–Fejér Indicator Approximation for Type II Decoupling -/

private lemma e_re_t185 (x : ℝ) : (Andrica.Vendor.e x).re = Real.cos (2 * Real.pi * x) := by
  unfold Andrica.Vendor.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private lemma e_im_t185 (x : ℝ) : (Andrica.Vendor.e x).im = Real.sin (2 * Real.pi * x) := by
  unfold Andrica.Vendor.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_im _

private lemma e_add_int_t185 (x : ℝ) (k : ℤ) : Andrica.Vendor.e (x + (k : ℝ)) = Andrica.Vendor.e x := by
  rw [Andrica.Vendor.e_add, Andrica.Vendor.Prelim.LS.e_int, mul_one]

private def Q_J_t185 (J : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range J ×ˢ Finset.range J) ×ˢ (Finset.range J ×ˢ Finset.range J)

private def omegaQ_t185 (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  (q.1.1 : ℤ) - q.1.2 + q.2.1 - q.2.2

private def Q0_t185 (J : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = 0)

private lemma norm_sum_e_range_sq_complex_t185 (m : ℕ) (x : ℝ) :
    ((‖∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range m ×ˢ Finset.range m,
        Andrica.Vendor.e ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * x) := by
  set Z := ∑ j ∈ Finset.range m, Andrica.Vendor.e ((j : ℝ) * x)
  have hnorm : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * starRingEnd ℂ Z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
  rw [hnorm, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Andrica.Vendor.conj_e, ← Andrica.Vendor.e_add]
  congr 1
  push_cast; ring

private lemma norm_sum_e_pow_four_t185 (J : ℕ) (t : ℝ) :
    ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4 =
      ∑ q ∈ Q_J_t185 J, Real.cos (2 * Real.pi * (omegaQ_t185 q : ℝ) * t) := by
  set Z := ∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)
  have h2 := norm_sum_e_range_sq_complex_t185 J t
  have h4 : ((‖Z‖ ^ 4 : ℝ) : ℂ) =
      ∑ q ∈ Q_J_t185 J, Andrica.Vendor.e ((omegaQ_t185 q : ℝ) * t) := by
    rw [show (‖Z‖ ^ 4 : ℝ) = (‖Z‖ ^ 2) * (‖Z‖ ^ 2) by ring, Complex.ofReal_mul, h2,
      Finset.sum_mul_sum, Q_J_t185, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Andrica.Vendor.e_add]
    congr 1
    simp only [omegaQ_t185]; push_cast; ring
  have hre := congrArg Complex.re h4
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [e_re_t185]; ring_nf

private lemma card_Q0_ge_half_cube_t185 (J : ℕ) : (J / 2) ^ 3 ≤ (Q0_t185 J).card := by
  let T : Finset ((ℕ × ℕ) × ℕ) :=
    (Finset.range (J / 2) ×ˢ Finset.range (J / 2)) ×ˢ Finset.range (J / 2)
  let φ : (ℕ × ℕ) × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦
    ((x.1.1, x.1.2), (x.1.2 + x.2, x.1.1 + x.2))
  have hTcard : T.card = (J / 2) ^ 3 := by
    simp only [T, Finset.card_product, Finset.card_range]; ring
  rw [← hTcard]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe] at hx
    simp only [T, Finset.mem_product, Finset.mem_range] at hx
    rw [Finset.mem_coe, Q0_t185, Finset.mem_filter, Q_J_t185, Finset.mem_product, Finset.mem_product,
      Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    dsimp only [φ]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp only [omegaQ_t185]; omega⟩
  · intro x _ y _ hxy
    simp only [φ, Prod.mk.injEq] at hxy
    ext <;> omega

private lemma card_Q0_pos_t185 {J : ℕ} (hJ : 2 ≤ J) : 0 < (Q0_t185 J).card := by
  have h1 : 1 ≤ J / 2 := by omega
  have h2 : 1 ≤ (J / 2) ^ 3 := Nat.one_le_pow 3 (J / 2) h1
  exact lt_of_lt_of_le Nat.zero_lt_one (h2.trans (card_Q0_ge_half_cube_t185 J))

private lemma card_Q0_ge_t185 {J : ℕ} (hJ : 2 ≤ J) : (J : ℝ) ^ 3 / 27 ≤ ((Q0_t185 J).card : ℝ) := by
  have hdiv : J ≤ 3 * (J / 2) := by omega
  have hdivR : (J : ℝ) / 3 ≤ ((J / 2 : ℕ) : ℝ) := by
    have : (J : ℝ) ≤ 3 * ((J / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) / 3 := by positivity
  have hpow : ((J : ℝ) / 3) ^ 3 ≤ (((J / 2 : ℕ) : ℝ)) ^ 3 := by gcongr
  have hQ : (((J / 2) ^ 3 : ℕ) : ℝ) ≤ ((Q0_t185 J).card : ℝ) := by
    exact_mod_cast card_Q0_ge_half_cube_t185 J
  push_cast at hQ
  linarith [show ((J : ℝ) / 3) ^ 3 = (J : ℝ) ^ 3 / 27 by ring]

private lemma card_filter_omegaQ_eq_le_t185 (J : ℕ) (m : ℤ) :
    ((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = m)).card ≤ (Q0_t185 J).card := by
  let R : Finset (ℕ × ℕ) := Finset.range J ×ˢ Finset.range J
  let T : Finset ℤ := Finset.Ico 0 (2 * (J : ℤ))
  let c : ℤ → ℝ := fun k ↦ ((R.filter (fun p ↦ (p.1 : ℤ) + (p.2 : ℤ) = k)).card : ℝ)
  have hcount : ∀ n : ℤ,
      (((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = n)).card : ℝ) = ∑ s ∈ T, c s * c (s + n) := by
    intro n
    rw [Finset.card_filter]; push_cast
    have hswap : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℝ),
        (∑ q ∈ Q_J_t185 J, f q.1.1 q.1.2 q.2.1 q.2.2) =
        ∑ p₂ ∈ R, ∑ p₁ ∈ R, f p₁.1 p₂.1 p₁.2 p₂.2 := by
      intro f
      simp only [Q_J_t185, R, Finset.sum_product]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      trans (∑ a ∈ Finset.range J, ∑ d ∈ Finset.range J, ∑ c' ∈ Finset.range J, f a b c' d)
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap (fun a b c' d ↦ if omegaQ_t185 ((a, b), (c', d)) = n then (1 : ℝ) else 0)]
    have hinner : ∀ p₂ ∈ R,
        (∑ p₁ ∈ R, if omegaQ_t185 ((p₁.1, p₂.1), (p₁.2, p₂.2)) = n then (1 : ℝ) else 0) =
          c ((p₂.1 : ℤ) + (p₂.2 : ℤ) + n) := by
      intro p₂ _
      have hpred : ∀ p₁ : ℕ × ℕ,
          (omegaQ_t185 ((p₁.1, p₂.1), (p₁.2, p₂.2)) = n) ↔
            ((p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) + n) := by
        intro p₁; simp only [omegaQ_t185]; omega
      simp_rw [hpred]
      have hnat : (∑ p₁ ∈ R, if (p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) + n
            then (1 : ℝ) else 0) =
          ((∑ p₁ ∈ R, if (p₁.1 : ℤ) + (p₁.2 : ℤ) = (p₂.1 : ℤ) + (p₂.2 : ℤ) + n
            then (1 : ℕ) else 0 : ℕ) : ℝ) := by push_cast; rfl
      rw [hnat, ← Finset.card_filter]
    rw [Finset.sum_congr rfl hinner]
    have hmaps : ∀ p₂ ∈ R, (p₂.1 : ℤ) + (p₂.2 : ℤ) ∈ T := by
      intro p₂ hp₂
      simp only [R, Finset.mem_product, Finset.mem_range] at hp₂
      simp only [T, Finset.mem_Ico]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p₂ ↦ c ((p₂.1 : ℤ) + (p₂.2 : ℤ) + n))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst : ∀ p₂ ∈ R.filter (fun p₂ ↦ (p₂.1 : ℤ) + (p₂.2 : ℤ) = s),
        c ((p₂.1 : ℤ) + (p₂.2 : ℤ) + n) = c (s + n) := by
      intro p₂ hp₂; rw [(Finset.mem_filter.mp hp₂).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hQ0 : ((Q0_t185 J).card : ℝ) = ∑ s ∈ T, c s ^ 2 := by
    have h0 := hcount 0; simp only [add_zero] at h0; dsimp only [Q0_t185]; rw [h0]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hc_zero : ∀ k ∉ T, c k = 0 := by
    intro k hk
    have hfilt : R.filter (fun p ↦ (p.1 : ℤ) + (p.2 : ℤ) = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hk_eq
      simp only [R, Finset.mem_product, Finset.mem_range] at hp
      apply hk; simp only [T, Finset.mem_Ico]; omega
    simp [c, hfilt]
  have hshift : ∑ s ∈ T, c (s + m) ^ 2 ≤ ∑ k ∈ T, c k ^ 2 := by
    have h1 : ∑ s ∈ T, c (s + m) ^ 2 =
        ∑ s ∈ T, (if s + m ∈ T then c (s + m) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · rfl
      · rw [hc_zero _ hs, zero_pow two_ne_zero]
    rw [h1, ← Finset.sum_filter]
    have hinj : ∀ s₁ ∈ T.filter (fun s ↦ s + m ∈ T),
        ∀ s₂ ∈ T.filter (fun s ↦ s + m ∈ T), s₁ + m = s₂ + m → s₁ = s₂ := by
      intro s₁ _ s₂ _ h; omega
    rw [← Finset.sum_image (g := fun s ↦ s + m) (f := fun k ↦ c k ^ 2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
    intro k hk; rw [Finset.mem_image] at hk; rcases hk with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp hs).2
  have hbound : 2 * (((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = m)).card : ℝ) ≤ 2 * ((Q0_t185 J).card : ℝ) := by
    rw [hcount m, hQ0, Finset.mul_sum]
    calc ∑ s ∈ T, 2 * (c s * c (s + m))
        ≤ ∑ s ∈ T, (c s ^ 2 + c (s + m) ^ 2) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          linarith [sq_nonneg (c s - c (s + m))]
      _ = ∑ s ∈ T, c s ^ 2 + ∑ s ∈ T, c (s + m) ^ 2 := Finset.sum_add_distrib
      _ ≤ ∑ s ∈ T, c s ^ 2 + ∑ k ∈ T, c k ^ 2 := add_le_add le_rfl hshift
      _ = 2 * ∑ s ∈ T, c s ^ 2 := by ring
  exact_mod_cast (by linarith : (((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = m)).card : ℝ) ≤ ((Q0_t185 J).card : ℝ))

private noncomputable def a_J_t185 (J h : ℕ) : ℝ :=
  (((Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = h)).card : ℝ) / ((Q0_t185 J).card : ℝ)

private lemma a_J_nonneg_t185 (J h : ℕ) : 0 ≤ a_J_t185 J h := by
  unfold a_J_t185; positivity

private lemma a_J_le_two_t185 {J : ℕ} (hJ : 2 ≤ J) (h : ℕ) : a_J_t185 J h ≤ 2 := by
  unfold a_J_t185
  have hpos : (0 : ℝ) < (Q0_t185 J).card := by exact_mod_cast card_Q0_pos_t185 hJ
  rw [div_le_iff₀ hpos]
  have hsub : (Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = h) ⊆
      (Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = (h : ℤ)) ∪
        (Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = -(h : ℤ)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_union] at hq ⊢
    rcases Int.natAbs_eq (omegaQ_t185 q) with hpos_eq | hneg_eq
    · left; exact ⟨hq.1, by rw [hpos_eq, hq.2]⟩
    · right; exact ⟨hq.1, by rw [hneg_eq, hq.2]⟩
  have hcard : ((Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = h)).card ≤ 2 * (Q0_t185 J).card := by
    calc ((Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = h)).card
        ≤ (((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = (h : ℤ))) ∪
            ((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = -(h : ℤ)))).card := Finset.card_le_card hsub
      _ ≤ ((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = (h : ℤ))).card +
            ((Q_J_t185 J).filter (fun q ↦ omegaQ_t185 q = -(h : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (Q0_t185 J).card + (Q0_t185 J).card :=
            Nat.add_le_add (card_filter_omegaQ_eq_le_t185 J h) (card_filter_omegaQ_eq_le_t185 J (-h))
      _ = 2 * (Q0_t185 J).card := by ring
  exact_mod_cast hcard

private noncomputable def K_J_t185 (J : ℕ) (t : ℝ) : ℝ :=
  (1 / ((Q0_t185 J).card : ℝ)) * ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4

private lemma K_J_nonneg_t185 (J : ℕ) (t : ℝ) : 0 ≤ K_J_t185 J t := by
  unfold K_J_t185; positivity

private lemma K_J_eq_sum_t185 {J : ℕ} (hJ : 2 ≤ J) (t : ℝ) :
    K_J_t185 J t = 1 + ∑ h ∈ Finset.Icc 1 (2 * J), a_J_t185 J h * Real.cos (2 * Real.pi * (h : ℝ) * t) := by
  unfold K_J_t185
  rw [norm_sum_e_pow_four_t185]
  have hmaps : ∀ q ∈ Q_J_t185 J, (omegaQ_t185 q).natAbs ∈ Finset.Icc 0 (2 * J) := by
    intro q hq
    simp only [Q_J_t185, Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_Icc, omegaQ_t185]
    exact ⟨Nat.zero_le _, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun q ↦ Real.cos (2 * Real.pi * (omegaQ_t185 q : ℝ) * t))]
  have hfiber : ∀ n ∈ Finset.Icc 0 (2 * J),
      ∑ q ∈ (Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = n),
        Real.cos (2 * Real.pi * (omegaQ_t185 q : ℝ) * t) =
      (((Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = n)).card : ℝ) *
        Real.cos (2 * Real.pi * (n : ℝ) * t) := by
    intro n _
    have hconst : ∀ q ∈ (Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = n),
        Real.cos (2 * Real.pi * (omegaQ_t185 q : ℝ) * t) = Real.cos (2 * Real.pi * (n : ℝ) * t) := by
      intro q hq
      have hna : (omegaQ_t185 q).natAbs = n := (Finset.mem_filter.mp hq).2
      rcases Int.natAbs_eq (omegaQ_t185 q) with hpos_eq | hneg_eq
      · rw [hpos_eq, hna]; norm_cast
      · rw [hneg_eq, hna]; push_cast
        rw [show 2 * Real.pi * -(n : ℝ) * t = -(2 * Real.pi * (n : ℝ) * t) by ring, Real.cos_neg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfiber]
  have hsplit : Finset.Icc 0 (2 * J) = insert 0 (Finset.Icc 1 (2 * J)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hzero_filt : (Q_J_t185 J).filter (fun q ↦ (omegaQ_t185 q).natAbs = 0) = Q0_t185 J := by
    ext q; simp [Q0_t185]
  rw [hzero_filt]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  have hQ0_ne : ((Q0_t185 J).card : ℝ) ≠ 0 := by exact_mod_cast (card_Q0_pos_t185 hJ).ne'
  rw [mul_add, one_div, inv_mul_cancel₀ hQ0_ne, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  unfold a_J_t185; ring

private noncomputable def P_J_t185 (J : ℕ) (x : ℝ) : ℝ :=
  -∑ h ∈ Finset.Icc 1 (2 * J),
    a_J_t185 J h * Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ))

private noncomputable def G_J_t185 (J : ℕ) (u : ℝ) : ℝ :=
  (u - 1 / 2) - P_J_t185 J u

private lemma P_J_neg_t185 (J : ℕ) (x : ℝ) : P_J_t185 J (-x) = -P_J_t185 J x := by
  unfold P_J_t185
  rw [neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [show 2 * Real.pi * (h : ℝ) * -x = -(2 * Real.pi * (h : ℝ) * x) by ring, Real.sin_neg]
  ring

private lemma P_J_zero_t185 (J : ℕ) : P_J_t185 J 0 = 0 := by
  simp [P_J_t185]

private lemma P_J_half_t185 (J : ℕ) : P_J_t185 J (1 / 2) = 0 := by
  unfold P_J_t185
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  rw [show 2 * Real.pi * (h : ℝ) * (1 / 2) = (h : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
  simp

private lemma G_J_zero_t185 (J : ℕ) : G_J_t185 J 0 = -1 / 2 := by
  rw [G_J_t185, P_J_zero_t185]; norm_num

private lemma G_J_half_t185 (J : ℕ) : G_J_t185 J (1 / 2) = 0 := by
  rw [G_J_t185, P_J_half_t185]; norm_num

private lemma hasDerivAt_G_J_t185 {J : ℕ} (hJ : 2 ≤ J) (u : ℝ) :
    HasDerivAt (G_J_t185 J) (K_J_t185 J u) u := by
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ h ∈ Finset.Icc 1 (2 * J),
        a_J_t185 J h * Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ)))
      (∑ h ∈ Finset.Icc 1 (2 * J), a_J_t185 J h * Real.cos (2 * Real.pi * (h : ℝ) * u)) u := by
    apply HasDerivAt.fun_sum
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hden : 2 * Real.pi * (h : ℝ) ≠ 0 := by
      have : (0 : ℝ) < h := by exact_mod_cast hh1
      positivity [Real.pi_pos]
    have hinner : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (h : ℝ) * x) (2 * Real.pi * (h : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * (h : ℝ))
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * (h : ℝ) * x))
        (Real.cos (2 * Real.pi * (h : ℝ) * u) * (2 * Real.pi * (h : ℝ))) u :=
      hinner.sin
    have hterm : HasDerivAt
        (fun x : ℝ ↦ a_J_t185 J h * Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ)))
        (a_J_t185 J h * (Real.cos (2 * Real.pi * (h : ℝ) * u) * (2 * Real.pi * (h : ℝ))) /
          (2 * Real.pi * (h : ℝ))) u :=
      (hsin.const_mul (a_J_t185 J h)).div_const (2 * Real.pi * (h : ℝ))
    convert hterm using 1
    field_simp [hden]
  have hP : HasDerivAt (P_J_t185 J)
      (-∑ h ∈ Finset.Icc 1 (2 * J), a_J_t185 J h * Real.cos (2 * Real.pi * (h : ℝ) * u)) u := by
    have hcomp := (hasDerivAt_neg _).comp u hsum
    rw [neg_one_mul] at hcomp
    exact hcomp
  have hlin : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 u := by
    simpa using (hasDerivAt_id u).sub_const (1 / 2)
  have hG : HasDerivAt (G_J_t185 J)
      (1 - -∑ h ∈ Finset.Icc 1 (2 * J), a_J_t185 J h * Real.cos (2 * Real.pi * (h : ℝ) * u)) u :=
    hlin.sub hP
  rw [sub_neg_eq_add, ← K_J_eq_sum_t185 hJ u] at hG
  exact hG

private lemma G_J_bounds_Icc_t185 {J : ℕ} (hJ : 2 ≤ J) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -1 / 2 ≤ G_J_t185 J u ∧ G_J_t185 J u ≤ 0 := by
  have hdiff : Differentiable ℝ (G_J_t185 J) := fun x ↦ (hasDerivAt_G_J_t185 hJ x).differentiableAt
  have hderiv_nonneg : ∀ x : ℝ, 0 ≤ deriv (G_J_t185 J) x := by
    intro x
    rw [(hasDerivAt_G_J_t185 hJ x).deriv]
    exact K_J_nonneg_t185 J x
  have hmono : Monotone (G_J_t185 J) := monotone_of_deriv_nonneg hdiff hderiv_nonneg
  constructor
  · have h0 := hmono hu0; rwa [G_J_zero_t185] at h0
  · have h1 := hmono hu1; rwa [G_J_half_t185] at h1

private lemma norm_sum_e_range_le_inv_two_mul_t185 (J : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ≤ 1 / (2 * t) := by
  have he : ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ =
      ‖∑ n ∈ Finset.Ioc 0 (0 + J), Andrica.Vendor.e (t * (n : ℝ))‖ := by
    have hmul : Andrica.Vendor.e t * ∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t) =
        ∑ n ∈ Finset.Ioc 0 (0 + J), Andrica.Vendor.e (t * (n : ℝ)) := by
      rw [Finset.mul_sum, zero_add]
      trans (∑ j ∈ Finset.range J, Andrica.Vendor.e (t * ((j + 1 : ℕ) : ℝ)))
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Andrica.Vendor.e_add]; congr 1; push_cast; ring
      · symm
        refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
        · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [Finset.mem_Ioc] at hn
          have h1 : 1 ≤ n := hn.1
          have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          rw [hcast]; congr 1; push_cast; ring
    rw [← hmul, norm_mul, Andrica.Vendor.norm_e, one_mul]
  rw [he]
  have hfract : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0.le, by linarith⟩
  exact norm_sum_e_mul_le_inv_two_mul 0 J ht0 ht1 (by linarith) (by linarith)

private lemma K_J_le_of_pos_t185 {J : ℕ} (hJ : 2 ≤ J) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    K_J_t185 J t ≤ 2 / ((J : ℝ) ^ 3 * t ^ 4) := by
  unfold K_J_t185
  have hQ0 : (J : ℝ) ^ 3 / 27 ≤ ((Q0_t185 J).card : ℝ) := card_Q0_ge_t185 hJ
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hQpos : (0 : ℝ) < (Q0_t185 J).card := by exact_mod_cast card_Q0_pos_t185 hJ
  have hinv : 1 / ((Q0_t185 J).card : ℝ) ≤ 27 / (J : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ hQpos (by positivity)]; linarith
  have hsum : ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4 ≤ (1 / (2 * t)) ^ 4 := by
    gcongr; exact norm_sum_e_range_le_inv_two_mul_t185 J ht0 ht1
  calc (1 / ((Q0_t185 J).card : ℝ)) * ‖∑ j ∈ Finset.range J, Andrica.Vendor.e ((j : ℝ) * t)‖ ^ 4
      ≤ (27 / (J : ℝ) ^ 3) * (1 / (2 * t)) ^ 4 := by gcongr
    _ = (27 / 16) / ((J : ℝ) ^ 3 * t ^ 4) := by ring
    _ ≤ 2 / ((J : ℝ) ^ 3 * t ^ 4) := by gcongr; norm_num

private lemma abs_G_J_le_tail_t185 {J : ℕ} (hJ : 2 ≤ J) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |G_J_t185 J u| ≤ 2 / (3 * (J : ℝ) ^ 3 * u ^ 3) := by
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  let F : ℝ → ℝ := fun t ↦ -2 / (3 * (J : ℝ) ^ 3 * t ^ 3)
  let H : ℝ → ℝ := fun t ↦ F t - G_J_t185 J t
  have hF_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt F (2 / ((J : ℝ) ^ 3 * t ^ 4)) t := by
    intro t ht
    have hpow : HasDerivAt (fun x : ℝ ↦ 3 * (J : ℝ) ^ 3 * x ^ 3)
        (3 * (J : ℝ) ^ 3 * (3 * t ^ 2)) t := by
      simpa using ((hasDerivAt_pow 3 t).const_mul (3 * (J : ℝ) ^ 3))
    have hden_ne : 3 * (J : ℝ) ^ 3 * t ^ 3 ≠ 0 := by positivity
    have hinv : HasDerivAt (fun x : ℝ ↦ (-2 : ℝ) / (3 * (J : ℝ) ^ 3 * x ^ 3))
        ((0 * (3 * (J : ℝ) ^ 3 * t ^ 3) - (-2 : ℝ) * (3 * (J : ℝ) ^ 3 * (3 * t ^ 2))) /
          (3 * (J : ℝ) ^ 3 * t ^ 3) ^ 2) t :=
      (hasDerivAt_const t (-2 : ℝ)).div hpow hden_ne
    convert hinv using 1; field_simp [ht, hJpos.ne']; ring
  have hcontF : ContinuousOn F (Set.Ioc 0 (1 / 2)) :=
    fun t ht ↦ (hF_deriv t ht.1.ne').continuousAt.continuousWithinAt
  have hcontG : ContinuousOn (G_J_t185 J) (Set.Ioc 0 (1 / 2)) :=
    (show Differentiable ℝ (G_J_t185 J) from
      fun x ↦ (hasDerivAt_G_J_t185 hJ x).differentiableAt).continuous.continuousOn
  have hcont : ContinuousOn H (Set.Ioc 0 (1 / 2)) := hcontF.sub hcontG
  have hderiv : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt H (2 / ((J : ℝ) ^ 3 * t ^ 4) - K_J_t185 J t)
        (interior (Set.Ioc (0 : ℝ) (1 / 2))) t := by
    intro t ht; rw [interior_Ioc] at ht
    exact ((hF_deriv t ht.1.ne').sub (hasDerivAt_G_J_t185 hJ t)).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
      0 ≤ 2 / ((J : ℝ) ^ 3 * t ^ 4) - K_J_t185 J t := by
    intro t ht; rw [interior_Ioc] at ht
    linarith [K_J_le_of_pos_t185 hJ ht.1 ht.2.le]
  have hmono : MonotoneOn H (Set.Ioc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (1 / 2)) hcont hderiv hnonneg
  have hle : H u ≤ H (1 / 2) := hmono ⟨hu0, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
  have hHhalf : H (1 / 2) ≤ 0 := by
    simp only [H, F, G_J_half_t185, sub_zero]
    have : (0 : ℝ) < 3 * (J : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 3 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
  have hGbd := G_J_bounds_Icc_t185 hJ hu0.le hu1
  rw [abs_of_nonpos hGbd.2]
  have : F u - G_J_t185 J u ≤ 0 := hle.trans hHhalf
  linarith [show -F u = 2 / (3 * (J : ℝ) ^ 3 * u ^ 3) by simp only [F]; ring]

private noncomputable def indApprox_t185 (J A q₁ : ℕ) : ℝ :=
  (1 / 2 + Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4) -
    P_J_t185 J (Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4)

private noncomputable def indErr_t185 (J A q₁ : ℕ) : ℝ :=
  (if q₁ ≤ A then (1 : ℝ) else 0) - indApprox_t185 J A q₁

private lemma abs_indErr_le_of_bounds_t185 {J A q₁ : ℕ} (hJ : 2 ≤ J) (hA : 1 ≤ A)
    (hq_lo : A < 4 * q₁) (hq_hi : q₁ ≤ 4 * A) :
    let u := Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4
    |indErr_t185 J A q₁| ≤ 1 / 2 ∧
      (q₁ ≠ 0 → |indErr_t185 J A q₁| ≤ 2 / (3 * (J : ℝ) ^ 3 * |u| ^ 3)) ∧
      |(A : ℝ) + 1 / 2 - (q₁ : ℝ)| / (16 * (A : ℝ)) ≤ |u| := by
  have hq1_pos_nat : 1 ≤ q₁ := by omega
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1_pos_nat
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  set z : ℝ := ((A : ℝ) + 1 / 2) / (q₁ : ℝ)
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hz_lo : 1 / 4 < z := by
    dsimp [z]
    rw [div_lt_div_iff₀ (by norm_num) hq1_pos]
    have : (q₁ : ℝ) ≤ 4 * (A : ℝ) := by exact_mod_cast hq_hi
    linarith only [this]
  have hz_hi : z < 4 := by
    dsimp [z]
    rw [div_lt_iff₀ hq1_pos]
    have hnat : A + 1 ≤ 4 * q₁ := by omega
    have hR : (A : ℝ) + 1 ≤ 4 * (q₁ : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hlog4 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog_inv4 : -2 < Real.log (1 / 4 : ℝ) := by
    rw [one_div, Real.log_inv]; linarith only [hlog4]
  have hlog_lt : Real.log z < 2 :=
    (Real.log_lt_log hz_pos hz_hi).trans hlog4
  have hlog_gt : -2 < Real.log z :=
    hlog_inv4.trans (Real.log_lt_log (by norm_num) hz_lo)
  set u : ℝ := Real.log z / 4
  have hu_lt : |u| < 1 / 2 := by
    dsimp [u]
    rw [abs_lt]
    constructor <;> linarith only [hlog_lt, hlog_gt]
  have hlow : |(A : ℝ) + 1 / 2 - (q₁ : ℝ)| / (16 * (A : ℝ)) ≤ |u| := by
    dsimp [u]
    by_cases hle : q₁ ≤ A
    · have hleR : (q₁ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hle
      have hz1 : 1 < z := by
        dsimp [z]; rw [one_lt_div hq1_pos]; linarith only [hleR]
      have hlog_ge : 1 - z⁻¹ ≤ Real.log z := Real.one_sub_inv_le_log_of_pos hz_pos
      have h1z : 1 - z⁻¹ = ((A : ℝ) + 1 / 2 - (q₁ : ℝ)) / ((A : ℝ) + 1 / 2) := by
        dsimp [z]
        have : (A : ℝ) + 1 / 2 ≠ 0 := by linarith only [hA_pos]
        field_simp [hq1_pos.ne', this]
      have hden : (A : ℝ) + 1 / 2 ≤ 4 * (A : ℝ) := by
        have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        linarith only [this]
      have hnum_nn : 0 ≤ (A : ℝ) + 1 / 2 - (q₁ : ℝ) := by linarith only [hleR]
      have hdiv : ((A : ℝ) + 1 / 2 - (q₁ : ℝ)) / (4 * (A : ℝ)) ≤
          ((A : ℝ) + 1 / 2 - (q₁ : ℝ)) / ((A : ℝ) + 1 / 2) :=
        div_le_div_of_nonneg_left hnum_nn (by linarith only [hA_pos]) hden
      have habs_num : |(A : ℝ) + 1 / 2 - (q₁ : ℝ)| = (A : ℝ) + 1 / 2 - (q₁ : ℝ) :=
        abs_of_nonneg hnum_nn
      have hlog_nn : 0 ≤ Real.log z := (Real.log_pos hz1).le
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hlog_nn, habs_num,
        show ((A : ℝ) + 1 / 2 - (q₁ : ℝ)) / (16 * (A : ℝ)) =
          (((A : ℝ) + 1 / 2 - (q₁ : ℝ)) / (4 * (A : ℝ))) / 4 by ring]
      linarith only [hlog_ge, h1z, hdiv]
    · have hgt : A < q₁ := lt_of_not_ge hle
      have hnat : A + 1 ≤ q₁ := hgt
      have hR : (A : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hnat
      have hz1 : z < 1 := by
        dsimp [z]; rw [div_lt_one hq1_pos]; linarith only [hR]
      have hlog_le : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
      have hz1_eq : 1 - z = ((q₁ : ℝ) - ((A : ℝ) + 1 / 2)) / (q₁ : ℝ) := by
        dsimp [z]; field_simp [hq1_pos.ne']
      have hnum_nn : 0 ≤ (q₁ : ℝ) - ((A : ℝ) + 1 / 2) := by linarith only [hR]
      have hden : (q₁ : ℝ) ≤ 4 * (A : ℝ) := by exact_mod_cast hq_hi
      have hdiv : ((q₁ : ℝ) - ((A : ℝ) + 1 / 2)) / (4 * (A : ℝ)) ≤
          ((q₁ : ℝ) - ((A : ℝ) + 1 / 2)) / (q₁ : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn hq1_pos hden
      have habs_num : |(A : ℝ) + 1 / 2 - (q₁ : ℝ)| = (q₁ : ℝ) - ((A : ℝ) + 1 / 2) := by
        rw [abs_sub_comm]; exact abs_of_nonneg hnum_nn
      have hlog_neg : Real.log z < 0 := Real.log_neg hz_pos hz1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_neg hlog_neg, habs_num,
        show ((q₁ : ℝ) - ((A : ℝ) + 1 / 2)) / (16 * (A : ℝ)) =
          (((q₁ : ℝ) - ((A : ℝ) + 1 / 2)) / (4 * (A : ℝ))) / 4 by ring]
      linarith only [hlog_le, hz1_eq, hdiv]
  have hind_eq : ∀ b : Prop, b → True := fun _ _ ↦ trivial
  by_cases hle : q₁ ≤ A
  · have hleR : (q₁ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hle
    have hz1 : 1 < z := by dsimp [z]; rw [one_lt_div hq1_pos]; linarith only [hleR]
    have hu_pos : 0 < u := div_pos (Real.log_pos hz1) (by norm_num)
    have hu_le : u ≤ 1 / 2 := (abs_lt.mp hu_lt).2.le
    have herr_eq : indErr_t185 J A q₁ = -G_J_t185 J u := by
      unfold indErr_t185 indApprox_t185 G_J_t185
      rw [if_pos hle]; simp only [z, u]; ring
    have hbd1 : |indErr_t185 J A q₁| ≤ 1 / 2 := by
      rw [herr_eq, abs_neg]
      have hG := G_J_bounds_Icc_t185 hJ hu_pos.le hu_le
      rw [abs_le]; constructor <;> linarith only [hG]
    have hbd2 : |indErr_t185 J A q₁| ≤ 2 / (3 * (J : ℝ) ^ 3 * |u| ^ 3) := by
      rw [herr_eq, abs_neg, abs_of_pos hu_pos]
      exact abs_G_J_le_tail_t185 hJ hu_pos hu_le
    exact ⟨hbd1, fun _ ↦ hbd2, hlow⟩
  · have hgt : A < q₁ := lt_of_not_ge hle
    have hnat : A + 1 ≤ q₁ := hgt
    have hR : (A : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hnat
    have hz1 : z < 1 := by dsimp [z]; rw [div_lt_one hq1_pos]; linarith only [hR]
    have hu_neg : u < 0 := div_neg_of_neg_of_pos (Real.log_neg hz_pos hz1) (by norm_num)
    set v : ℝ := -u
    have hv_pos : 0 < v := neg_pos.mpr hu_neg
    have hv_le : v ≤ 1 / 2 := by
      dsimp [v]; linarith only [(abs_lt.mp hu_lt).1]
    have herr_eq : indErr_t185 J A q₁ = G_J_t185 J v := by
      unfold indErr_t185 indApprox_t185 G_J_t185
      rw [if_neg hle]
      have hP : P_J_t185 J u = -P_J_t185 J v := by
        rw [show u = -v by dsimp [v]; ring, P_J_neg_t185]
      change 0 - ((1 / 2 + u) - P_J_t185 J u) = (v - 1 / 2) - P_J_t185 J v
      rw [hP]; dsimp [v]; ring
    have hbd1 : |indErr_t185 J A q₁| ≤ 1 / 2 := by
      rw [herr_eq]
      have hG := G_J_bounds_Icc_t185 hJ hv_pos.le hv_le
      rw [abs_le]; constructor <;> linarith only [hG]
    have hbd2 : |indErr_t185 J A q₁| ≤ 2 / (3 * (J : ℝ) ^ 3 * |u| ^ 3) := by
      rw [herr_eq, show |u| = v by rw [abs_of_neg hu_neg]]
      exact abs_G_J_le_tail_t185 hJ hv_pos hv_le
    exact ⟨hbd1, fun _ ↦ hbd2, hlow⟩

private lemma sum_abs_indErr_le_t185 {J A : ℕ} (hJ : 2 ≤ J) (hA : 1 ≤ A) :
    ∑ q₁ ∈ Finset.Ioc (A / 4) (4 * A), |indErr_t185 J A q₁| ≤
      200 * (A : ℝ) / (J : ℝ) + 10 := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  let k_of : ℕ → ℕ := fun q₁ ↦ if q₁ ≤ A then A - q₁ else q₁ - A - 1
  have hmaps : ∀ q₁ ∈ Finset.Ioc (A / 4) (4 * A), k_of q₁ ∈ Finset.range (3 * A + 1) := by
    intro q₁ hq₁
    have hq_mem := Finset.mem_Ioc.mp hq₁
    simp only [k_of, Finset.mem_range]
    split_ifs <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun q₁ ↦ |indErr_t185 J A q₁|)]
  set D₀ : ℕ := Nat.floor ((16 * (A : ℝ)) / (J : ℝ)) + 2
  have hD₀_ge2 : 2 ≤ D₀ := by omega
  have hD₀_ge : (16 * (A : ℝ)) / (J : ℝ) ≤ (D₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((16 * (A : ℝ)) / (J : ℝ))
    dsimp [D₀]; push_cast; linarith only [h1]
  have hD₀_le : (D₀ : ℝ) ≤ 16 * (A : ℝ) / (J : ℝ) + 2 := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ (16 * (A : ℝ)) / (J : ℝ))
    dsimp [D₀]; push_cast; linarith only [h1]
  have hfib_card : ∀ k : ℕ,
      ((Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k)).card ≤ 2 := by
    intro k
    have hsub : (Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k) ⊆
        {A - k, A + 1 + k} := by
      intro q₁ hq₁
      have h1 := Finset.mem_filter.mp hq₁
      have hq_mem := Finset.mem_Ioc.mp h1.1
      simp only [k_of] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs at h1 <;> omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hpt : ∀ q₁ ∈ Finset.Ioc (A / 4) (4 * A),
      |indErr_t185 J A q₁| ≤ 1 / 2 ∧
        (D₀ ≤ k_of q₁ → |indErr_t185 J A q₁| ≤ ((D₀ : ℝ) / (k_of q₁ : ℝ)) ^ 3) := by
    intro q₁ hq₁
    have hq_mem := Finset.mem_Ioc.mp hq₁
    have hq_lo : A < 4 * q₁ := by omega
    have hq_hi : q₁ ≤ 4 * A := hq_mem.2
    have hq_ne : q₁ ≠ 0 := by omega
    have hbd := abs_indErr_le_of_bounds_t185 hJ hA hq_lo hq_hi
    refine ⟨hbd.1, fun hkD ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k_of q₁ : ℝ) := by exact_mod_cast (by omega : 0 < k_of q₁)
    have hk_le_abs : (k_of q₁ : ℝ) ≤ |(A : ℝ) + 1 / 2 - (q₁ : ℝ)| := by
      dsimp [k_of]
      by_cases hle : q₁ ≤ A
      · rw [if_pos hle]
        have hleR : (q₁ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith only [hleR]), Nat.cast_sub hle]
        linarith only
      · rw [if_neg hle]
        have hgt : A + 1 ≤ q₁ := by omega
        have hR : (A : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hR]),
          show q₁ - A - 1 = q₁ - (A + 1) by omega,
          Nat.cast_sub (by omega : A + 1 ≤ q₁)]
        push_cast; linarith only
    have hu_pos : 0 < |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4| := by
      have h1 : 0 < |(A : ℝ) + 1 / 2 - (q₁ : ℝ)| / (16 * (A : ℝ)) := by
        have : (0 : ℝ) < |(A : ℝ) + 1 / 2 - (q₁ : ℝ)| := lt_of_lt_of_le hk_pos hk_le_abs
        positivity
      exact lt_of_lt_of_le h1 hbd.2.2
    have hu_ge : (k_of q₁ : ℝ) / (16 * (A : ℝ)) ≤
        |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4| :=
      (div_le_div_of_nonneg_right hk_le_abs (by positivity)).trans hbd.2.2
    have htail := hbd.2.1 hq_ne
    have hden_le : 1 / ((J : ℝ) * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4|) ^ 3 ≤
        ((16 * (A : ℝ)) / ((J : ℝ) * (k_of q₁ : ℝ))) ^ 3 := by
      have h1 : (J : ℝ) * ((k_of q₁ : ℝ) / (16 * (A : ℝ))) ≤
          (J : ℝ) * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4| :=
        mul_le_mul_of_nonneg_left hu_ge hJ_pos.le
      have h2 : 1 / ((J : ℝ) * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4|) ≤
          (16 * (A : ℝ)) / ((J : ℝ) * (k_of q₁ : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos hJ_pos hu_pos) (by positivity)]
        have h3 : (J : ℝ) * (k_of q₁ : ℝ) =
            16 * (A : ℝ) * ((J : ℝ) * ((k_of q₁ : ℝ) / (16 * (A : ℝ)))) := by
          field_simp [hA_pos.ne']
        nlinarith only [h1, h3, hA_pos]
      have h3 : (1 / ((J : ℝ) * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4|)) ^ 3 ≤
          ((16 * (A : ℝ)) / ((J : ℝ) * (k_of q₁ : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2 3
      rwa [div_pow, one_pow] at h3
    have hfrac_le : ((16 * (A : ℝ)) / ((J : ℝ) * (k_of q₁ : ℝ))) ^ 3 ≤
        ((D₀ : ℝ) / (k_of q₁ : ℝ)) ^ 3 := by
      have h1 : (16 * (A : ℝ)) / ((J : ℝ) * (k_of q₁ : ℝ)) ≤ (D₀ : ℝ) / (k_of q₁ : ℝ) := by
        rw [show (16 * (A : ℝ)) / ((J : ℝ) * (k_of q₁ : ℝ)) =
            ((16 * (A : ℝ)) / (J : ℝ)) / (k_of q₁ : ℝ) by ring]
        exact div_le_div_of_nonneg_right hD₀_ge hk_pos.le
      exact pow_le_pow_left₀ (by positivity) h1 3
    have h23 : 2 / (3 * (J : ℝ) ^ 3 * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4| ^ 3) ≤
        1 / ((J : ℝ) * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4|) ^ 3 := by
      have hden_pos : 0 < ((J : ℝ) * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4|) ^ 3 := by
        positivity
      rw [show 3 * (J : ℝ) ^ 3 * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4| ^ 3 =
          3 * ((J : ℝ) * |Real.log (((A : ℝ) + 1 / 2) / (q₁ : ℝ)) / 4|) ^ 3 by ring]
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      linarith only [hden_pos]
    exact htail.trans (h23.trans (hden_le.trans hfrac_le))
  have hfib_sum : ∀ k ∈ Finset.range (3 * A + 1),
      (∑ q₁ ∈ (Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k),
        |indErr_t185 J A q₁|) ≤
      if k < D₀ then (1 : ℝ) else 2 * ((D₀ : ℝ) / (k : ℝ)) ^ 3 := by
    intro k _
    split_ifs with hk
    · calc (∑ q₁ ∈ (Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k),
              |indErr_t185 J A q₁|)
          ≤ ∑ _q₁ ∈ (Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k), (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun q₁ hq₁ ↦ (hpt q₁ (Finset.mem_filter.mp hq₁).1).1
        _ = (((Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k)).card : ℝ) * (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card k) (by norm_num)
        _ = 1 := by norm_num
    · have hkD : D₀ ≤ k := by omega
      calc (∑ q₁ ∈ (Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k),
              |indErr_t185 J A q₁|)
          ≤ ∑ _q₁ ∈ (Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k),
              ((D₀ : ℝ) / (k : ℝ)) ^ 3 := by
            refine Finset.sum_le_sum fun q₁ hq₁ ↦ ?_
            have h1 := Finset.mem_filter.mp hq₁
            have h2 := (hpt q₁ h1.1).2 (by rw [h1.2]; exact hkD)
            rwa [h1.2] at h2
        _ = (((Finset.Ioc (A / 4) (4 * A)).filter (fun q₁ ↦ k_of q₁ = k)).card : ℝ) *
              ((D₀ : ℝ) / (k : ℝ)) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((D₀ : ℝ) / (k : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card k) (by positivity)
  have hsum_range : ∑ k ∈ Finset.range (3 * A + 1),
      (if k < D₀ then (1 : ℝ) else 2 * ((D₀ : ℝ) / (k : ℝ)) ^ 3) ≤ 5 * (D₀ : ℝ) := by
    have hsplit : Finset.range (3 * A + 1) =
        (Finset.range (3 * A + 1)).filter (· < D₀) ∪
          (Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀) :=
      (Finset.filter_union_filter_not_eq (· < D₀) (Finset.range (3 * A + 1))).symm
    have hdisj : Disjoint ((Finset.range (3 * A + 1)).filter (· < D₀))
        ((Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀)) :=
      Finset.disjoint_filter_filter_not _ _ _
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ k ∈ (Finset.range (3 * A + 1)).filter (· < D₀),
        (if k < D₀ then (1 : ℝ) else 2 * ((D₀ : ℝ) / (k : ℝ)) ^ 3) ≤ (D₀ : ℝ) := by
      have hcon : ∑ k ∈ (Finset.range (3 * A + 1)).filter (· < D₀),
          (if k < D₀ then (1 : ℝ) else 2 * ((D₀ : ℝ) / (k : ℝ)) ^ 3) =
          (((Finset.range (3 * A + 1)).filter (· < D₀)).card : ℝ) := by
        trans ∑ _k ∈ (Finset.range (3 * A + 1)).filter (· < D₀), (1 : ℝ)
        · exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_filter.mp hk).2]
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.range (3 * A + 1)).filter (· < D₀)).card ≤ D₀ := by
        have hsub : (Finset.range (3 * A + 1)).filter (· < D₀) ⊆ Finset.range D₀ := by
          intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range D₀)
      rw [hcon]; exact_mod_cast hcard
    have h2 : ∑ k ∈ (Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀),
        (if k < D₀ then (1 : ℝ) else 2 * ((D₀ : ℝ) / (k : ℝ)) ^ 3) ≤ 4 * (D₀ : ℝ) := by
      have hcon : ∑ k ∈ (Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀),
          (if k < D₀ then (1 : ℝ) else 2 * ((D₀ : ℝ) / (k : ℝ)) ^ 3) =
          2 * (D₀ : ℝ) ^ 3 * ∑ k ∈ (Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀),
            1 / (k : ℝ) ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [if_neg (Finset.mem_filter.mp hk).2]; ring
      rw [hcon]
      set N_hi : ℕ := max D₀ (3 * A + 1)
      have hsub : (Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀) ⊆ Finset.Ico D₀ N_hi := by
        intro k hk
        have hk_mem := Finset.mem_filter.mp hk
        have hk_r := Finset.mem_range.mp hk_mem.1
        exact Finset.mem_Ico.mpr ⟨by omega, lt_max_of_lt_right hk_r⟩
      have hsum_Ico : ∑ k ∈ Finset.Ico D₀ N_hi, 1 / (k : ℝ) ^ 3 ≤
          (1 / (D₀ : ℝ)) * ∑ k ∈ Finset.Ico D₀ N_hi, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkD : D₀ ≤ k := (Finset.mem_Ico.mp hk).1
        have hk2 : 2 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
        have hD_le_k : (D₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkD
        have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hid : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
            1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
          have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
          field_simp [hkm1_pos.ne', hk_pos.ne']
          linarith only [hcast]
        rw [hid, div_mul_div_comm, one_mul]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (D₀ : ℝ) * ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
          have h1 : (D₀ : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) * (k : ℝ) :=
            mul_le_mul hD_le_k hkm1_le hkm1_pos.le hk_pos.le
          nlinarith only [h1, hk_pos]
        linarith only [hmul]
      have htel : ∑ k ∈ Finset.Ico D₀ N_hi, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
          1 / ((D₀ - 1 : ℕ) : ℝ) := by
        have hle : D₀ ≤ N_hi := le_max_left _ _
        have htel_eq : ∀ M : ℕ, D₀ ≤ M →
            ∑ k ∈ Finset.Ico D₀ M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
              if D₀ = M then 0 else 1 / ((D₀ - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
          intro M hDM
          induction M, hDM using Nat.le_induction with
          | base => simp
          | succ m hm ihm =>
            have hIco : Finset.Ico D₀ (m + 1) = insert m (Finset.Ico D₀ m) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hnot : m ∉ Finset.Ico D₀ m := by simp
            rw [hIco, Finset.sum_insert hnot, ihm]
            by_cases hdm : D₀ = m
            · subst hdm; simp
            · have hdm1 : ¬ (D₀ = m + 1) := by omega
              rw [if_neg hdm, if_neg hdm1]
              have hm_sub : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
              rw [hm_sub]
              ring
        rw [htel_eq N_hi hle]
        split_ifs
        · positivity
        · have : 0 ≤ 1 / ((N_hi - 1 : ℕ) : ℝ) := by positivity
          linarith only [this]
      have hD_prod : 2 * (D₀ : ℝ) ^ 3 * ((1 / (D₀ : ℝ)) * (1 / ((D₀ - 1 : ℕ) : ℝ))) ≤ 4 * (D₀ : ℝ) := by
        have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
        have hDm1_pos : (0 : ℝ) < ((D₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D₀ - 1)
        have hD_le : (D₀ : ℝ) ≤ 2 * ((D₀ - 1 : ℕ) : ℝ) := by
          have : D₀ ≤ 2 * (D₀ - 1) := by omega
          exact_mod_cast this
        have hsimp : 2 * (D₀ : ℝ) ^ 3 * ((1 / (D₀ : ℝ)) * (1 / ((D₀ - 1 : ℕ) : ℝ))) =
            2 * (D₀ : ℝ) * ((D₀ : ℝ) / ((D₀ - 1 : ℕ) : ℝ)) := by
          field_simp [hD0_pos.ne', hDm1_pos.ne']
        rw [hsimp]
        have hdiv2 : (D₀ : ℝ) / ((D₀ - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hDm1_pos).mpr hD_le
        nlinarith only [hdiv2, hD0_pos]
      have hsub_le : ∑ k ∈ (Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀), 1 / (k : ℝ) ^ 3 ≤
          ∑ k ∈ Finset.Ico D₀ N_hi, 1 / (k : ℝ) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hmul_tel : (1 / (D₀ : ℝ)) * ∑ k ∈ Finset.Ico D₀ N_hi,
            (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
          (1 / (D₀ : ℝ)) * (1 / ((D₀ - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left htel (by positivity)
      calc 2 * (D₀ : ℝ) ^ 3 *
            ∑ k ∈ (Finset.range (3 * A + 1)).filter (fun k ↦ ¬ k < D₀), 1 / (k : ℝ) ^ 3
          ≤ 2 * (D₀ : ℝ) ^ 3 * ((1 / (D₀ : ℝ)) * (1 / ((D₀ - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsub_le.trans (hsum_Ico.trans hmul_tel)) (by positivity)
        _ ≤ 4 * (D₀ : ℝ) := hD_prod
    linarith only [h1, h2]
  have htot := (Finset.sum_le_sum hfib_sum).trans hsum_range
  have hAJ_nn : 0 ≤ (A : ℝ) / (J : ℝ) := by positivity
  have h16 : 16 * (A : ℝ) / (J : ℝ) = 16 * ((A : ℝ) / (J : ℝ)) := by ring
  have h200 : 200 * (A : ℝ) / (J : ℝ) = 200 * ((A : ℝ) / (J : ℝ)) := by ring
  linarith only [htot, hD₀_le, hAJ_nn, h16, h200]

private lemma indApprox_decomp_t185 (J A m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    indApprox_t185 J A (m * r) =
      (1 / 2 + Real.log ((A : ℝ) + 1 / 2) / 4) -
        Real.log (m : ℝ) / 4 - Real.log (r : ℝ) / 4 +
        ∑ h' ∈ Finset.Icc 1 (2 * J), (a_J_t185 J h' / (2 * Real.pi * (h' : ℝ))) *
          (Real.sin (2 * Real.pi * (h' : ℝ) * Real.log ((A : ℝ) + 1 / 2) / 4) *
             (Real.cos (2 * Real.pi * (h' : ℝ) * Real.log (m : ℝ) / 4) *
                Real.cos (2 * Real.pi * (h' : ℝ) * Real.log (r : ℝ) / 4) -
              Real.sin (2 * Real.pi * (h' : ℝ) * Real.log (m : ℝ) / 4) *
                Real.sin (2 * Real.pi * (h' : ℝ) * Real.log (r : ℝ) / 4)) -
           Real.cos (2 * Real.pi * (h' : ℝ) * Real.log ((A : ℝ) + 1 / 2) / 4) *
             (Real.sin (2 * Real.pi * (h' : ℝ) * Real.log (m : ℝ) / 4) *
                Real.cos (2 * Real.pi * (h' : ℝ) * Real.log (r : ℝ) / 4) +
              Real.cos (2 * Real.pi * (h' : ℝ) * Real.log (m : ℝ) / 4) *
                Real.sin (2 * Real.pi * (h' : ℝ) * Real.log (r : ℝ) / 4))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hA_pos : (0 : ℝ) < (A : ℝ) + 1 / 2 := by positivity
  have hlog : Real.log (((A : ℝ) + 1 / 2) / ((m * r : ℕ) : ℝ)) =
      Real.log ((A : ℝ) + 1 / 2) - Real.log (m : ℝ) - Real.log (r : ℝ) := by
    push_cast
    rw [Real.log_div hA_pos.ne' (mul_pos hm_pos hr_pos).ne', Real.log_mul hm_pos.ne' hr_pos.ne']
    ring
  unfold indApprox_t185 P_J_t185
  rw [hlog, sub_neg_eq_add]
  have hlin : 1 / 2 + (Real.log ((A : ℝ) + 1 / 2) - Real.log (m : ℝ) - Real.log (r : ℝ)) / 4 =
      1 / 2 + Real.log ((A : ℝ) + 1 / 2) / 4 - Real.log (m : ℝ) / 4 - Real.log (r : ℝ) / 4 := by ring
  rw [hlin]
  congr 1
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  have harg : 2 * Real.pi * (h' : ℝ) *
      ((Real.log ((A : ℝ) + 1 / 2) - Real.log (m : ℝ) - Real.log (r : ℝ)) / 4) =
      (2 * Real.pi * (h' : ℝ) * Real.log ((A : ℝ) + 1 / 2) / 4) -
      ((2 * Real.pi * (h' : ℝ) * Real.log (m : ℝ) / 4) +
       (2 * Real.pi * (h' : ℝ) * Real.log (r : ℝ) / 4)) := by ring
  rw [harg, Real.sin_sub, Real.cos_add, Real.sin_add]
  ring

/-! ### Part 2: `T185.1` — Convolved Type I / Type II Sawtooth Bound -/

private lemma rpow_bounds_of_two_pow_200000_t185 {X : ℕ}
    (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ)) :
    2 ≤ X ∧
    (16 : ℝ) ≤ (X : ℝ) ∧
    (4 : ℝ) ≤ (X : ℝ) ^ (188 / 2825 : ℝ) ∧
    (16 : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ) ∧
    (48 : ℝ) ≤ (X : ℝ) ^ (10101 / 33200 : ℝ) ∧
    (32 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ) ∧
    (16 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (200000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1; exact h1.trans hX
  have hX2 : 2 ≤ X := by exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 16) hX16)
  have hJ : (4 : ℝ) ≤ (X : ℝ) ^ (188 / 2825 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t185 hX (188 / 2825 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (200000 * (188 / 2825 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) := by norm_num
    rw [h2] at h1; exact h1.trans h
  have hV : (16 : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t185 hX (553 / 4150 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (200000 * (553 / 4150 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1; exact h1.trans h
  have hdiff : (48 : ℝ) ≤ (X : ℝ) ^ (10101 / 33200 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t185 hX (10101 / 33200 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (200000 * (10101 / 33200 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
    exact h2.trans (h1.trans h)
  have hAlo : (32 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t185 hX (7 / 16 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (5 : ℝ) ≤ (2 : ℝ) ^ (200000 * (7 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (5 : ℝ) = (32 : ℝ) := by norm_num
    rw [h2] at h1; exact h1.trans h
  have hJcut : (16 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
    have h := rpow_ge_of_two_pow_200000_t185 hX (1 / 10 : ℝ) (by norm_num)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (200000 * (1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by norm_num
    rw [h2] at h1; exact h1.trans h
  exact ⟨hX2, hX16, hJ, hV, hdiff, hAlo, hJcut⟩

private lemma norm_sum_Ico_dyadic_typeI_t185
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
  have hsplit := sum_Ico_dyadic_prefix_complex_t185 A B_top hAB.le g m_top
  rw [hmin_eq] at hsplit
  rw [hsplit]
  have hnorm_sum := norm_sum_le (Finset.range m_top)
    (fun m ↦ ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b)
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
      have hA_le_D : A ≤ D' := by rw [hD_eq]; exact Nat.le_mul_of_pos_left A (pow_pos (by norm_num) m)
      have hD24 : 24 ≤ D' := le_trans hA24 hA_le_D
      have hD1 : 1 ≤ D' := by omega
      have hB2 : B' ≤ 2 * D' := by
        calc B' ≤ 2 ^ (m + 1) * A := min_le_right _ _
          _ = 2 * (2 ^ m * A) := by ring
          _ = 2 * D' := by rw [hD_eq]
      have htype := hTypeI w hD24 hDB.le hB2 hy_pos
        (fun b hb ↦ hw_nn b (le_trans hD1 (Finset.mem_Ico.mp hb).1))
        (hw_nn B' (le_trans hD1 hDB.le))
        (fun i j hi hij _ ↦ hw_mono (le_trans hD1 hi) hij)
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
    · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hDB), Finset.sum_empty, norm_zero]
      positivity
  have hsum_le : ∑ m ∈ Finset.range m_top,
      ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖ ≤
      (m_top : ℝ) * (200000 * w B_top *
        (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := by
    calc ∑ m ∈ Finset.range m_top,
          ‖∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
        ≤ ∑ _m ∈ Finset.range m_top,
            (200000 * w B_top * (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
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
    have hnat_log := nat_log_two_le_two_mul_log_t185 (by omega : 1 ≤ X)
    linarith
  have hRHS_nn : 0 ≤ 200000 * w B_top *
      (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by positivity
  calc ‖∑ m ∈ Finset.range m_top,
        ∑ b ∈ Finset.Ico (min B_top (2 ^ m * A)) (min B_top (2 ^ (m + 1) * A)), g b‖
      ≤ (m_top : ℝ) * (200000 * w B_top *
          (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) := hnorm_sum.trans hsum_le
    _ ≤ (2 * (1 + Real.log (X : ℝ))) * (200000 * w B_top *
          (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hm_le hRHS_nn
    _ = 400000 * (1 + Real.log (X : ℝ)) * w B_top *
          (D_hi ^ 2 / y_a + y_a ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ)) := by ring

private lemma weyl_typeI_mul_rpow_eq_t185 {y K ba : ℝ} (hy : 0 < y) (hK : 0 ≤ K) (hba : 0 < ba) :
    (y / ba) ^ (1 / 6 : ℝ) * (K / ba) ^ (1 / 3 : ℝ) =
      y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ) * (1 / Real.sqrt ba) := by
  rw [Real.div_rpow hy.le hba.le, Real.div_rpow hK hba.le, Real.sqrt_eq_rpow]
  have hba_eq : ba ^ (1 / 6 : ℝ) * ba ^ (1 / 3 : ℝ) = ba ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hba]; norm_num
  calc (y ^ (1 / 6 : ℝ) / ba ^ (1 / 6 : ℝ)) * (K ^ (1 / 3 : ℝ) / ba ^ (1 / 3 : ℝ))
      = (y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ)) / (ba ^ (1 / 6 : ℝ) * ba ^ (1 / 3 : ℝ)) := by ring
    _ = (y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ)) / ba ^ (1 / 2 : ℝ) := by rw [hba_eq]
    _ = y ^ (1 / 6 : ℝ) * K ^ (1 / 3 : ℝ) * (1 / ba ^ (1 / 2 : ℝ)) := by ring

private lemma sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t185
    (K₀ S_max M : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.Ioc K₀ S_max,
      ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ M), f ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Ico (K₀ / a + 1) (S_max / a + 1), f a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
    (fun y _ ↦ ⟨y.1 * y.2, (y.1, y.2)⟩)
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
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
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul ha1).mp (by omega)
    have hS_le : y.1 * y.2 ≤ S_max := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).mp (by omega)
    have hne : y.1 * y.2 ≠ 0 := by omega
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hK_lt, hS_le⟩, ⟨by simp [hne], haM⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    ext <;> simp [hx.2.1.1]
  · simp

private lemma norm_sum_convolved_typeI_band_le_t185
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 1000000 : ℝ))
    (w' : ℕ → ℝ) (hw'_nn : ∀ b : ℕ, 0 ≤ w' b)
    (hw'_le : ∀ b : ℕ, w' b ≤ (b.divisors.card : ℝ) ^ 2)
    {X B_max A_lo A_hi V_cut : ℕ} {y : ℝ}
    (c_a : ℕ → ℝ) (hc_le : ∀ a : ℕ, 1 ≤ a → |c_a a| ≤ 1 + Real.log (X : ℝ))
    (w_r : ℕ → ℝ) (hw_r_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ w_r r)
    (hw_r_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → w_r i ≤ w_r j)
    (hw_r_le : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * X → w_r r ≤ 1 + Real.log (X : ℝ))
    (hX2 : 2 ≤ X) (hXdiff : (48 : ℝ) ≤ (X : ℝ) ^ (10101 / 33200 : ℝ))
    (hB1 : 1 ≤ B_max) (hB_le : (B_max : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ))
    (hA_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ (A_lo : ℝ))
    (hA_lt : A_lo < A_hi)
    (hBA_hi : (B_max : ℝ) * (A_hi : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ))
    (hV1 : 1 ≤ V_cut) (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hy_lo : (X : ℝ) / 4 ≤ y) (hy_hi : y ≤ 2 * (X : ℝ) ^ (3013 / 2825 : ℝ)) :
    ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
      ∑ a ∈ Finset.Icc 1 V_cut, ((χ a * c_a a : ℝ) : ℂ) *
        ∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
          ((w_r r * χ r : ℝ) : ℂ) * Andrica.Vendor.e ((y / ((b * a : ℕ) : ℝ)) / (r : ℝ))‖ ≤
      28800000 * C₀ ^ 2 * (1 + Real.log (X : ℝ)) ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hA_hi_le_X : A_hi ≤ X := by
    have h1 : (A_hi : ℝ) ≤ (B_max : ℝ) * (A_hi : ℝ) := by
      have hB_R : (1 : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hB1
      have hA_nn : (0 : ℝ) ≤ (A_hi : ℝ) := Nat.cast_nonneg A_hi
      nlinarith only [hB_R, hA_nn]
    have h2 : (X : ℝ) ^ (64 / 113 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (64 / 113 : ℝ) ≤ 1)
    exact_mod_cast (h1.trans (hBA_hi.trans h2))
  have hA_hi_add1_le_2X : A_hi + 1 ≤ 2 * X := by omega
  have hB_le_X : B_max ≤ X := by
    have h2 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (15 / 113 : ℝ) ≤ 1)
    exact_mod_cast (hB_le.trans h2)
  have hK64_pos : 0 ≤ (X : ℝ) ^ (64 / 113 : ℝ) := Real.rpow_nonneg hX_pos.le _
  have hinner : ∀ b ∈ (Finset.Icc 1 B_max).filter Odd, ∀ a ∈ Finset.Icc 1 V_cut,
      ‖((χ a * c_a a : ℝ) : ℂ) *
        ∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
          ((w_r r * χ r : ℝ) : ℂ) * Andrica.Vendor.e ((y / ((b * a : ℕ) : ℝ)) / (r : ℝ))‖ ≤
        400000 * L1 ^ 3 *
          ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
            y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
              (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) := by
    intro b hb a ha
    have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have ha_icc := Finset.mem_Icc.mp ha
    have hb1 : 1 ≤ b := hb_icc.1
    have hbB : b ≤ B_max := hb_icc.2
    have ha1 : 1 ≤ a := ha_icc.1
    have haV : a ≤ V_cut := ha_icc.2
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hca : ‖((χ a * c_a a : ℝ) : ℂ)‖ ≤ L1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_abs a)).trans (hc_le a ha1)
    rw [norm_mul]
    have hmul1 : ‖((χ a * c_a a : ℝ) : ℂ)‖ *
        ‖∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
          ((w_r r * χ r : ℝ) : ℂ) * Andrica.Vendor.e ((y / ((b * a : ℕ) : ℝ)) / (r : ℝ))‖ ≤
        L1 * ‖∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
          ((w_r r * χ r : ℝ) : ℂ) * Andrica.Vendor.e ((y / ((b * a : ℕ) : ℝ)) / (r : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hca (norm_nonneg _)
    refine hmul1.trans ?_
    by_cases hAB : A_lo / a + 1 < A_hi / a + 1
    · have hA24 : 24 ≤ A_lo / a + 1 := by
        have ha_hi : (a : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ) :=
          (by exact_mod_cast haV : (a : ℝ) ≤ (V_cut : ℝ)).trans hV_hi
        have hAa_ge : (24 : ℝ) ≤ (A_lo : ℝ) / (a : ℝ) := by
          have h1 : ((X : ℝ) ^ (7 / 16 : ℝ) / 2) / (X : ℝ) ^ (553 / 4150 : ℝ) ≤
              (A_lo : ℝ) / (a : ℝ) :=
            (div_le_div_of_nonneg_left (by positivity) ha_pos ha_hi).trans
              (div_le_div_of_nonneg_right hA_lo ha_pos.le)
          have h2 : ((X : ℝ) ^ (7 / 16 : ℝ) / 2) / (X : ℝ) ^ (553 / 4150 : ℝ) =
              (X : ℝ) ^ (10101 / 33200 : ℝ) / 2 := by
            rw [show ((X : ℝ) ^ (7 / 16 : ℝ) / 2) / (X : ℝ) ^ (553 / 4150 : ℝ) =
                ((X : ℝ) ^ (7 / 16 : ℝ) / (X : ℝ) ^ (553 / 4150 : ℝ)) / 2 by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          linarith only [h1, h2, hXdiff]
        have hlt : A_lo < a * (A_lo / a + 1) := Nat.lt_mul_div_succ A_lo ha1
        have hltR : (A_lo : ℝ) < (a : ℝ) * ((A_lo / a + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hAa_lt : (A_lo : ℝ) / (a : ℝ) < ((A_lo / a + 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ ha_pos).mpr (by rw [mul_comm]; exact hltR)
        exact_mod_cast (lt_of_le_of_lt hAa_ge hAa_lt).le
      have hB_le_2X : A_hi / a + 1 ≤ 2 * X :=
        (Nat.succ_le_succ (Nat.div_le_self A_hi a)).trans hA_hi_add1_le_2X
      have hy_ba_pos : 0 < y / ((b * a : ℕ) : ℝ) := by positivity
      set D_hi : ℝ := (X : ℝ) ^ (64 / 113 : ℝ) / ((b * a : ℕ) : ℝ)
      have hD_hi : ∀ {D' : ℕ}, D' < A_hi / a + 1 → (D' : ℝ) ≤ D_hi := by
        intro D' hD'
        have hD_le : D' ≤ A_hi / a := by omega
        have hDa : D' * a ≤ A_hi := (Nat.le_div_iff_mul_le ha1).mp hD_le
        have hDba : (D' : ℝ) * ((b * a : ℕ) : ℝ) ≤ (B_max : ℝ) * (A_hi : ℝ) := by
          have hbR : (b : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hbB
          have hDaR : (D' : ℝ) * (a : ℝ) ≤ (A_hi : ℝ) := by exact_mod_cast hDa
          push_cast
          calc (D' : ℝ) * ((b : ℝ) * (a : ℝ)) = (b : ℝ) * ((D' : ℝ) * (a : ℝ)) := by ring
            _ ≤ (B_max : ℝ) * (A_hi : ℝ) := mul_le_mul hbR hDaR (by positivity) (by positivity)
        have hmul_le : (D' : ℝ) * ((b * a : ℕ) : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) :=
          hDba.trans hBA_hi
        exact (le_div_iff₀ (by positivity)).mpr hmul_le
      have htype := norm_sum_Ico_dyadic_typeI_t185 hTypeI w_r hw_r_nn hw_r_mono
        hA24 hAB hX2 hB_le_2X (by positivity) hD_hi hy_ba_pos
      have hwB_le : w_r (A_hi / a + 1) ≤ L1 :=
        hw_r_le (A_hi / a + 1) (by omega) hB_le_2X
      have hwB_nn : 0 ≤ w_r (A_hi / a + 1) := hw_r_nn _ (by omega)
      have hD_eq0 : D_hi ^ 2 / (y / ((b * a : ℕ) : ℝ)) =
          (X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) := by
        dsimp [D_hi]
        rw [div_pow, rpow_sq_eq_t185 hX_pos.le]
        norm_num
        push_cast
        field_simp [hb_pos.ne', ha_pos.ne', hy_pos.ne']
      have hD_eq1 : (y / ((b * a : ℕ) : ℝ)) ^ (1 / 6 : ℝ) * D_hi ^ (1 / 3 : ℝ) =
          y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ)) := by
        dsimp [D_hi]
        have heq := weyl_typeI_mul_rpow_eq_t185 hy_pos hK64_pos (by positivity : 0 < ((b * a : ℕ) : ℝ))
        have hX64 : ((X : ℝ) ^ (64 / 113 : ℝ)) ^ (1 / 3 : ℝ) = (X : ℝ) ^ (64 / 339 : ℝ) := by
          rw [← Real.rpow_mul hX_pos.le]; norm_num
        have hsqrt_ba : Real.sqrt ((b * a : ℕ) : ℝ) = Real.sqrt (b : ℝ) * Real.sqrt (a : ℝ) := by
          push_cast; exact Real.sqrt_mul (Nat.cast_nonneg b) (a : ℝ)
        rw [heq, hX64, hsqrt_ba]
        ring
      rw [hD_eq0, hD_eq1] at htype
      calc L1 * ‖∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
            ((w_r r * χ r : ℝ) : ℂ) * Andrica.Vendor.e ((y / ((b * a : ℕ) : ℝ)) / (r : ℝ))‖
          ≤ L1 * (400000 * L1 * w_r (A_hi / a + 1) *
              ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                  (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ)))) :=
            mul_le_mul_of_nonneg_left htype (by positivity)
        _ ≤ L1 * (400000 * L1 * L1 *
              ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                  (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ)))) := by
            gcongr
        _ = 400000 * L1 ^ 3 *
              ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                  (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) := by ring
    · rw [Finset.Ico_eq_empty_of_le (not_lt.mp hAB), Finset.sum_empty, norm_zero, mul_zero]
      positivity
  have htri : ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
      ∑ a ∈ Finset.Icc 1 V_cut, ((χ a * c_a a : ℝ) : ℂ) *
        ∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
          ((w_r r * χ r : ℝ) : ℂ) * Andrica.Vendor.e ((y / ((b * a : ℕ) : ℝ)) / (r : ℝ))‖ ≤
      ∑ b ∈ (Finset.Icc 1 B_max).filter Odd, w' b *
        ∑ a ∈ Finset.Icc 1 V_cut,
          400000 * L1 ^ 3 *
            ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
              y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw'_nn b)]
    refine mul_le_mul_of_nonneg_left ?_ (hw'_nn b)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ hinner b hb a ha)
  have hw'_rpow : ∀ b ∈ Finset.Icc 1 B_max,
      w' b ≤ C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbB : b ≤ B_max := (Finset.mem_Icc.mp hb).2
    have hdiv_b := hdiv_le b hb1
    have hb_le_X : (b : ℝ) ^ (1 / 1000000 : ℝ) ≤ (X : ℝ) ^ (1 / 1000000 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (hbB.trans hB_le_X)) (by norm_num)
    have h1 : (b.divisors.card : ℝ) ≤ C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
      hdiv_b.trans (mul_le_mul_of_nonneg_left hb_le_X (by linarith only [hC₀]))
    have hsq : (b.divisors.card : ℝ) ^ 2 ≤ (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 := by gcongr
    have hsq_eq : (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 = C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
      rw [mul_pow, rpow_sq_eq_t185 hX_pos.le]; norm_num
    exact (hw'_le b).trans (hsq.trans_eq hsq_eq)
  have hsum_a_inv : ∑ a ∈ Finset.Icc 1 V_cut, (1 : ℝ) / (a : ℝ) ≤ 4 * L1 := by
    have h1 := sum_inv_Icc_one_le_t185 hV1
    have hV_le_X : V_cut ≤ X := by
      have h2 : (X : ℝ) ^ (553 / 4150 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (553 / 4150 : ℝ) ≤ 1)
      exact_mod_cast (hV_hi.trans h2)
    have hlogV : Real.log (V_cut : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hV1) (by exact_mod_cast hV_le_X)
    linarith only [h1, hlogV, hL1_ge1]
  have hsum_b_inv : ∑ b ∈ Finset.Icc 1 B_max, (1 : ℝ) / (b : ℝ) ≤ 4 * L1 := by
    have h1 := sum_inv_Icc_one_le_t185 hB1
    have hlogB : Real.log (B_max : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hB1) (by exact_mod_cast hB_le_X)
    linarith only [h1, hlogB, hL1_ge1]
  have hsum_a_sqrt : ∑ a ∈ Finset.Icc 1 V_cut, (1 / Real.sqrt (a : ℝ)) ≤ 2 * (X : ℝ) ^ (553 / 8300 : ℝ) := by
    have h1 := sum_inv_sqrt_le_t185 V_cut
    have h2 : Real.sqrt (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 8300 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have ha : (V_cut : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (553 / 4150 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hV_hi (by norm_num)
      rw [← Real.rpow_mul hX_pos.le] at ha
      norm_num at ha; exact ha
    linarith only [h1, h2]
  have hsum_b_sqrt : ∑ b ∈ Finset.Icc 1 B_max, (1 / Real.sqrt (b : ℝ)) ≤ 2 * (X : ℝ) ^ (15 / 226 : ℝ) := by
    have h1 := sum_inv_sqrt_le_t185 B_max
    have h2 : Real.sqrt (B_max : ℝ) ≤ (X : ℝ) ^ (15 / 226 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have ha : (B_max : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (15 / 113 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hB_le (by norm_num)
      rw [← Real.rpow_mul hX_pos.le] at ha
      norm_num at ha; exact ha
    linarith only [h1, h2]
  have hsum_eval :
      ∑ b ∈ (Finset.Icc 1 B_max).filter Odd, w' b *
        ∑ a ∈ Finset.Icc 1 V_cut,
          400000 * L1 ^ 3 *
            ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
              y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) ≤
      400000 * C₀ ^ 2 * L1 ^ 3 * (X : ℝ) ^ (1 / 500000 : ℝ) *
        (16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) +
          4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) := by
    have hsub_le :
        (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, w' b *
          ∑ a ∈ Finset.Icc 1 V_cut,
            400000 * L1 ^ 3 *
              ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                  (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ)))) ≤
        ∑ b ∈ Finset.Icc 1 B_max, (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) *
          ∑ a ∈ Finset.Icc 1 V_cut,
            400000 * L1 ^ 3 *
              ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                  (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) := by
      have h1 : ∀ b ∈ Finset.Icc 1 B_max,
          w' b * ∑ a ∈ Finset.Icc 1 V_cut,
            400000 * L1 ^ 3 *
              ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
                y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                  (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) ≤
          (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) *
            ∑ a ∈ Finset.Icc 1 V_cut,
              400000 * L1 ^ 3 *
                ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
                  y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                    (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) := by
        intro b hb
        exact mul_le_mul_of_nonneg_right (hw'_rpow b hb) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun b _ _ ↦ mul_nonneg (hw'_nn b) (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans
        (Finset.sum_le_sum h1)
    refine hsub_le.trans ?_
    rw [← Finset.mul_sum]
    have hswap :
        (∑ b ∈ Finset.Icc 1 B_max, ∑ a ∈ Finset.Icc 1 V_cut,
          400000 * L1 ^ 3 *
            ((X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)) +
              y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ)))) =
        400000 * L1 ^ 3 *
          (((X : ℝ) ^ (128 / 113 : ℝ) / y) *
              (∑ b ∈ Finset.Icc 1 B_max, (1 : ℝ) / (b : ℝ)) *
              (∑ a ∈ Finset.Icc 1 V_cut, (1 : ℝ) / (a : ℝ)) +
            y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
              (∑ b ∈ Finset.Icc 1 B_max, 1 / Real.sqrt (b : ℝ)) *
              (∑ a ∈ Finset.Icc 1 V_cut, 1 / Real.sqrt (a : ℝ))) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hs0 : (∑ b ∈ Finset.Icc 1 B_max, ∑ a ∈ Finset.Icc 1 V_cut,
            (X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ))) =
          ((X : ℝ) ^ (128 / 113 : ℝ) / y) *
            (∑ b ∈ Finset.Icc 1 B_max, (1 : ℝ) / (b : ℝ)) *
            (∑ a ∈ Finset.Icc 1 V_cut, (1 : ℝ) / (a : ℝ)) := by
        calc (∑ b ∈ Finset.Icc 1 B_max, ∑ a ∈ Finset.Icc 1 V_cut,
                (X : ℝ) ^ (128 / 113 : ℝ) / (y * (b : ℝ) * (a : ℝ)))
            = ∑ b ∈ Finset.Icc 1 B_max, ∑ a ∈ Finset.Icc 1 V_cut,
                ((X : ℝ) ^ (128 / 113 : ℝ) / y) * ((1 / (b : ℝ)) * (1 / (a : ℝ))) := by
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_; ring
          _ = ((X : ℝ) ^ (128 / 113 : ℝ) / y) *
                ∑ b ∈ Finset.Icc 1 B_max, (1 / (b : ℝ)) * ∑ a ∈ Finset.Icc 1 V_cut, (1 / (a : ℝ)) := by
              simp_rw [← Finset.mul_sum]
          _ = ((X : ℝ) ^ (128 / 113 : ℝ) / y) *
                (∑ b ∈ Finset.Icc 1 B_max, (1 : ℝ) / (b : ℝ)) *
                (∑ a ∈ Finset.Icc 1 V_cut, (1 : ℝ) / (a : ℝ)) := by
              rw [← Finset.sum_mul, mul_assoc]
      have hs1 : (∑ b ∈ Finset.Icc 1 B_max, ∑ a ∈ Finset.Icc 1 V_cut,
            y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
              (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) =
          y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
            (∑ b ∈ Finset.Icc 1 B_max, 1 / Real.sqrt (b : ℝ)) *
            (∑ a ∈ Finset.Icc 1 V_cut, 1 / Real.sqrt (a : ℝ)) := by
        calc (∑ b ∈ Finset.Icc 1 B_max, ∑ a ∈ Finset.Icc 1 V_cut,
                y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                  (1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ)))
            = ∑ b ∈ Finset.Icc 1 B_max, ∑ a ∈ Finset.Icc 1 V_cut,
                (y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ)) *
                  ((1 / Real.sqrt (b : ℝ)) * (1 / Real.sqrt (a : ℝ))) := by
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_; ring
          _ = (y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ)) *
                ∑ b ∈ Finset.Icc 1 B_max, (1 / Real.sqrt (b : ℝ)) *
                  ∑ a ∈ Finset.Icc 1 V_cut, (1 / Real.sqrt (a : ℝ)) := by
              simp_rw [← Finset.mul_sum]
          _ = y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
                (∑ b ∈ Finset.Icc 1 B_max, 1 / Real.sqrt (b : ℝ)) *
                (∑ a ∈ Finset.Icc 1 V_cut, 1 / Real.sqrt (a : ℝ)) := by
              rw [← Finset.sum_mul, mul_assoc]
      rw [hs0, hs1]
    rw [hswap]
    have hterm0 : ((X : ℝ) ^ (128 / 113 : ℝ) / y) *
        (∑ b ∈ Finset.Icc 1 B_max, (1 : ℝ) / (b : ℝ)) *
        (∑ a ∈ Finset.Icc 1 V_cut, (1 : ℝ) / (a : ℝ)) ≤
        16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) := by
      have hm := mul_le_mul hsum_b_inv hsum_a_inv
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (X : ℝ) ^ (128 / 113 : ℝ) / y)
      linarith only [hm', show ((X : ℝ) ^ (128 / 113 : ℝ) / y) * ((4 * L1) * (4 * L1)) =
        16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) by ring]
    have hterm1 : y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
        (∑ b ∈ Finset.Icc 1 B_max, 1 / Real.sqrt (b : ℝ)) *
        (∑ a ∈ Finset.Icc 1 V_cut, 1 / Real.sqrt (a : ℝ)) ≤
        4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) := by
      have hm := mul_le_mul hsum_b_sqrt hsum_a_sqrt
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      have hexp : (X : ℝ) ^ (15 / 226 : ℝ) * (X : ℝ) ^ (553 / 8300 : ℝ) ≤
          (X : ℝ) ^ (553 / 4150 : ℝ) := by
        rw [← Real.rpow_add hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hm2 : (2 * (X : ℝ) ^ (15 / 226 : ℝ)) * (2 * (X : ℝ) ^ (553 / 8300 : ℝ)) ≤
          4 * (X : ℝ) ^ (553 / 4150 : ℝ) := by
        linarith only [hexp]
      have hm' := mul_le_mul_of_nonneg_left (hm.trans hm2)
        (by positivity : 0 ≤ y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ))
      linarith only [hm', show y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
          (4 * (X : ℝ) ^ (553 / 4150 : ℝ)) =
        4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) by ring]
    have hC_nn : 0 ≤ C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) * (400000 * L1 ^ 3) := by positivity
    calc C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) * (400000 * L1 ^ 3 *
          (((X : ℝ) ^ (128 / 113 : ℝ) / y) * (∑ b ∈ Finset.Icc 1 B_max, (1 : ℝ) / (b : ℝ)) *
              (∑ a ∈ Finset.Icc 1 V_cut, (1 : ℝ) / (a : ℝ)) +
            y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
              (∑ b ∈ Finset.Icc 1 B_max, 1 / Real.sqrt (b : ℝ)) *
              (∑ a ∈ Finset.Icc 1 V_cut, 1 / Real.sqrt (a : ℝ))))
        ≤ C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) * (400000 * L1 ^ 3 *
            (16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) +
              4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add hterm0 hterm1) (by positivity))
            (by positivity)
      _ = 400000 * C₀ ^ 2 * L1 ^ 3 * (X : ℝ) ^ (1 / 500000 : ℝ) *
            (16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) +
              4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) := by ring
  have hbr0 : (X : ℝ) ^ (128 / 113 : ℝ) / y ≤ 4 * (X : ℝ) ^ (117191 / 234475 : ℝ) := by
    have h1 : (X : ℝ) ^ (128 / 113 : ℝ) / y ≤ (X : ℝ) ^ (128 / 113 : ℝ) / ((X : ℝ) / 4) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hy_lo
    have h2 : (X : ℝ) ^ (128 / 113 : ℝ) / ((X : ℝ) / 4) = 4 * (X : ℝ) ^ (15 / 113 : ℝ) := by
      rw [show (X : ℝ) ^ (128 / 113 : ℝ) / ((X : ℝ) / 4) =
          4 * ((X : ℝ) ^ (128 / 113 : ℝ) / (X : ℝ) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have h3 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) ^ (117191 / 234475 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    linarith only [h1, h2, h3]
  have hbr1 : y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) ≤
      2 * (X : ℝ) ^ (117191 / 234475 : ℝ) := by
    have hy6 : y ^ (1 / 6 : ℝ) ≤ 2 * (X : ℝ) ^ (3013 / 16950 : ℝ) := by
      have h1 : y ^ (1 / 6 : ℝ) ≤ (2 * (X : ℝ) ^ (3013 / 2825 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hy_pos.le hy_hi (by norm_num)
      have h2 : (2 * (X : ℝ) ^ (3013 / 2825 : ℝ)) ^ (1 / 6 : ℝ) =
          (2 : ℝ) ^ (1 / 6 : ℝ) * ((X : ℝ) ^ (3013 / 2825 : ℝ)) ^ (1 / 6 : ℝ) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _)
      have h2_le : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 6 : ℝ) ≤ 1)
      have h3 : ((X : ℝ) ^ (3013 / 2825 : ℝ)) ^ (1 / 6 : ℝ) = (X : ℝ) ^ (3013 / 16950 : ℝ) := by
        rw [← Real.rpow_mul hX_pos.le]; norm_num
      rw [h2, h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hX_pos.le _))
    have hprod : (X : ℝ) ^ (3013 / 16950 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) =
        (X : ℝ) ^ (117191 / 234475 : ℝ) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have h1 := mul_le_mul_of_nonneg_right hy6
      (by positivity : 0 ≤ (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ))
    linarith only [h1, hprod, show (2 * (X : ℝ) ^ (3013 / 16950 : ℝ)) *
        ((X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) =
      2 * ((X : ℝ) ^ (3013 / 16950 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) *
        (X : ℝ) ^ (553 / 4150 : ℝ)) by ring]
  have h1_le_L12 : (1 : ℝ) ≤ L1 ^ 2 := one_le_pow₀ hL1_ge1
  have hL3_le_L4 : L1 ^ 3 ≤ L1 ^ 4 := pow_le_pow_right₀ hL1_ge1 (by omega)
  have hbr_tot :
      16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) +
        4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) ≤
      72 * L1 ^ 2 * (X : ℝ) ^ (117191 / 234475 : ℝ) := by
    have ht0 : 16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) ≤
        64 * L1 ^ 2 * (X : ℝ) ^ (117191 / 234475 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbr0 (by positivity : 0 ≤ 16 * L1 ^ 2)
      linarith only [this]
    have ht1 : 4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) ≤
        8 * L1 ^ 2 * (X : ℝ) ^ (117191 / 234475 : ℝ) := by
      have hXnn : 0 ≤ (X : ℝ) ^ (117191 / 234475 : ℝ) := Real.rpow_nonneg hX_pos.le _
      have h2 := mul_le_mul_of_nonneg_right h1_le_L12 hXnn
      linarith only [hbr1, h2]
    linarith only [ht0, ht1]
  have hC0_nn : 0 ≤ C₀ ^ 2 := by positivity
  have hX_exp : (X : ℝ) ^ (1 / 500000 : ℝ) * (X : ℝ) ^ (117191 / 234475 : ℝ) =
      (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; ring_nf
  calc ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, _‖
      ≤ 400000 * C₀ ^ 2 * L1 ^ 3 * (X : ℝ) ^ (1 / 500000 : ℝ) *
          (16 * L1 ^ 2 * ((X : ℝ) ^ (128 / 113 : ℝ) / y) +
            4 * y ^ (1 / 6 : ℝ) * (X : ℝ) ^ (64 / 339 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) :=
        htri.trans hsum_eval
    _ ≤ 400000 * C₀ ^ 2 * L1 ^ 3 * (X : ℝ) ^ (1 / 500000 : ℝ) *
          (72 * L1 ^ 2 * (X : ℝ) ^ (117191 / 234475 : ℝ)) := by gcongr
    _ = 28800000 * C₀ ^ 2 * L1 ^ 5 * ((X : ℝ) ^ (1 / 500000 : ℝ) * (X : ℝ) ^ (117191 / 234475 : ℝ)) := by
        ring
    _ = 28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by rw [hX_exp]

private lemma typeII_arith_bound_t185
    {X Q M_in M_out : ℕ} {L1 ε : ℝ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hM_in : 1 ≤ M_in) (hM_out : 5 ≤ M_out) (h_le : M_in ≤ M_out)
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (553 / 4150 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hprod_hi : (M_in : ℝ) * (M_out : ℝ) ≤ 2 * (X : ℝ) ^ (64 / 113 : ℝ))
    (hprod_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ 4 * ((M_in : ℝ) * (M_out : ℝ)))
    (hL1_ge1 : 1 ≤ L1)
    (hlog2Min : 1 + Real.log (2 * (M_in : ℝ)) ≤ 4 * L1)
    (_hε_nn : 0 ≤ ε) (hε_hi : ε ≤ 1 / 100000) :
    ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
      (8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) +
        128 * (M_in : ℝ) * (Q : ℝ) *
          (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
            64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
            800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) *
      (X : ℝ) ^ ε ≤
      12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hMin_pos : (0 : ℝ) < (M_in : ℝ) := by exact_mod_cast hM_in
  have hMout_pos : (0 : ℝ) < (M_out : ℝ) := by exact_mod_cast (by omega : 0 < M_out)
  have hle_R : (M_in : ℝ) ≤ (M_out : ℝ) := by exact_mod_cast h_le
  have hMin_hi : (M_in : ℝ) ≤ 2 * (X : ℝ) ^ (32 / 113 : ℝ) := by
    have hsq1 : (M_in : ℝ) ^ 2 ≤ (M_in : ℝ) * (M_out : ℝ) := by nlinarith only [hle_R, hMin_pos]
    have hsq2 : (M_in : ℝ) ^ 2 ≤ (2 * (X : ℝ) ^ (32 / 113 : ℝ)) ^ 2 := by
      rw [mul_pow, rpow_sq_eq_t185 hX_pos.le]
      norm_num
      have hXnn : 0 ≤ (X : ℝ) ^ (64 / 113 : ℝ) := Real.rpow_nonneg hX_pos.le _
      linarith only [hsq1, hprod_hi, hXnn]
    exact (pow_le_pow_iff_left₀ hMin_pos.le (by positivity) (by norm_num : 2 ≠ 0)).mp hsq2
  have hMout_lo : (X : ℝ) ^ (7 / 32 : ℝ) / 3 ≤ (M_out : ℝ) := by
    have hsq1 : (M_in : ℝ) * (M_out : ℝ) ≤ (M_out : ℝ) ^ 2 := by nlinarith only [hle_R, hMout_pos]
    have hsq2 : ((X : ℝ) ^ (7 / 32 : ℝ) / 3) ^ 2 ≤ (M_out : ℝ) ^ 2 := by
      rw [div_pow, rpow_sq_eq_t185 hX_pos.le]
      norm_num
      linarith only [hprod_lo, hsq1, Real.rpow_nonneg hX_pos.le (7 / 16 : ℝ)]
    exact (pow_le_pow_iff_left₀ (by positivity) hMout_pos.le (by norm_num : 2 ≠ 0)).mp hsq2
  have hterm1 : (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε ≤
      8 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
    have hsq : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 ≤ 4 * (X : ℝ) ^ (128 / 113 : ℝ) := by
      have hmr : (M_out : ℝ) * (M_in : ℝ) ≤ 2 * (X : ℝ) ^ (64 / 113 : ℝ) := by
        rw [mul_comm]; exact hprod_hi
      have h1 : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 ≤ (2 * (X : ℝ) ^ (64 / 113 : ℝ)) ^ 2 := by gcongr
      have h2 : (2 * (X : ℝ) ^ (64 / 113 : ℝ)) ^ 2 = 4 * (X : ℝ) ^ (128 / 113 : ℝ) := by
        rw [mul_pow, rpow_sq_eq_t185 hX_pos.le]; norm_num
      exact h1.trans_eq h2
    have hdiv : ((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ) ≤
        (4 * (X : ℝ) ^ (128 / 113 : ℝ)) / ((X : ℝ) ^ (553 / 4150 : ℝ) / 2) :=
      (div_le_div_of_nonneg_right hsq hQ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_lo)
    have hEq : (4 * (X : ℝ) ^ (128 / 113 : ℝ)) / ((X : ℝ) ^ (553 / 4150 : ℝ) / 2) =
        8 * (X : ℝ) ^ (468711 / 468950 : ℝ) := by
      rw [show (4 * (X : ℝ) ^ (128 / 113 : ℝ)) / ((X : ℝ) ^ (553 / 4150 : ℝ) / 2) =
          8 * ((X : ℝ) ^ (128 / 113 : ℝ) / (X : ℝ) ^ (553 / 4150 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε ≤
        8 * (X : ℝ) ^ (468711 / 468950 + ε : ℝ) := by
      calc (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε
          ≤ (8 * (X : ℝ) ^ (468711 / 468950 : ℝ)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (hdiv.trans hEq.le) (Real.rpow_nonneg hX_pos.le _)
        _ = 8 * ((X : ℝ) ^ (468711 / 468950 : ℝ) * (X : ℝ) ^ ε) := by ring
        _ = 8 * (X : ℝ) ^ (468711 / 468950 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (468711 / 468950 + ε : ℝ) ≤ (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    linarith only [hmul, hpow]
  have hterm2 : (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) * (X : ℝ) ^ ε ≤
      256 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
    have hident : 4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4))) =
        16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ)) := by
      field_simp [hMout_pos.ne', hX_pos.ne']; ring
    rw [hident]
    have hpow3 : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 ≤ 8 * (X : ℝ) ^ (192 / 113 : ℝ) := by
      have h1 : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 ≤ (2 * (X : ℝ) ^ (64 / 113 : ℝ)) ^ 3 := by gcongr
      have h2 : (2 * (X : ℝ) ^ (64 / 113 : ℝ)) ^ 3 = 8 * (X : ℝ) ^ (192 / 113 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (64 / 113 : ℝ)), ← Real.rpow_mul hX_pos.le]
        norm_num
      exact h1.trans_eq h2
    have hnum : ((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ) ≤
        16 * ((X : ℝ) ^ (192 / 113 : ℝ) * (X : ℝ) ^ (32 / 113 : ℝ)) := by
      have h1 := mul_le_mul hpow3 hMin_hi hMin_pos.le (by positivity)
      linarith only [h1]
    have hdiv : (((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ) ≤
        16 * (X : ℝ) ^ (111 / 113 : ℝ) := by
      have h1 : (X : ℝ) ^ (192 / 113 : ℝ) * (X : ℝ) ^ (32 / 113 : ℝ) / (X : ℝ) =
          (X : ℝ) ^ (111 / 113 : ℝ) := by
        rw [← Real.rpow_add hX_pos,
          show (X : ℝ) ^ (192 / 113 + 32 / 113 : ℝ) / (X : ℝ) =
            (X : ℝ) ^ (192 / 113 + 32 / 113 : ℝ) / (X : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hX_pos]
        norm_num
      have h2 := div_le_div_of_nonneg_right hnum hX_pos.le
      linarith only [h2, h1, show 16 * ((X : ℝ) ^ (192 / 113 : ℝ) * (X : ℝ) ^ (32 / 113 : ℝ)) / (X : ℝ) =
        16 * ((X : ℝ) ^ (192 / 113 : ℝ) * (X : ℝ) ^ (32 / 113 : ℝ) / (X : ℝ)) by ring]
    have hmul : (16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ))) * (X : ℝ) ^ ε ≤
        256 * (X : ℝ) ^ (111 / 113 + ε : ℝ) := by
      calc (16 * ((((M_in : ℝ) * (M_out : ℝ)) ^ 3 * (M_in : ℝ)) / (X : ℝ))) * (X : ℝ) ^ ε
          ≤ (16 * (16 * (X : ℝ) ^ (111 / 113 : ℝ))) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num))
              (Real.rpow_nonneg hX_pos.le _)
        _ = 256 * ((X : ℝ) ^ (111 / 113 : ℝ) * (X : ℝ) ^ ε) := by ring
        _ = 256 * (X : ℝ) ^ (111 / 113 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (111 / 113 + ε : ℝ) ≤ (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    linarith only [hmul, hpow]
  have hterm3 : (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε ≤
      3 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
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
        (X : ℝ) ^ (4703 / 4150 : ℝ) / ((X : ℝ) ^ (7 / 32 : ℝ) / 3) :=
      (div_le_div_of_nonneg_right hnum hMout_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hMout_lo)
    have hEq : (X : ℝ) ^ (4703 / 4150 : ℝ) / ((X : ℝ) ^ (7 / 32 : ℝ) / 3) =
        3 * (X : ℝ) ^ (60723 / 66400 : ℝ) := by
      rw [show (X : ℝ) ^ (4703 / 4150 : ℝ) / ((X : ℝ) ^ (7 / 32 : ℝ) / 3) =
          3 * ((X : ℝ) ^ (4703 / 4150 : ℝ) / (X : ℝ) ^ (7 / 32 : ℝ)) by ring,
        ← Real.rpow_sub hX_pos]
      norm_num
    have hmul : (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε ≤
        3 * (X : ℝ) ^ (60723 / 66400 + ε : ℝ) := by
      calc (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε
          ≤ (3 * (X : ℝ) ^ (60723 / 66400 : ℝ)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (hdiv.trans hEq.le) (Real.rpow_nonneg hX_pos.le _)
        _ = 3 * ((X : ℝ) ^ (60723 / 66400 : ℝ) * (X : ℝ) ^ ε) := by ring
        _ = 3 * (X : ℝ) ^ (60723 / 66400 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (60723 / 66400 + ε : ℝ) ≤ (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    linarith only [hmul, hpow]
  have hterm4 : (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
      Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) * (X : ℝ) ^ ε ≤
      2 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
    set W : ℝ := (M_out : ℝ) * (M_in : ℝ) ^ 2
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hsqrt_le_full : Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W) ≤ Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := by
      apply Real.sqrt_le_sqrt; gcongr; linarith only [hX_pos]
    have hW_mul : W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by
      calc W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W)
          = Real.sqrt (W ^ 2) * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := by rw [Real.sqrt_sq hW_pos.le]
        _ = Real.sqrt (W ^ 2 * ((X : ℝ) * (Q : ℝ) / W)) := (Real.sqrt_mul (sq_nonneg W) _).symm
        _ = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := by congr 1; field_simp [hW_pos.ne']
    have hW_le : W ≤ 4 * (X : ℝ) ^ (96 / 113 : ℝ) := by
      have h1 : W = ((M_in : ℝ) * (M_out : ℝ)) * (M_in : ℝ) := by dsimp [W]; ring
      rw [h1]
      have h2 := mul_le_mul hprod_hi hMin_hi hMin_pos.le (by positivity)
      have h3 : (X : ℝ) ^ (64 / 113 : ℝ) * (X : ℝ) ^ (32 / 113 : ℝ) = (X : ℝ) ^ (96 / 113 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      linarith only [h2, h3]
    have hprod_le : W * ((X : ℝ) * (Q : ℝ)) ≤ (2 * (X : ℝ) ^ (929839 / 937900 : ℝ)) ^ 2 := by
      have h1 : W * ((X : ℝ) * (Q : ℝ)) ≤
          4 * (X : ℝ) ^ (96 / 113 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) :=
        mul_le_mul hW_le (mul_le_mul_of_nonneg_left hQ_hi hX_pos.le) (by positivity) (by positivity)
      have h2 : (X : ℝ) ^ (96 / 113 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ)) =
          (X : ℝ) ^ (929839 / 468950 : ℝ) := by
        rw [show (X : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) =
            (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        norm_num
      have h3 : (2 * (X : ℝ) ^ (929839 / 937900 : ℝ)) ^ 2 = 4 * (X : ℝ) ^ (929839 / 468950 : ℝ) := by
        rw [mul_pow, rpow_sq_eq_t185 hX_pos.le]; norm_num
      linarith only [h1, h2, h3]
    have hsqrt_le : W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W) ≤
        2 * (X : ℝ) ^ (929839 / 937900 : ℝ) := by
      calc W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W)
          ≤ W * Real.sqrt ((X : ℝ) * (Q : ℝ) / W) := mul_le_mul_of_nonneg_left hsqrt_le_full hW_pos.le
        _ = Real.sqrt (W * ((X : ℝ) * (Q : ℝ))) := hW_mul
        _ ≤ Real.sqrt ((2 * (X : ℝ) ^ (929839 / 937900 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = 2 * (X : ℝ) ^ (929839 / 937900 : ℝ) := Real.sqrt_sq (by positivity)
    have hmul : (W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W)) * (X : ℝ) ^ ε ≤
        2 * (X : ℝ) ^ (929839 / 937900 + ε : ℝ) := by
      calc (W * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / W)) * (X : ℝ) ^ ε
          ≤ (2 * (X : ℝ) ^ (929839 / 937900 : ℝ)) * (X : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hX_pos.le _)
        _ = 2 * ((X : ℝ) ^ (929839 / 937900 : ℝ) * (X : ℝ) ^ ε) := by ring
        _ = 2 * (X : ℝ) ^ (929839 / 937900 + ε : ℝ) := by rw [← Real.rpow_add hX_pos]
    have hpow : (X : ℝ) ^ (929839 / 937900 + ε : ℝ) ≤ (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_hi])
    linarith only [hmul, hpow]
  have hbr1 :
      ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
        (8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) +
          128 * (M_in : ℝ) * (Q : ℝ) *
            (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
              64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
              800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) ≤
        ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
          (8 * (M_out : ℝ) * (M_in : ℝ) * (4 * L1) +
            128 * (M_in : ℝ) * (Q : ℝ) *
              (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
                800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) := by
    have h1log : 8 * (M_out : ℝ) * (M_in : ℝ) * (1 + Real.log (2 * (M_in : ℝ))) ≤
        8 * (M_out : ℝ) * (M_in : ℝ) * (4 * L1) :=
      mul_le_mul_of_nonneg_left hlog2Min (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add h1log le_rfl) (by positivity)
  have hid :
      ((M_out : ℝ) * (M_in : ℝ) / (Q : ℝ)) *
        (8 * (M_out : ℝ) * (M_in : ℝ) * (4 * L1) +
          128 * (M_in : ℝ) * (Q : ℝ) *
            (32 * (((2 * M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2) / ((X : ℝ) / 4)) +
              64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) ^ 2 * (M_in : ℝ) ^ 2)) +
              800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) =
        32 * L1 * (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) +
          4096 * (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) +
          8192 * (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) +
          102400 * (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) := by
    field_simp [hQ_pos.ne', hMout_pos.ne', hMin_pos.ne', hX_pos.ne']; ring
  have hmul_eps := mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hX_pos.le ε)
  rw [hid] at hmul_eps
  have hdistrib :
      (32 * L1 * (((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) +
          4096 * (4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) +
          8192 * (((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) +
          102400 * (((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2)))) * (X : ℝ) ^ ε =
        32 * L1 * ((((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε) +
          4096 * ((4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) * (X : ℝ) ^ ε) +
          8192 * ((((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε) +
          102400 * ((((M_out : ℝ) * (M_in : ℝ) ^ 2) *
            Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) * (X : ℝ) ^ ε) := by ring
  rw [hdistrib] at hmul_eps
  have hXnn : 0 ≤ (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := Real.rpow_nonneg hX_pos.le _
  have hX_le_L1 : (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) ≤
      L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := le_mul_of_one_le_left hXnn hL1_ge1
  have hterm1_L :
      32 * L1 * ((((M_out : ℝ) * (M_in : ℝ)) ^ 2 / (Q : ℝ)) * (X : ℝ) ^ ε) ≤
        256 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hterm1 (by linarith : 0 ≤ 32 * L1)
    linarith only [this]
  have hterm2_L : 4096 * ((4 * (((M_out : ℝ) * (M_in : ℝ)) ^ 4 / ((M_out : ℝ) * ((X : ℝ) / 4)))) * (X : ℝ) ^ ε) ≤
      1048576 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 4096)
    nlinarith only [h1, hX_le_L1]
  have hterm3_L : 8192 * ((((X : ℝ) / 4) * (Q : ℝ) / (M_out : ℝ)) * (X : ℝ) ^ ε) ≤
      24576 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hterm3 (by norm_num : (0 : ℝ) ≤ 8192)
    nlinarith only [h1, hX_le_L1]
  have hterm4_L : 102400 * ((((M_out : ℝ) * (M_in : ℝ) ^ 2) *
        Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_out : ℝ) * (M_in : ℝ) ^ 2))) * (X : ℝ) ^ ε) ≤
      204800 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hterm4 (by norm_num : (0 : ℝ) ≤ 102400)
    nlinarith only [h1, hX_le_L1]
  have hLX_nn : 0 ≤ L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ) := by positivity
  linarith only [hmul_eps, hterm1_L, hterm2_L, hterm3_L, hterm4_L, hLX_nn]

private noncomputable def typeIIBlockConvolvedZ_t185
    (w' α' β' f_m f_r : ℕ → ℝ) (B_max B₁ M₁ R₁ : ℕ) (X : ℝ) (h : ℕ) : ℂ :=
  ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
    ∑ m ∈ Finset.Ico M₁ (2 * M₁), ((f_m m * α' m : ℝ) : ℂ) *
      ∑ r ∈ Finset.Ico R₁ (2 * R₁), ((f_r r * β' r : ℝ) : ℂ) *
        Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))

private lemma norm_sum_typeII_half_convolved_t185
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 1000000 : ℝ))
    (α β : ℕ → ℝ)
    {X H₀ M_u R₁ Q J2 : ℕ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hH₀ : 1 ≤ H₀) (hM_u5 : 5 ≤ M_u) (hR₁5 : 5 ≤ R₁)
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (553 / 4150 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hQM : Q ≤ M_u) (hQR : Q ≤ R₁)
    (hMR_hi : (M_u : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ (64 / 113 : ℝ))
    (h4MR_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ 4 * ((M_u : ℝ) * (R₁ : ℝ)))
    (hM_u_le : M_u ≤ 4 * X) (hR₁_le : R₁ ≤ X)
    (hα_bd : ∀ u ∈ Finset.Ico M_u (2 * M_u),
      |α u| ≤ 16 * C₀ ^ 4 * (1 + Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ))
    (hβ_bd : ∀ r ∈ Finset.Ico R₁ (2 * R₁), |β r| ≤ (1 + Real.log (X : ℝ)) ^ 2) :
    ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
      (1 / (h : ℝ)) *
        ‖∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
          ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r : ℂ) *
            Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))‖ ≤
      230000 * C₀ ^ 4 * (1 + Real.log (X : ℝ)) ^ 6 *
        (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
  let Z : ℕ → ℂ := fun h ↦
    ∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
      ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r : ℂ) *
        Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))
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
  have hlog2_bound : ∀ {B : ℕ}, 1 ≤ B → B ≤ 4 * X → 1 + Real.log (2 * (B : ℝ)) ≤ 4 * L1 := by
    intro B hB1 hBX
    have h8 : 2 * (B : ℝ) ≤ 8 * (X : ℝ) := by exact_mod_cast (by omega : 2 * B ≤ 8 * X)
    have hle : Real.log (2 * (B : ℝ)) ≤ Real.log (8 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * B)) h8
    have hlog8 : Real.log (8 * (X : ℝ)) = Real.log 8 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) hX_pos.ne'
    have hlog8_le : Real.log 8 ≤ 3 := by
      have h8_eq : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8_eq, Real.log_pow]
      simp only [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    have hlogX_nn' : 0 ≤ Real.log (X : ℝ) := hlogX_nn
    dsimp [L1] at *
    linarith only [hle, hlog8, hlog8_le, hlogX_nn']
  have hK2 : ∀ u ∈ Finset.Ico M_u (2 * M_u), ∀ r ∈ Finset.Ico R₁ (2 * R₁),
      0 < u * r ∧ u * r ≤ 4 * M_u * R₁ := by
    intro u hu r hr
    have hu_mem := Finset.mem_Ico.mp hu
    have hr_mem := Finset.mem_Ico.mp hr
    exact ⟨Nat.mul_pos (by omega) (by omega), by nlinarith only [hu_mem.2, hr_mem.2]⟩
  have hZ_eq : ∀ h : ℕ, Z h =
      ∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
        ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ 0 < u * r ∧ u * r ≤ 4 * M_u * R₁),
          (β r : ℂ) * Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ)) := by
    intro h
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    congr 1
    have hfilt : (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ 0 < u * r ∧ u * r ≤ 4 * M_u * R₁) =
        Finset.Ico R₁ (2 * R₁) := Finset.filter_true_of_mem fun r hr ↦ hK2 u hu r hr
    rw [hfilt]
  rcases le_or_gt R₁ M_u with hRM | hMR
  · have hQ_le_2HR : Q ≤ 2 * H₀ * R₁ := by
      calc Q ≤ R₁ := hQR
        _ = 1 * R₁ := (one_mul R₁).symm
        _ ≤ (2 * H₀) * R₁ := Nat.mul_le_mul_right R₁ (by omega)
    have hdisp := norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
      (H₀ := H₀) (M₁ := M_u) (M₂ := 2 * M_u) (R := R₁) (K₁ := 0) (K₂ := 4 * M_u * R₁) (Q := Q)
      (X := (X : ℝ) / 4) (B_max := L1 ^ 2) α η β
      hH₀ hM_u5 (by omega : M_u ≤ 2 * M_u) le_rfl (by omega : 1 ≤ R₁) hQ1 hQ_le_2HR hX4_pos
      (by positivity) hη_norm hβ_bd
    have hsum_swap :
        ∑ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h =
          ∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
            ∑ h ∈ Finset.Ico H₀ (2 * H₀),
              ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ 0 < u * r ∧ u * r ≤ 4 * M_u * R₁),
                η h * (β r : ℂ) * Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ)) := by
      have hstep : ∀ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h =
          ∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
            ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ 0 < u * r ∧ u * r ≤ 4 * M_u * R₁),
              η h * (β r : ℂ) * Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ)) := by
        intro h _
        rw [hZ_eq h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum]
    set S_norm : ℝ :=
      ‖∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
        ∑ h ∈ Finset.Ico H₀ (2 * H₀),
          ∑ r ∈ (Finset.Ico R₁ (2 * R₁)).filter (fun r ↦ 0 < u * r ∧ u * r ≤ 4 * M_u * R₁),
            η h * (β r : ℂ) * Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))‖
    have hre_le :
        (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) ≤
          (1 / (H₀ : ℝ)) * S_norm := by
      rw [hsum_re]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hsum_swap]; exact Complex.re_le_norm _
    have hA_sum : ∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2 ≤
        256 * C₀ ^ 8 * (M_u : ℝ) * L1 ^ 4 * (X : ℝ) ^ (1 / 125000 : ℝ) := by
      have h1 : ∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2 ≤
          ∑ _u ∈ Finset.Ico M_u (2 * M_u),
            (16 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [← sq_abs (α u)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hα_bd u hu) 2
      have hsq : (16 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ)) ^ 2 =
          256 * C₀ ^ 8 * L1 ^ 4 * (X : ℝ) ^ (1 / 125000 : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, rpow_sq_eq_t185 hX_pos.le]
        norm_num
      rw [Finset.sum_const, Nat.card_Ico, show 2 * M_u - M_u = M_u by omega, nsmul_eq_mul, hsq] at h1
      linarith only [h1]
    have hcancel :
        (1 / (H₀ : ℝ) ^ 2) *
          ((4 * (H₀ : ℝ) * (R₁ : ℝ) / (Q : ℝ)) *
            (∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2) * (L1 ^ 2) ^ 2 *
              (8 * ((2 * M_u - M_u : ℕ) : ℝ) * (H₀ : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
                128 * (H₀ : ℝ) * (R₁ : ℝ) * (Q : ℝ) *
                  (32 * (((2 * M_u : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                    64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_u : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                    800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_u : ℝ) * (R₁ : ℝ) ^ 2))))) =
          (4 * (R₁ : ℝ) / (Q : ℝ)) *
            (∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2) * L1 ^ 4 *
            (8 * (M_u : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
              128 * (R₁ : ℝ) * (Q : ℝ) *
                (32 * (((2 * M_u : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                  64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_u : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
                  800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_u : ℝ) * (R₁ : ℝ) ^ 2)))) := by
      have hM_sub : ((2 * M_u - M_u : ℕ) : ℝ) = (M_u : ℝ) := by
        have : 2 * M_u - M_u = M_u := by omega
        rw [this]
      rw [hM_sub]
      field_simp [hH₀_pos.ne']
    have hinner_nn :
        0 ≤ 8 * (M_u : ℝ) * (R₁ : ℝ) * (1 + Real.log (2 * (R₁ : ℝ))) +
          128 * (R₁ : ℝ) * (Q : ℝ) *
            (32 * (((2 * M_u : ℝ) ^ 2 * (R₁ : ℝ) ^ 2) / ((X : ℝ) / 4)) +
              64 * (((X : ℝ) / 4) * (Q : ℝ) / ((M_u : ℝ) ^ 2 * (R₁ : ℝ) ^ 2)) +
              800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((M_u : ℝ) * (R₁ : ℝ) ^ 2))) := by
      have : 0 ≤ Real.log (2 * (R₁ : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * R₁))
      positivity
    have hpref :
        (4 * (R₁ : ℝ) / (Q : ℝ)) *
            (∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2) * L1 ^ 4 ≤
          1024 * C₀ ^ 8 * L1 ^ 8 * (X : ℝ) ^ (1 / 125000 : ℝ) * ((M_u : ℝ) * (R₁ : ℝ) / (Q : ℝ)) := by
      have h1 : (4 * (R₁ : ℝ) / (Q : ℝ)) * (∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2) ≤
          (4 * (R₁ : ℝ) / (Q : ℝ)) * (256 * C₀ ^ 8 * (M_u : ℝ) * L1 ^ 4 * (X : ℝ) ^ (1 / 125000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hA_sum (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L1 ^ 4)
      linarith only [h2, show (4 * (R₁ : ℝ) / (Q : ℝ)) *
          (256 * C₀ ^ 8 * (M_u : ℝ) * L1 ^ 4 * (X : ℝ) ^ (1 / 125000 : ℝ)) * L1 ^ 4 =
        1024 * C₀ ^ 8 * L1 ^ 8 * (X : ℝ) ^ (1 / 125000 : ℝ) * ((M_u : ℝ) * (R₁ : ℝ) / (Q : ℝ)) by ring]
    have hbr_arith := typeII_arith_bound_t185 (X := X) (Q := Q) (M_in := R₁) (M_out := M_u)
      (L1 := L1) (ε := 1 / 125000) hX1 (by omega) hM_u5 hRM hQ1 hQ_lo hQ_hi
      (by rw [mul_comm]; exact hMR_hi) (by linarith only [h4MR_lo]) hL1_ge1
      (hlog2_bound (by omega) (by omega)) (by norm_num) (by norm_num)
    have hsq_bound : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 ≤
        (230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) ^ 2 := by
      have h1 : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 = (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 := by ring
      rw [h1]
      have h2 : (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 ≤
          (4 * (R₁ : ℝ) / (Q : ℝ)) * (∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2) * L1 ^ 4 * _ := by
        have hcast2M : ((2 * M_u : ℕ) : ℝ) = 2 * (M_u : ℝ) := by push_cast; ring
        rw [hcast2M] at hdisp
        rw [← hcancel]
        exact mul_le_mul_of_nonneg_left hdisp (by positivity)
      have h3 : (4 * (R₁ : ℝ) / (Q : ℝ)) * (∑ u ∈ Finset.Ico M_u (2 * M_u), (α u) ^ 2) * L1 ^ 4 * _ ≤
          1024 * C₀ ^ 8 * L1 ^ 8 * (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
        calc _ ≤ (1024 * C₀ ^ 8 * L1 ^ 8 * (X : ℝ) ^ (1 / 125000 : ℝ) *
                  ((M_u : ℝ) * (R₁ : ℝ) / (Q : ℝ))) * _ :=
                mul_le_mul_of_nonneg_right hpref hinner_nn
          _ = 1024 * C₀ ^ 8 * L1 ^ 8 *
                (((M_u : ℝ) * (R₁ : ℝ) / (Q : ℝ)) * _ * (X : ℝ) ^ (1 / 125000 : ℝ)) := by ring
          _ ≤ 1024 * C₀ ^ 8 * L1 ^ 8 *
                (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) :=
                mul_le_mul_of_nonneg_left hbr_arith (by positivity)
      have h4 : 1024 * C₀ ^ 8 * L1 ^ 8 *
            (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) ≤
          (230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) ^ 2 := by
        have hsq_rhs : (230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) ^ 2 =
            52900000000 * C₀ ^ 8 * (L1 ^ 12 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, rpow_sq_eq_t185 hX_pos.le]
          norm_num; ring
        have hL9_le : L1 ^ 9 ≤ L1 ^ 12 := pow_le_pow_right₀ hL1_ge1 (by omega)
        have hring : 1024 * C₀ ^ 8 * L1 ^ 8 *
              (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) =
            12800000000 * C₀ ^ 8 * (L1 ^ 9 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by ring
        have hCX_nn : 0 ≤ C₀ ^ 8 * (L1 ^ 12 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
          positivity
        have h1 : 12800000000 * C₀ ^ 8 * (L1 ^ 9 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) ≤
            12800000000 * C₀ ^ 8 * (L1 ^ 12 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
          gcongr
        rw [hsq_rhs, hring]
        linarith only [h1, hCX_nn]
      exact h2.trans (h3.trans h4)
    have hnorm_bound : (1 / (H₀ : ℝ)) * S_norm ≤
        230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_bound
    exact hre_le.trans hnorm_bound
  · have hQ_le_2HM : Q ≤ 2 * H₀ * M_u := by
      calc Q ≤ M_u := hQM
        _ = 1 * M_u := (one_mul M_u).symm
        _ ≤ (2 * H₀) * M_u := Nat.mul_le_mul_right M_u (by omega)
    set B_max : ℝ := 16 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ)
    have hdisp := norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le
      (H₀ := H₀) (M₁ := R₁) (M₂ := 2 * R₁) (R := M_u) (K₁ := 0) (K₂ := 4 * M_u * R₁) (Q := Q)
      (X := (X : ℝ) / 4) (B_max := B_max) β η α
      hH₀ hR₁5 (by omega : R₁ ≤ 2 * R₁) le_rfl (by omega : 1 ≤ M_u) hQ1 hQ_le_2HM hX4_pos
      (by dsimp [B_max]; positivity) hη_norm hα_bd
    have hsum_swap :
        ∑ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h =
          ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r : ℂ) *
            ∑ h ∈ Finset.Ico H₀ (2 * H₀),
              ∑ u ∈ (Finset.Ico M_u (2 * M_u)).filter (fun u ↦ 0 < r * u ∧ r * u ≤ 4 * M_u * R₁),
                η h * (α u : ℂ) * Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((r * u : ℕ) : ℝ)) := by
      have hstep : ∀ h ∈ Finset.Ico H₀ (2 * H₀), η h * Z h =
          ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r : ℂ) *
            ∑ u ∈ (Finset.Ico M_u (2 * M_u)).filter (fun u ↦ 0 < r * u ∧ r * u ≤ 4 * M_u * R₁),
              η h * (α u : ℂ) * Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((r * u : ℕ) : ℝ)) := by
        intro h _
        dsimp [Z]
        have hfilt : ∀ r ∈ Finset.Ico R₁ (2 * R₁),
            (Finset.Ico M_u (2 * M_u)).filter (fun u ↦ 0 < r * u ∧ r * u ≤ 4 * M_u * R₁) =
              Finset.Ico M_u (2 * M_u) := by
          intro r hr
          exact Finset.filter_true_of_mem fun u hu ↦ by
            have h1 := hK2 u hu r hr; rwa [mul_comm u r] at h1
        have hswap_ur :
            (∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r : ℂ) *
                Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))) =
            ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r : ℂ) *
              ∑ u ∈ Finset.Ico M_u (2 * M_u), (α u : ℂ) *
                Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((r * u : ℕ) : ℝ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          rw [mul_comm r u]; ring
        rw [hswap_ur, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hfilt r hr, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
    set S_norm : ℝ :=
      ‖∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r : ℂ) *
        ∑ h ∈ Finset.Ico H₀ (2 * H₀),
          ∑ u ∈ (Finset.Ico M_u (2 * M_u)).filter (fun u ↦ 0 < r * u ∧ r * u ≤ 4 * M_u * R₁),
            η h * (α u : ℂ) * Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((r * u : ℕ) : ℝ))‖
    have hre_le :
        (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) * ‖Z h‖) ≤
          (1 / (H₀ : ℝ)) * S_norm := by
      rw [hsum_re]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hsum_swap]; exact Complex.re_le_norm _
    have hB_sum : ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2 ≤ (R₁ : ℝ) * L1 ^ 4 := by
      have h1 : ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2 ≤
          ∑ _r ∈ Finset.Ico R₁ (2 * R₁), (L1 ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [← sq_abs (β r)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hβ_bd r hr) 2
      rw [Finset.sum_const, Nat.card_Ico, show 2 * R₁ - R₁ = R₁ by omega, nsmul_eq_mul] at h1
      linarith only [h1, show (R₁ : ℝ) * (L1 ^ 2) ^ 2 = (R₁ : ℝ) * L1 ^ 4 by ring]
    have hcancel :
        (1 / (H₀ : ℝ) ^ 2) *
          ((4 * (H₀ : ℝ) * (M_u : ℝ) / (Q : ℝ)) *
            (∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2) * B_max ^ 2 *
              (8 * ((2 * R₁ - R₁ : ℕ) : ℝ) * (H₀ : ℝ) * (M_u : ℝ) * (1 + Real.log (2 * (M_u : ℝ))) +
                128 * (H₀ : ℝ) * (M_u : ℝ) * (Q : ℝ) *
                  (32 * (((2 * R₁ : ℝ) ^ 2 * (M_u : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                    64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M_u : ℝ) ^ 2)) +
                    800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M_u : ℝ) ^ 2))))) =
          (4 * (M_u : ℝ) / (Q : ℝ)) *
            (∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2) * B_max ^ 2 *
            (8 * (R₁ : ℝ) * (M_u : ℝ) * (1 + Real.log (2 * (M_u : ℝ))) +
              128 * (M_u : ℝ) * (Q : ℝ) *
                (32 * (((2 * R₁ : ℝ) ^ 2 * (M_u : ℝ) ^ 2) / ((X : ℝ) / 4)) +
                  64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M_u : ℝ) ^ 2)) +
                  800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M_u : ℝ) ^ 2)))) := by
      have hR_sub : ((2 * R₁ - R₁ : ℕ) : ℝ) = (R₁ : ℝ) := by
        have : 2 * R₁ - R₁ = R₁ := by omega
        rw [this]
      rw [hR_sub]
      field_simp [hH₀_pos.ne']
    have hinner_nn :
        0 ≤ 8 * (R₁ : ℝ) * (M_u : ℝ) * (1 + Real.log (2 * (M_u : ℝ))) +
          128 * (M_u : ℝ) * (Q : ℝ) *
            (32 * (((2 * R₁ : ℝ) ^ 2 * (M_u : ℝ) ^ 2) / ((X : ℝ) / 4)) +
              64 * (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) ^ 2 * (M_u : ℝ) ^ 2)) +
              800 * Real.sqrt (((X : ℝ) / 4) * (Q : ℝ) / ((R₁ : ℝ) * (M_u : ℝ) ^ 2))) := by
      have : 0 ≤ Real.log (2 * (M_u : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M_u))
      positivity
    have hB_max_sq : B_max ^ 2 = 256 * C₀ ^ 8 * L1 ^ 4 * (X : ℝ) ^ (1 / 125000 : ℝ) := by
      dsimp [B_max]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, rpow_sq_eq_t185 hX_pos.le]
      norm_num
    have hpref :
        (4 * (M_u : ℝ) / (Q : ℝ)) *
            (∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2) * B_max ^ 2 ≤
          1024 * C₀ ^ 8 * L1 ^ 8 * (X : ℝ) ^ (1 / 125000 : ℝ) * ((R₁ : ℝ) * (M_u : ℝ) / (Q : ℝ)) := by
      have h1 : (4 * (M_u : ℝ) / (Q : ℝ)) * (∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2) ≤
          (4 * (M_u : ℝ) / (Q : ℝ)) * ((R₁ : ℝ) * L1 ^ 4) :=
        mul_le_mul_of_nonneg_left hB_sum (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg B_max)
      exact h2.trans_eq (by rw [hB_max_sq]; ring)
    have hbr_arith := typeII_arith_bound_t185 (X := X) (Q := Q) (M_in := M_u) (M_out := R₁)
      (L1 := L1) (ε := 1 / 125000) hX1 (by omega) hR₁5 hMR.le hQ1 hQ_lo hQ_hi
      hMR_hi h4MR_lo hL1_ge1 (hlog2_bound (by omega) hM_u_le) (by norm_num) (by norm_num)
    have hsq_bound : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 ≤
        (230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) ^ 2 := by
      have h1 : ((1 / (H₀ : ℝ)) * S_norm) ^ 2 = (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 := by ring
      rw [h1]
      have h2 : (1 / (H₀ : ℝ) ^ 2) * S_norm ^ 2 ≤
          (4 * (M_u : ℝ) / (Q : ℝ)) * (∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2) * B_max ^ 2 * _ := by
        have hcast2R : ((2 * R₁ : ℕ) : ℝ) = 2 * (R₁ : ℝ) := by push_cast; ring
        rw [hcast2R] at hdisp
        rw [← hcancel]
        exact mul_le_mul_of_nonneg_left hdisp (by positivity)
      have h3 : (4 * (M_u : ℝ) / (Q : ℝ)) * (∑ r ∈ Finset.Ico R₁ (2 * R₁), (β r) ^ 2) * B_max ^ 2 * _ ≤
          1024 * C₀ ^ 8 * L1 ^ 8 * (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
        calc _ ≤ (1024 * C₀ ^ 8 * L1 ^ 8 * (X : ℝ) ^ (1 / 125000 : ℝ) *
                  ((R₁ : ℝ) * (M_u : ℝ) / (Q : ℝ))) * _ :=
                mul_le_mul_of_nonneg_right hpref hinner_nn
          _ = 1024 * C₀ ^ 8 * L1 ^ 8 *
                (((R₁ : ℝ) * (M_u : ℝ) / (Q : ℝ)) * _ * (X : ℝ) ^ (1 / 125000 : ℝ)) := by ring
          _ ≤ 1024 * C₀ ^ 8 * L1 ^ 8 *
                (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) :=
                mul_le_mul_of_nonneg_left hbr_arith (by positivity)
      have h4 : 1024 * C₀ ^ 8 * L1 ^ 8 *
            (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) ≤
          (230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) ^ 2 := by
        have hsq_rhs : (230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) ^ 2 =
            52900000000 * C₀ ^ 8 * (L1 ^ 12 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, rpow_sq_eq_t185 hX_pos.le]
          norm_num; ring
        have hL9_le : L1 ^ 9 ≤ L1 ^ 12 := pow_le_pow_right₀ hL1_ge1 (by omega)
        have hring : 1024 * C₀ ^ 8 * L1 ^ 8 *
              (12500000 * L1 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) =
            12800000000 * C₀ ^ 8 * (L1 ^ 9 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by ring
        have hCX_nn : 0 ≤ C₀ ^ 8 * (L1 ^ 12 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
          positivity
        have h1 : 12800000000 * C₀ ^ 8 * (L1 ^ 9 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) ≤
            12800000000 * C₀ ^ 8 * (L1 ^ 12 * (X : ℝ) ^ (468711 / 468950 + 1 / 100000 : ℝ)) := by
          gcongr
        rw [hsq_rhs, hring]
        linarith only [h1, hCX_nn]
      exact h2.trans (h3.trans h4)
    have hnorm_bound : (1 / (H₀ : ℝ)) * S_norm ≤
        230000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq_bound
    exact hre_le.trans hnorm_bound

private lemma norm_sum_typeII_block_convolved_t185
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 1000000 : ℝ))
    (w' α' β' f_m f_r : ℕ → ℝ)
    (hw'_nn : ∀ b : ℕ, 0 ≤ w' b) (hw'_le : ∀ b : ℕ, w' b ≤ (b.divisors.card : ℝ) ^ 2)
    {X H₀ B_max B₁ M₁ R₁ A_lo A_hi Q J2 : ℕ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ))
    (hH₀ : 1 ≤ H₀) (hB₁1 : 1 ≤ B₁) (hM₁5 : 5 ≤ M₁) (hR₁5 : 5 ≤ R₁)
    (hB_hi : (B_max : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ))
    (hA_hi_le : A_hi ≤ X) (hBA_hi : (B_max : ℝ) * (A_hi : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ))
    (hA_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ (A_lo : ℝ))
    (hMR_hi : M₁ * R₁ ≤ A_hi) (h4MR_lo : A_lo < 4 * M₁ * R₁)
    (hQ1 : 1 ≤ Q) (hQ_lo : (X : ℝ) ^ (553 / 4150 : ℝ) / 2 ≤ (Q : ℝ))
    (hQ_hi : (Q : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hQM : Q ≤ M₁) (hQR : Q ≤ R₁)
    (hfm_bd : ∀ m ∈ Finset.Ico M₁ (2 * M₁), |f_m m| ≤ 1 + Real.log (X : ℝ))
    (hfr_bd : ∀ r ∈ Finset.Ico R₁ (2 * R₁), |f_r r| ≤ 1 + Real.log (X : ℝ))
    (hα_bd : ∀ m ∈ Finset.Ico M₁ (2 * M₁), |α' m| ≤ (m.divisors.card : ℝ) * (1 + Real.log (X : ℝ)))
    (hβ_bd : ∀ r ∈ Finset.Ico R₁ (2 * R₁), |β' r| ≤ 1 + Real.log (X : ℝ)) :
    ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
      (1 / (h : ℝ)) * ‖typeIIBlockConvolvedZ_t185 w' α' β' f_m f_r B_max B₁ M₁ R₁ (X : ℝ) h‖ ≤
      460000 * C₀ ^ 4 * (1 + Real.log (X : ℝ)) ^ 6 *
        (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  by_cases hB₁_le : B₁ ≤ B_max
  · set B_blk : Finset ℕ := (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b)
    let α_u : ℕ → ℝ := fun u ↦
      ∑ b ∈ B_blk.filter (fun b ↦ b ∣ u ∧ u / b ∈ Finset.Ico M₁ (2 * M₁)),
        w' b * f_m (u / b) * α' (u / b)
    let β_v : ℕ → ℝ := fun r ↦ f_r r * β' r
    have hZ_eq : ∀ h : ℕ, typeIIBlockConvolvedZ_t185 w' α' β' f_m f_r B_max B₁ M₁ R₁ (X : ℝ) h =
        ∑ u ∈ Finset.Ico (B₁ * M₁) (4 * B₁ * M₁), (α_u u : ℂ) *
          ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
            Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ)) := by
      intro h
      unfold typeIIBlockConvolvedZ_t185
      have h1 :
          (∑ b ∈ B_blk, (w' b : ℂ) * ∑ m ∈ Finset.Ico M₁ (2 * M₁), ((f_m m * α' m : ℝ) : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁), ((f_r r * β' r : ℝ) : ℂ) *
              Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
          ∑ bm ∈ B_blk ×ˢ Finset.Ico M₁ (2 * M₁),
            ((w' bm.1 * f_m bm.2 * α' bm.2 : ℝ) : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
                Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / (((bm.1 * bm.2) * r : ℕ) : ℝ)) := by
        symm
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← mul_assoc]
        congr 1
        push_cast; ring
      have h2 :
          (∑ u ∈ Finset.Ico (B₁ * M₁) (4 * B₁ * M₁), (α_u u : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
              Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))) =
          ∑ ub ∈ (Finset.Ico (B₁ * M₁) (4 * B₁ * M₁)).sigma
              (fun u ↦ B_blk.filter (fun b ↦ b ∣ u ∧ u / b ∈ Finset.Ico M₁ (2 * M₁))),
            ((w' ub.2 * f_m (ub.1 / ub.2) * α' (ub.1 / ub.2) : ℝ) : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
                Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((ub.1 * r : ℕ) : ℝ)) := by
        symm
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [α_u]
        rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [h1, h2]
      refine Finset.sum_bij'
        (fun bm _ ↦ ⟨bm.1 * bm.2, bm.1⟩)
        (fun ub _ ↦ (ub.2, ub.1 / ub.2))
        (fun bm hbm ↦ ?_) (fun ub hub ↦ ?_) (fun bm hbm ↦ ?_) (fun ub hub ↦ ?_) (fun bm hbm ↦ ?_)
      · simp only [Finset.mem_product, Finset.mem_Ico, B_blk, Finset.mem_filter] at hbm
        rcases hbm with ⟨⟨⟨hb1, hb2⟩, hbB, hbo⟩, ⟨hm1, hm2⟩⟩
        have hb_pos : 0 < bm.1 := by omega
        have hbm_lo : B₁ * M₁ ≤ bm.1 * bm.2 := Nat.mul_le_mul hb1 hm1
        have hbm_hi : bm.1 * bm.2 < 4 * B₁ * M₁ := by nlinarith only [hb2, hm2]
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, B_blk]
        refine ⟨⟨hbm_lo, hbm_hi⟩, ⟨⟨⟨hb1, hb2⟩, hbB, hbo⟩, dvd_mul_right bm.1 bm.2, ?_⟩⟩
        rw [Nat.mul_div_right bm.2 hb_pos]
        exact ⟨hm1, hm2⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, B_blk] at hub
        rcases hub with ⟨_, ⟨hb_mem, _, hdiv_mem⟩⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hb_mem.1, hb_mem.2⟩,
            Finset.mem_Ico.mpr hdiv_mem⟩
      · simp only [Finset.mem_product, Finset.mem_Ico, B_blk, Finset.mem_filter] at hbm
        have hb_pos : 0 < bm.1 := by omega
        ext <;> simp [Nat.mul_div_right bm.2 hb_pos]
      · simp only [Finset.mem_sigma, Finset.mem_filter] at hub
        ext
        · exact Nat.mul_div_cancel' hub.2.2.1
        · rfl
      · simp only [Finset.mem_product, Finset.mem_Ico, B_blk, Finset.mem_filter] at hbm
        have hb_pos : 0 < bm.1 := by omega
        rw [Nat.mul_div_right bm.2 hb_pos]
    have hsplit_u : ∀ h : ℕ,
        ‖typeIIBlockConvolvedZ_t185 w' α' β' f_m f_r B_max B₁ M₁ R₁ (X : ℝ) h‖ ≤
          ‖∑ u ∈ Finset.Ico (B₁ * M₁) (2 * (B₁ * M₁)), (α_u u : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
              Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))‖ +
          ‖∑ u ∈ Finset.Ico (2 * B₁ * M₁) (2 * (2 * B₁ * M₁)), (α_u u : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
              Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))‖ := by
      intro h
      rw [hZ_eq h]
      have h1 : B₁ * M₁ ≤ 2 * (B₁ * M₁) := Nat.le_mul_of_pos_left _ (by norm_num)
      have h2 : 2 * (B₁ * M₁) ≤ 4 * B₁ * M₁ := by
        rw [show 4 * B₁ * M₁ = 2 * (2 * (B₁ * M₁)) by ring]
        exact Nat.le_mul_of_pos_left _ (by norm_num)
      have hcon := Finset.sum_Ico_consecutive
        (fun u ↦ (α_u u : ℂ) * ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
          Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))) h1 h2
      rw [← hcon, show 2 * (B₁ * M₁) = 2 * B₁ * M₁ by ring,
        show 4 * B₁ * M₁ = 2 * (2 * B₁ * M₁) by ring]
      exact norm_add_le _ _
    have hB_le_X : B_max ≤ X := by
      have h2 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (15 / 113 : ℝ) ≤ 1)
      exact_mod_cast (hB_hi.trans h2)
    have hR₁_le_X : R₁ ≤ X :=
      (Nat.le_mul_of_pos_left R₁ (by omega : 0 < M₁)).trans (hMR_hi.trans hA_hi_le)
    have hM₁_le_X : M₁ ≤ X :=
      (Nat.le_mul_of_pos_right M₁ (by omega : 0 < R₁)).trans (hMR_hi.trans hA_hi_le)
    have hBA_le_X : B_max * A_hi ≤ X := by
      have h2 : (X : ℝ) ^ (64 / 113 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (64 / 113 : ℝ) ≤ 1)
      exact_mod_cast (hBA_hi.trans h2)
    have hB₁M₁_le_X : B₁ * M₁ ≤ X := by
      have h1 : M₁ ≤ A_hi := (Nat.le_mul_of_pos_right M₁ (by omega : 0 < R₁)).trans hMR_hi
      exact (Nat.mul_le_mul hB₁_le h1).trans hBA_le_X
    have hα_u_bd : ∀ u ∈ Finset.Ico (B₁ * M₁) (4 * B₁ * M₁),
        |α_u u| ≤ 16 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) := by
      intro u hu
      have hu_mem := Finset.mem_Ico.mp hu
      have hu1 : 1 ≤ u := by
        have : 1 ≤ B₁ * M₁ := Nat.mul_pos hB₁1 (by omega)
        omega
      have hu_le_4X : u ≤ 4 * X := by
        have h4eq : 4 * B₁ * M₁ = 4 * (B₁ * M₁) := by ring
        omega
      have hdiv_u : (u.divisors.card : ℝ) ≤ 4 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
        have h1 := hdiv_le u hu1
        have h2 : (u : ℝ) ^ (1 / 1000000 : ℝ) ≤ (4 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu_le_4X) (by norm_num)
        have h3 : (4 * (X : ℝ)) ^ (1 / 1000000 : ℝ) =
            (4 : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
          Real.mul_rpow (by norm_num) hX_pos.le
        have h4 : (4 : ℝ) ^ (1 / 1000000 : ℝ) ≤ 4 := by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 / 1000000 : ℝ) ≤ 1)
        have h5 : (u : ℝ) ^ (1 / 1000000 : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
          rw [h3] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hX_pos.le _))
        calc (u.divisors.card : ℝ) ≤ C₀ * (u : ℝ) ^ (1 / 1000000 : ℝ) := h1
          _ ≤ C₀ * (4 * (X : ℝ) ^ (1 / 1000000 : ℝ)) :=
              mul_le_mul_of_nonneg_left h5 (by linarith only [hC₀])
          _ = 4 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by ring
      have hpow4 : (u.divisors.card : ℝ) ^ 4 ≤ 256 * C₀ ^ 4 * (X : ℝ) ^ (1 / 250000 : ℝ) := by
        have h1 : (u.divisors.card : ℝ) ^ 4 ≤ (4 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 4 := by
          gcongr
        have h2 : (4 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 4 =
            256 * C₀ ^ 4 * (X : ℝ) ^ (1 / 250000 : ℝ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 1000000 : ℝ)),
            ← Real.rpow_mul hX_pos.le]
          norm_num
        exact h1.trans_eq h2
      -- Actually even simpler: we get (256 : ℝ) -> wait! `hdiv_u` gives `4^(1/1000000) ≤ 2`! Let's use `2`:
      have h2_le : (4 : ℝ) ^ (1 / 1000000 : ℝ) ≤ 2 := by
        have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4_eq, ← Real.rpow_mul (by norm_num)]
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) * (1 / 1000000 : ℝ) ≤ 1)
      have hdiv_u2 : (u.divisors.card : ℝ) ≤ 2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
        have h1 := hdiv_le u hu1
        have h2 : (u : ℝ) ^ (1 / 1000000 : ℝ) ≤ (4 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu_le_4X) (by norm_num)
        have h3 : (4 * (X : ℝ)) ^ (1 / 1000000 : ℝ) =
            (4 : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
          Real.mul_rpow (by norm_num) hX_pos.le
        have h5 : (u : ℝ) ^ (1 / 1000000 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
          rw [h3] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hX_pos.le _))
        calc (u.divisors.card : ℝ) ≤ C₀ * (u : ℝ) ^ (1 / 1000000 : ℝ) := h1
          _ ≤ C₀ * (2 * (X : ℝ) ^ (1 / 1000000 : ℝ)) :=
              mul_le_mul_of_nonneg_left h5 (by linarith only [hC₀])
          _ = 2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by ring
      have hpow4_2 : (u.divisors.card : ℝ) ^ 4 ≤ 16 * C₀ ^ 4 * (X : ℝ) ^ (1 / 250000 : ℝ) := by
        have h1 : (u.divisors.card : ℝ) ^ 4 ≤ (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 4 := by
          gcongr
        have h2 : (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 4 =
            16 * C₀ ^ 4 * (X : ℝ) ^ (1 / 250000 : ℝ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 1000000 : ℝ)),
            ← Real.rpow_mul hX_pos.le]
          norm_num
        exact h1.trans_eq h2
      have hsum_abs : |α_u u| ≤ (u.divisors.card : ℝ) ^ 4 * L1 ^ 2 := by
        dsimp [α_u]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ b ∈ B_blk.filter (fun b ↦ b ∣ u ∧ u / b ∈ Finset.Ico M₁ (2 * M₁)),
            |w' b * f_m (u / b) * α' (u / b)| ≤ (u.divisors.card : ℝ) ^ 3 * L1 ^ 2 := by
          intro b hb
          have hb_mem := (Finset.mem_filter.mp hb).2
          have hbu : b ∣ u := hb_mem.1
          have hqu : u / b ∣ u := Nat.div_dvd_of_dvd hbu
          have hsub_b : b.divisors ⊆ u.divisors := Nat.divisors_subset_of_dvd (by omega) hbu
          have hsub_q : (u / b).divisors ⊆ u.divisors := Nat.divisors_subset_of_dvd (by omega) hqu
          have hcb : (b.divisors.card : ℝ) ≤ (u.divisors.card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub_b
          have hcq : ((u / b).divisors.card : ℝ) ≤ (u.divisors.card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub_q
          have hw_b : |w' b| ≤ (u.divisors.card : ℝ) ^ 2 := by
            rw [abs_of_nonneg (hw'_nn b)]
            exact (hw'_le b).trans (by gcongr)
          have hfm_b : |f_m (u / b)| ≤ L1 := hfm_bd (u / b) hb_mem.2
          have hα_b : |α' (u / b)| ≤ (u.divisors.card : ℝ) * L1 :=
            (hα_bd (u / b) hb_mem.2).trans (mul_le_mul_of_nonneg_right hcq (by positivity : 0 ≤ L1))
          rw [abs_mul, abs_mul]
          calc |w' b| * |f_m (u / b)| * |α' (u / b)|
              ≤ (u.divisors.card : ℝ) ^ 2 * L1 * ((u.divisors.card : ℝ) * L1) :=
                mul_le_mul (mul_le_mul hw_b hfm_b (abs_nonneg _) (by positivity))
                  hα_b (abs_nonneg _) (by positivity)
            _ = (u.divisors.card : ℝ) ^ 3 * L1 ^ 2 := by ring
        have hsub : B_blk.filter (fun b ↦ b ∣ u ∧ u / b ∈ Finset.Ico M₁ (2 * M₁)) ⊆ u.divisors := by
          intro b hb
          exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hb).2.1, by omega⟩
        calc ∑ b ∈ B_blk.filter (fun b ↦ b ∣ u ∧ u / b ∈ Finset.Ico M₁ (2 * M₁)),
                |w' b * f_m (u / b) * α' (u / b)|
            ≤ ∑ _b ∈ B_blk.filter (fun b ↦ b ∣ u ∧ u / b ∈ Finset.Ico M₁ (2 * M₁)),
                (u.divisors.card : ℝ) ^ 3 * L1 ^ 2 := Finset.sum_le_sum hpt
          _ ≤ ∑ _b ∈ u.divisors, (u.divisors.card : ℝ) ^ 3 * L1 ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
          _ = (u.divisors.card : ℝ) * ((u.divisors.card : ℝ) ^ 3 * L1 ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (u.divisors.card : ℝ) ^ 4 * L1 ^ 2 := by ring
      calc |α_u u| ≤ (u.divisors.card : ℝ) ^ 4 * L1 ^ 2 := hsum_abs
        _ ≤ (16 * C₀ ^ 4 * (X : ℝ) ^ (1 / 250000 : ℝ)) * L1 ^ 2 :=
            mul_le_mul_of_nonneg_right hpow4_2 (sq_nonneg L1)
        _ = 16 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) := by ring
    have hβ_v_bd : ∀ r ∈ Finset.Ico R₁ (2 * R₁), |β_v r| ≤ L1 ^ 2 := by
      intro r hr
      dsimp [β_v]; rw [abs_mul]
      have h1 : |f_r r| ≤ L1 := hfr_bd r hr
      have h2 : |β' r| ≤ L1 := hβ_bd r hr
      have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : 0 ≤ L1)
      linarith only [h3, show L1 * L1 = L1 ^ 2 by ring]
    have hMR₁_hi : ((B₁ * M₁ : ℕ) : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ (64 / 113 : ℝ) := by
      have h1 : (B₁ : ℝ) * (M₁ : ℝ) * (R₁ : ℝ) ≤ (B_max : ℝ) * (A_hi : ℝ) := by
        have hB : (B₁ : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hB₁_le
        have hMR' : (M₁ : ℝ) * (R₁ : ℝ) ≤ (A_hi : ℝ) := by exact_mod_cast hMR_hi
        calc (B₁ : ℝ) * (M₁ : ℝ) * (R₁ : ℝ) = (B₁ : ℝ) * ((M₁ : ℝ) * (R₁ : ℝ)) := by ring
          _ ≤ (B_max : ℝ) * (A_hi : ℝ) := mul_le_mul hB hMR' (by positivity) (by positivity)
      have h2 : (B_max : ℝ) * (A_hi : ℝ) ≤ 2 * (X : ℝ) ^ (64 / 113 : ℝ) := by
        linarith only [hBA_hi, Real.rpow_nonneg hX_pos.le (64 / 113 : ℝ)]
      push_cast; exact h1.trans h2
    have h2MR₁_hi : ((2 * B₁ * M₁ : ℕ) : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ (64 / 113 : ℝ) := by
      have h1 : (2 * (B₁ : ℝ) * (M₁ : ℝ)) * (R₁ : ℝ) = 2 * ((B₁ : ℝ) * (M₁ : ℝ) * (R₁ : ℝ)) := by ring
      have h2 : (B₁ : ℝ) * (M₁ : ℝ) * (R₁ : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) := by
        have hB : (B₁ : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hB₁_le
        have hMR' : (M₁ : ℝ) * (R₁ : ℝ) ≤ (A_hi : ℝ) := by exact_mod_cast hMR_hi
        exact (mul_le_mul hB hMR' (by positivity) (by positivity)).trans' (by linarith only) |>.trans hBA_hi
      push_cast; rw [h1]; linarith only [h2]
    have h4MR₁_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ 4 * (((B₁ * M₁ : ℕ) : ℝ) * (R₁ : ℝ)) := by
      have h1 : (A_lo : ℝ) < ((4 * M₁ * R₁ : ℕ) : ℝ) := by exact_mod_cast h4MR_lo
      have h2 : ((4 * M₁ * R₁ : ℕ) : ℝ) ≤ 4 * (((B₁ * M₁ : ℕ) : ℝ) * (R₁ : ℝ)) := by
        have hnat : 4 * M₁ * R₁ ≤ 4 * (B₁ * M₁ * R₁) := by
          have : M₁ ≤ B₁ * M₁ := Nat.le_mul_of_pos_left M₁ hB₁1
          nlinarith only [this]
        exact_mod_cast hnat
      linarith only [hA_lo, h1, h2]
    have h4_2MR₁_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ 4 * (((2 * B₁ * M₁ : ℕ) : ℝ) * (R₁ : ℝ)) := by
      have h1 : 4 * (((B₁ * M₁ : ℕ) : ℝ) * (R₁ : ℝ)) ≤ 4 * (((2 * B₁ * M₁ : ℕ) : ℝ) * (R₁ : ℝ)) := by
        have : B₁ * M₁ ≤ 2 * B₁ * M₁ := by
          rw [show 2 * B₁ * M₁ = 2 * (B₁ * M₁) by ring]
          exact Nat.le_mul_of_pos_left _ (by norm_num)
        gcongr
      exact h4MR₁_lo.trans h1
    have hhalf1 := norm_sum_typeII_half_convolved_t185 hC₀ hdiv_le α_u β_v
      (X := X) (H₀ := H₀) (M_u := B₁ * M₁) (R₁ := R₁) (Q := Q) (J2 := J2)
      hX1 hH₀ (by nlinarith only [hB₁1, hM₁5]) hR₁5 hQ1 hQ_lo hQ_hi
      (le_trans hQM (Nat.le_mul_of_pos_left M₁ hB₁1)) hQR hMR₁_hi h4MR₁_lo
      (by omega) hR₁_le_X
      (fun u hu ↦ hα_u_bd u (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hu).1, by
        have hlt := (Finset.mem_Ico.mp hu).2
        have hle : 2 * (B₁ * M₁) ≤ 4 * B₁ * M₁ := by
          rw [show 4 * B₁ * M₁ = 2 * (2 * (B₁ * M₁)) by ring]
          exact Nat.le_mul_of_pos_left _ (by norm_num)
        omega⟩))
      hβ_v_bd
    have hhalf2 := norm_sum_typeII_half_convolved_t185 hC₀ hdiv_le α_u β_v
      (X := X) (H₀ := H₀) (M_u := 2 * B₁ * M₁) (R₁ := R₁) (Q := Q) (J2 := J2)
      hX1 hH₀ (by nlinarith only [hB₁1, hM₁5]) hR₁5 hQ1 hQ_lo hQ_hi
      (le_trans hQM (by nlinarith only [hB₁1]))
      hQR h2MR₁_hi h4_2MR₁_lo
      (by have h2eq : 2 * B₁ * M₁ = 2 * (B₁ * M₁) := by ring; omega) hR₁_le_X
      (fun u hu ↦ hα_u_bd u (Finset.mem_Ico.mpr ⟨by
        have := (Finset.mem_Ico.mp hu).1; nlinarith only [this],
        by have := (Finset.mem_Ico.mp hu).2; nlinarith only [this]⟩))
      hβ_v_bd
    have hsum_le :
        (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
          (1 / (h : ℝ)) * ‖typeIIBlockConvolvedZ_t185 w' α' β' f_m f_r B_max B₁ M₁ R₁ (X : ℝ) h‖) ≤
        (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
          (1 / (h : ℝ)) * ‖∑ u ∈ Finset.Ico (B₁ * M₁) (2 * (B₁ * M₁)), (α_u u : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
              Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))‖) +
        (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
          (1 / (h : ℝ)) * ‖∑ u ∈ Finset.Ico (2 * B₁ * M₁) (2 * (2 * B₁ * M₁)), (α_u u : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁), (β_v r : ℂ) *
              Andrica.Vendor.e ((X : ℝ) / 4 * (h : ℝ) / ((u * r : ℕ) : ℝ))‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hsplit_u h) (by positivity : 0 ≤ (1 / (h : ℝ)))
      linarith only [this]
    linarith only [hsum_le, hhalf1, hhalf2]
  · have hZ0 : ∀ h : ℕ, typeIIBlockConvolvedZ_t185 w' α' β' f_m f_r B_max B₁ M₁ R₁ (X : ℝ) h = 0 := by
      intro h
      unfold typeIIBlockConvolvedZ_t185
      have hemp : (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb hP
        have := (Finset.mem_Ico.mp hb).1
        omega
      rw [hemp, Finset.sum_empty]
    have hsum0 : ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
        (1 / (h : ℝ)) * ‖typeIIBlockConvolvedZ_t185 w' α' β' f_m f_r B_max B₁ M₁ R₁ (X : ℝ) h‖ = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by rw [hZ0 h, norm_zero, mul_zero]
    rw [hsum0]
    have hC0_nn : 0 ≤ C₀ := by linarith only [hC₀]
    positivity

private lemma typeII_block_const_mul_t185
    (w' α' β' fm fr : ℕ → ℝ) (B_max B₁ M₁ R₁ h : ℕ) (X c : ℝ) :
    (c : ℂ) * typeIIBlockConvolvedZ_t185 w' α' β' fm fr B_max B₁ M₁ R₁ X h =
      ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
        ∑ m ∈ Finset.Ico M₁ (2 * M₁),
          ∑ r ∈ Finset.Ico R₁ (2 * R₁),
            ((c * (fm m * fr r) * β' r * w' b * α' m : ℝ) : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
  unfold typeIIBlockConvolvedZ_t185
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast; ring

private lemma typeII_block_sum_val_t185
    (w' α' β' : ℕ → ℝ) (val : ℕ → ℕ → ℝ) (B_max B₁ M₁ R₁ h : ℕ) (X : ℝ) :
    (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
      ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
        ∑ r ∈ Finset.Ico R₁ (2 * R₁),
          (val m r * β' r : ℂ) *
          Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
      ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
        ∑ m ∈ Finset.Ico M₁ (2 * M₁),
          ∑ r ∈ Finset.Ico R₁ (2 * R₁),
            ((val m r * β' r * w' b * α' m : ℝ) : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast; ring

private lemma typeII_indApprox_norm_comb_t185
    (Zof : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℂ)
    (H_set : Finset ℕ) (J_cut : ℕ)
    (c0 L1 B_unit : ℝ) (hc0 : |c0| ≤ L1) (hL1 : 1 ≤ L1)
    (f_m0 f_r0 f_mLog f_rLog : ℕ → ℝ)
    (f_c f_s : ℕ → ℕ → ℝ) (c_sA c_cA : ℕ → ℝ)
    (hcs_bd : ∀ h' ∈ Finset.Icc 1 (2 * J_cut), |c_sA h'| ≤ 1 / (h' : ℝ))
    (hcc_bd : ∀ h' ∈ Finset.Icc 1 (2 * J_cut), |c_cA h'| ≤ 1 / (h' : ℝ))
    (hharm : ∑ h' ∈ Finset.Icc 1 (2 * J_cut), (1 / (h' : ℝ)) ≤ 4 * L1)
    (hZ00 : ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof f_m0 f_r0 h‖ ≤ B_unit)
    (hZL0 : ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof f_mLog f_r0 h‖ ≤ B_unit)
    (hZ0L : ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof f_m0 f_rLog h‖ ≤ B_unit)
    (hZcc : ∀ h' ∈ Finset.Icc 1 (2 * J_cut),
      ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_c h') (f_c h') h‖ ≤ B_unit)
    (hZss : ∀ h' ∈ Finset.Icc 1 (2 * J_cut),
      ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_s h') (f_s h') h‖ ≤ B_unit)
    (hZsc : ∀ h' ∈ Finset.Icc 1 (2 * J_cut),
      ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_s h') (f_c h') h‖ ≤ B_unit)
    (hZcs : ∀ h' ∈ Finset.Icc 1 (2 * J_cut),
      ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_c h') (f_s h') h‖ ≤ B_unit) :
    (∑ h ∈ H_set, (1 / (h : ℝ)) *
      (|c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖ +
        ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
          (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
            |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖))) ≤
      20 * L1 * B_unit := by
  have hB_nn : 0 ≤ B_unit :=
    le_trans (Finset.sum_nonneg fun h _ ↦ by positivity) hZ00
  have h1 :
      (∑ h ∈ H_set, (1 / (h : ℝ)) *
        (|c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖)) ≤
      3 * L1 * B_unit := by
    have heq :
        (∑ h ∈ H_set, (1 / (h : ℝ)) *
          (|c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖)) =
        |c0| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof f_m0 f_r0 h‖) +
          (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof f_mLog f_r0 h‖) +
          (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof f_m0 f_rLog h‖) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [heq]
    have hc0B : |c0| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof f_m0 f_r0 h‖) ≤ L1 * B_unit :=
      mul_le_mul hc0 hZ00 (Finset.sum_nonneg fun h _ ↦ by positivity) (by linarith)
    have hB_L : B_unit ≤ L1 * B_unit := le_mul_of_one_le_left hB_nn hL1
    linarith only [hc0B, hZL0, hZ0L, hB_L]
  have h2 :
      (∑ h ∈ H_set, (1 / (h : ℝ)) *
        ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
          (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
            |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖)) ≤
      16 * L1 * B_unit := by
    have heq :
        (∑ h ∈ H_set, (1 / (h : ℝ)) *
          ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
            (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
              |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖)) =
        ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
          (|c_sA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_c h') (f_c h') h‖) +
           |c_sA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_s h') (f_s h') h‖) +
           |c_cA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_s h') (f_c h') h‖) +
           |c_cA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_c h') (f_s h') h‖)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ ↦ ?_
      simp only [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
        exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [heq]
    have hpt : ∀ h' ∈ Finset.Icc 1 (2 * J_cut),
        |c_sA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_c h') (f_c h') h‖) +
        |c_sA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_s h') (f_s h') h‖) +
        |c_cA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_s h') (f_c h') h‖) +
        |c_cA h'| * (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zof (f_c h') (f_s h') h‖) ≤
        (4 * (1 / (h' : ℝ))) * B_unit := by
      intro h' hh'
      have ha1 := hcs_bd h' hh'
      have ha2 := hcc_bd h' hh'
      have hb1 := hZcc h' hh'
      have hb2 := hZss h' hh'
      have hb3 := hZsc h' hh'
      have hb4 := hZcs h' hh'
      have hm1 := mul_le_mul ha1 hb1 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      have hm2 := mul_le_mul ha1 hb2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      have hm3 := mul_le_mul ha2 hb3 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      have hm4 := mul_le_mul ha2 hb4 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      linarith only [hm1, hm2, hm3, hm4]
    calc ∑ h' ∈ Finset.Icc 1 (2 * J_cut), _
        ≤ ∑ h' ∈ Finset.Icc 1 (2 * J_cut), (4 * (1 / (h' : ℝ))) * B_unit := Finset.sum_le_sum hpt
      _ = 4 * (∑ h' ∈ Finset.Icc 1 (2 * J_cut), (1 / (h' : ℝ))) * B_unit := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ 4 * (4 * L1) * B_unit := mul_le_mul_of_nonneg_right (by linarith only [hharm]) hB_nn
      _ = 16 * L1 * B_unit := by ring
  have hsum_eq :
      (∑ h ∈ H_set, (1 / (h : ℝ)) *
        (|c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖ +
          ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
            (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
              |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖))) =
      (∑ h ∈ H_set, (1 / (h : ℝ)) *
        (|c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖)) +
      (∑ h ∈ H_set, (1 / (h : ℝ)) *
        ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
          (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
            |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hsum_eq]
  have hLB_nn : 0 ≤ L1 * B_unit := mul_nonneg (by linarith) hB_nn
  linarith only [h1, h2, hLB_nn]

private lemma norm_sum_typeII_box_indA_t185
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 1000000 : ℝ))
    (w' α' β' : ℕ → ℝ)
    (hw'_nn : ∀ b : ℕ, 0 ≤ w' b) (hw'_le : ∀ b : ℕ, w' b ≤ (b.divisors.card : ℝ) ^ 2)
    {X H₀ B_max B₁ M₁ R₁ A_lo A_hi V_cut J2 J_cut A : ℕ}
    (hα_bd : ∀ m : ℕ, 1 ≤ m → |α' m| ≤ (m.divisors.card : ℝ) * (1 + Real.log (X : ℝ)))
    (hβ_bd : ∀ r : ℕ, 1 ≤ r → |β' r| ≤ 1 + Real.log (X : ℝ))
    (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ))
    (hH₀ : 1 ≤ H₀) (hB₁1 : 1 ≤ B₁) (hM₁5 : 5 ≤ M₁) (hR₁5 : 5 ≤ R₁)
    (hB1 : 1 ≤ B_max) (hB_hi : (B_max : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ))
    (hA_hi_le : A_hi ≤ X) (hBA_hi : (B_max : ℝ) * (A_hi : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ))
    (hA_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ (A_lo : ℝ))
    (hMR_hi : M₁ * R₁ ≤ A_hi) (h4MR_lo : A_lo < 4 * M₁ * R₁)
    (hV_lo : (X : ℝ) ^ (553 / 4150 : ℝ) / 2 ≤ (V_cut : ℝ))
    (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hVM : V_cut ≤ M₁) (hVR : V_cut ≤ R₁)
    (hJcut_ge4 : 4 ≤ J_cut)
    (hJcut_lo : (X : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (J_cut : ℝ))
    (hJcut_hi : (J_cut : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ))
    (hA1 : 1 ≤ A) (hA_le : A ≤ A_hi) :
    ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
      (1 / (h : ℝ)) *
        ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
          ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁),
              ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ ≤
      9201640 * C₀ ^ 4 * (1 + Real.log (X : ℝ)) ^ 7 *
        (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (200000 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    exact h1.trans hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hV1 : 1 ≤ V_cut := by
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ) / 2 := by
      have := (rpow_bounds_of_two_pow_200000_t185 hX).2.2.2.1
      linarith
    exact_mod_cast (h2.trans hV_lo)
  have hB_le_X : B_max ≤ X := by
    have h2 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (15 / 113 : ℝ) ≤ 1)
    exact_mod_cast (hB_hi.trans h2)
  have hMR_prod_le_X : M₁ * R₁ ≤ X := hMR_hi.trans hA_hi_le
  have hM1_pos : 0 < M₁ := by omega
  have hR1_pos : 0 < R₁ := by omega
  have hM_le_X : M₁ ≤ X := (Nat.le_mul_of_pos_right M₁ hR1_pos).trans hMR_prod_le_X
  have hR_le_X : R₁ ≤ X := (Nat.le_mul_of_pos_left R₁ hM1_pos).trans hMR_prod_le_X
  by_cases h4MR_le : 4 * M₁ * R₁ ≤ A
  · have heq : ∀ h : ℕ,
        (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
          ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁),
              ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
        typeIIBlockConvolvedZ_t185 w' α' β' (fun _ ↦ 1) (fun _ ↦ 1) B_max B₁ M₁ R₁ (X : ℝ) h := by
      intro h
      unfold typeIIBlockConvolvedZ_t185
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [one_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hm_lt : m < 2 * M₁ := (Finset.mem_Ico.mp hm).2
      have hr_lt : r < 2 * R₁ := (Finset.mem_Ico.mp hr).2
      have hmr_le : m * r ≤ A := by nlinarith only [hm_lt, hr_lt, h4MR_le]
      rw [if_pos hmr_le]; push_cast; rw [one_mul, one_mul]
    have hsum_eq :
        ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) *
          ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
            ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ =
        ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
          (1 / (h : ℝ)) *
            ‖typeIIBlockConvolvedZ_t185 w' α' β' (fun _ ↦ 1) (fun _ ↦ 1) B_max B₁ M₁ R₁ (X : ℝ) h‖ := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [heq h]
    rw [hsum_eq]
    have hblk := norm_sum_typeII_block_convolved_t185 hC₀ hdiv_le w' α' β' (fun _ ↦ 1) (fun _ ↦ 1)
      hw'_nn hw'_le (J2 := J2) hX1 hH₀ hB₁1 hM₁5 hR₁5 hB_hi hA_hi_le hBA_hi hA_lo hMR_hi h4MR_lo
      hV1 hV_lo hV_hi hVM hVR (fun _ _ ↦ by rw [abs_one]; exact hL1_ge1)
      (fun _ _ ↦ by rw [abs_one]; exact hL1_ge1)
      (fun m hm ↦ hα_bd m (le_trans hM1_pos (Finset.mem_Ico.mp hm).1))
      (fun r hr ↦ hβ_bd r (le_trans hR1_pos (Finset.mem_Ico.mp hr).1))
    have hC_nn : 0 ≤ C₀ ^ 4 := by positivity
    have hX_nn : 0 ≤ (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by positivity
    have hL6_le : L1 ^ 6 ≤ L1 ^ 7 := pow_le_pow_right₀ hL1_ge1 (by omega)
    have hblk2 :
        ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) *
          ‖typeIIBlockConvolvedZ_t185 w' α' β' (fun _ ↦ 1) (fun _ ↦ 1) B_max B₁ M₁ R₁ (X : ℝ) h‖ ≤
        460000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := hblk
    calc ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) *
            ‖typeIIBlockConvolvedZ_t185 w' α' β' (fun _ ↦ 1) (fun _ ↦ 1) B_max B₁ M₁ R₁ (X : ℝ) h‖
        ≤ 460000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := hblk2
      _ ≤ 460000 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by gcongr
      _ ≤ 9201640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
          have : 0 ≤ C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by positivity
          linarith only [this]
  · by_cases hA_lt_MR : A < M₁ * R₁
    · have hzero : ∀ h : ℕ,
          (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
            ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) = 0 := by
        intro h
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hm0 : ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁),
              ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hr0 : ∑ r ∈ Finset.Ico R₁ (2 * R₁),
              ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hm1 := (Finset.mem_Ico.mp hm).1
            have hr1 := (Finset.mem_Ico.mp hr).1
            have hnot : ¬ m * r ≤ A := by
              have : M₁ * R₁ ≤ m * r := Nat.mul_le_mul hm1 hr1
              omega
            simp [hnot]
          rw [hr0, mul_zero]
        rw [hm0, mul_zero]
      have hsum0 :
          ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2), (1 / (h : ℝ)) *
            ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by rw [hzero h, norm_zero, mul_zero]
      rw [hsum0]
      have hC0_nn : 0 ≤ C₀ := by linarith only [hC₀]
      positivity
    · have hMR_le_A : M₁ * R₁ ≤ A := by omega
      have hA_lt_4MR : A < 4 * M₁ * R₁ := by omega
      let c0 : ℝ := 1 / 2 + Real.log ((A : ℝ) + 1 / 2) / 4
      let f_m0 : ℕ → ℝ := fun _ ↦ 1
      let f_r0 : ℕ → ℝ := fun _ ↦ 1
      let f_mLog : ℕ → ℝ := fun m ↦ Real.log (m : ℝ) / 4
      let f_rLog : ℕ → ℝ := fun r ↦ Real.log (r : ℝ) / 4
      let f_c : ℕ → ℕ → ℝ := fun h' x ↦ Real.cos (2 * Real.pi * (h' : ℝ) * Real.log (x : ℝ) / 4)
      let f_s : ℕ → ℕ → ℝ := fun h' x ↦ Real.sin (2 * Real.pi * (h' : ℝ) * Real.log (x : ℝ) / 4)
      let c_sA : ℕ → ℝ := fun h' ↦
        (a_J_t185 J_cut h' / (2 * Real.pi * (h' : ℝ))) *
          Real.sin (2 * Real.pi * (h' : ℝ) * Real.log ((A : ℝ) + 1 / 2) / 4)
      let c_cA : ℕ → ℝ := fun h' ↦
        (a_J_t185 J_cut h' / (2 * Real.pi * (h' : ℝ))) *
          Real.cos (2 * Real.pi * (h' : ℝ) * Real.log ((A : ℝ) + 1 / 2) / 4)
      let Zof : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℂ := fun fm fr h ↦
        typeIIBlockConvolvedZ_t185 w' α' β' fm fr B_max B₁ M₁ R₁ (X : ℝ) h
      let Zerr : ℕ → ℂ := fun h ↦
        ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
          ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
            ∑ r ∈ Finset.Ico R₁ (2 * R₁),
              (indErr_t185 J_cut A (m * r) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))
      have hdecomp_h : ∀ h : ℕ,
          (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
            ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
          (c0 : ℂ) * Zof f_m0 f_r0 h - Zof f_mLog f_r0 h - Zof f_m0 f_rLog h +
            (∑ h' ∈ Finset.Icc 1 (2 * J_cut),
              ((c_sA h' : ℂ) * Zof (f_c h') (f_c h') h -
                (c_sA h' : ℂ) * Zof (f_s h') (f_s h') h -
                (c_cA h' : ℂ) * Zof (f_s h') (f_c h') h -
                (c_cA h' : ℂ) * Zof (f_c h') (f_s h') h)) + Zerr h := by
        intro h
        have hind : ∀ m r : ℕ, (if m * r ≤ A then (1 : ℝ) else 0) =
            indApprox_t185 J_cut A (m * r) + indErr_t185 J_cut A (m * r) := by
          intro m r; unfold indErr_t185; ring
        have hstep1 :
            (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
            (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  (indApprox_t185 J_cut A (m * r) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) + Zerr h := by
          dsimp [Zerr]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← mul_add]; congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← mul_add]; congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← add_mul]
          congr 1
          push_cast [hind m r]
          ring
        rw [hstep1]
        refine congrArg (· + Zerr h) ?_
        rw [typeII_block_sum_val_t185 w' α' β' (fun m r ↦ indApprox_t185 J_cut A (m * r)) B_max B₁ M₁ R₁ h (X : ℝ)]
        rw [typeII_block_const_mul_t185 w' α' β' f_m0 f_r0 B_max B₁ M₁ R₁ h (X : ℝ) c0]
        have hZ1 := typeII_block_const_mul_t185 w' α' β' f_mLog f_r0 B_max B₁ M₁ R₁ h (X : ℝ) 1
        have hZ2 := typeII_block_const_mul_t185 w' α' β' f_m0 f_rLog B_max B₁ M₁ R₁ h (X : ℝ) 1
        simp only [Complex.ofReal_one, one_mul] at hZ1 hZ2
        rw [hZ1, hZ2]
        have hsum_h' :
            (∑ h' ∈ Finset.Icc 1 (2 * J_cut),
              ((c_sA h' : ℂ) * Zof (f_c h') (f_c h') h -
                (c_sA h' : ℂ) * Zof (f_s h') (f_s h') h -
                (c_cA h' : ℂ) * Zof (f_s h') (f_c h') h -
                (c_cA h' : ℂ) * Zof (f_c h') (f_s h') h)) =
            ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
              ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  (((∑ h' ∈ Finset.Icc 1 (2 * J_cut),
                    (c_sA h' * (f_c h' m * f_c h' r) - c_sA h' * (f_s h' m * f_s h' r) -
                      c_cA h' * (f_s h' m * f_c h' r) - c_cA h' * (f_c h' m * f_s h' r))) *
                    β' r * w' b * α' m : ℝ) : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
          have hterm_h' : ∀ h' : ℕ,
              ((c_sA h' : ℂ) * Zof (f_c h') (f_c h') h -
                (c_sA h' : ℂ) * Zof (f_s h') (f_s h') h -
                (c_cA h' : ℂ) * Zof (f_s h') (f_c h') h -
                (c_cA h' : ℂ) * Zof (f_c h') (f_s h') h) =
              ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
                ∑ m ∈ Finset.Ico M₁ (2 * M₁),
                  ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                    (((c_sA h' * (f_c h' m * f_c h' r) - c_sA h' * (f_s h' m * f_s h' r) -
                      c_cA h' * (f_s h' m * f_c h' r) - c_cA h' * (f_c h' m * f_s h' r)) *
                      β' r * w' b * α' m : ℝ) : ℂ) *
                    Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
            intro h'
            dsimp [Zof]
            rw [typeII_block_const_mul_t185 w' α' β' (f_c h') (f_c h') B_max B₁ M₁ R₁ h (X : ℝ) (c_sA h'),
              typeII_block_const_mul_t185 w' α' β' (f_s h') (f_s h') B_max B₁ M₁ R₁ h (X : ℝ) (c_sA h'),
              typeII_block_const_mul_t185 w' α' β' (f_s h') (f_c h') B_max B₁ M₁ R₁ h (X : ℝ) (c_cA h'),
              typeII_block_const_mul_t185 w' α' β' (f_c h') (f_s h') B_max B₁ M₁ R₁ h (X : ℝ) (c_cA h')]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            push_cast; ring
          rw [Finset.sum_congr rfl fun h' _ ↦ hterm_h' h']
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [← Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        rw [hsum_h']
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hm1 : 1 ≤ m := le_trans hM1_pos (Finset.mem_Ico.mp hm).1
        have hr1 : 1 ≤ r := le_trans hR1_pos (Finset.mem_Ico.mp hr).1
        rw [indApprox_decomp_t185 J_cut A m r hm1 hr1]
        dsimp [c0, f_m0, f_r0, f_mLog, f_rLog, f_c, f_s, c_sA, c_cA]
        push_cast; ring
      -- Bound every `Zof` term via `norm_sum_typeII_block_convolved_t185`.
      have hZ_bd : ∀ (fm fr : ℕ → ℝ),
          (∀ m ∈ Finset.Ico M₁ (2 * M₁), |fm m| ≤ L1) →
          (∀ r ∈ Finset.Ico R₁ (2 * R₁), |fr r| ≤ L1) →
          ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
            (1 / (h : ℝ)) * ‖Zof fm fr h‖ ≤
            460000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
        intro fm fr hfm hfr
        exact norm_sum_typeII_block_convolved_t185 hC₀ hdiv_le w' α' β' fm fr hw'_nn hw'_le
          hX1 hH₀ hB₁1 hM₁5 hR₁5 hB_hi hA_hi_le hBA_hi hA_lo hMR_hi h4MR_lo
          hV1 hV_lo hV_hi hVM hVR hfm hfr
          (fun m hm ↦ hα_bd m (le_trans hM1_pos (Finset.mem_Ico.mp hm).1))
          (fun r hr ↦ hβ_bd r (le_trans hR1_pos (Finset.mem_Ico.mp hr).1))
      have hc0_abs : |c0| ≤ L1 := by
        have hA_lo_R : (1 : ℝ) < (A : ℝ) + 1 / 2 := by
          have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
          linarith
        have hA_hi_R : (A : ℝ) + 1 / 2 ≤ 2 * (X : ℝ) := by
          have : (A : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hA_le.trans hA_hi_le)
          linarith only [this, hX1]
        have hlogA_nn : 0 ≤ Real.log ((A : ℝ) + 1 / 2) := Real.log_nonneg hA_lo_R.le
        have hlogA_le : Real.log ((A : ℝ) + 1 / 2) ≤ 1 + Real.log (X : ℝ) := by
          have h1 : Real.log ((A : ℝ) + 1 / 2) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by positivity) hA_hi_R
          have h2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
            Real.log_mul (by norm_num) hX_pos.ne'
          have h3 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          linarith only [h1, h2, h3]
        dsimp [c0]
        rw [abs_of_nonneg (by positivity)]
        dsimp [L1] at hlogA_le ⊢
        linarith only [hlogA_le, hlogX_nn]
      have hf_m0 : ∀ m ∈ Finset.Ico M₁ (2 * M₁), |f_m0 m| ≤ L1 := fun _ _ ↦ by
        dsimp [f_m0]; simp; exact hL1_ge1
      have hf_r0 : ∀ r ∈ Finset.Ico R₁ (2 * R₁), |f_r0 r| ≤ L1 := fun _ _ ↦ by
        dsimp [f_r0]; simp; exact hL1_ge1
      have hf_mLog : ∀ m ∈ Finset.Ico M₁ (2 * M₁), |f_mLog m| ≤ L1 := by
        intro m hm
        have hm_mem := Finset.mem_Ico.mp hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hm2X : (m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * X)
        have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
        have hlog_le : Real.log (m : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by positivity) hm2X
        have hlog2X : Real.log (2 * (X : ℝ)) ≤ L1 := by
          rw [Real.log_mul (by norm_num) hX_pos.ne']
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          dsimp [L1]; linarith only [hlog2]
        dsimp [f_mLog]
        rw [abs_of_nonneg (by positivity)]
        linarith only [hlog_nn, hlog_le, hlog2X]
      have hf_rLog : ∀ r ∈ Finset.Ico R₁ (2 * R₁), |f_rLog r| ≤ L1 := by
        intro r hr
        have hr_mem := Finset.mem_Ico.mp hr
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        have hr2X : (r : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * X)
        have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1
        have hlog_le : Real.log (r : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by positivity) hr2X
        have hlog2X : Real.log (2 * (X : ℝ)) ≤ L1 := by
          rw [Real.log_mul (by norm_num) hX_pos.ne']
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          dsimp [L1]; linarith only [hlog2]
        dsimp [f_rLog]
        rw [abs_of_nonneg (by positivity)]
        linarith only [hlog_nn, hlog_le, hlog2X]
      have hf_c_bd : ∀ h' x : ℕ, |f_c h' x| ≤ L1 := fun h' x ↦
        (Real.abs_cos_le_one _).trans hL1_ge1
      have hf_s_bd : ∀ h' x : ℕ, |f_s h' x| ≤ L1 := fun h' x ↦
        (Real.abs_sin_le_one _).trans hL1_ge1
      have hcs_bd : ∀ h' ∈ Finset.Icc 1 (2 * J_cut), |c_sA h'| ≤ 1 / (h' : ℝ) := by
        intro h' hh'
        have hh1 : 1 ≤ h' := (Finset.mem_Icc.mp hh').1
        have hh_pos : (0 : ℝ) < (h' : ℝ) := by exact_mod_cast hh1
        have ha_nn : 0 ≤ a_J_t185 J_cut h' := a_J_nonneg_t185 J_cut h'
        have ha_le : a_J_t185 J_cut h' ≤ 2 := a_J_le_two_t185 (by omega) h'
        have hpi : 1 ≤ Real.pi := by linarith only [Real.two_le_pi]
        dsimp [c_sA]
        rw [abs_mul, abs_div, abs_of_nonneg ha_nn, abs_of_pos (by positivity : 0 < 2 * Real.pi * (h' : ℝ))]
        have h1 : a_J_t185 J_cut h' / (2 * Real.pi * (h' : ℝ)) ≤ 1 / (h' : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hh_pos]
          nlinarith only [ha_le, hpi, hh_pos]
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans (by rw [mul_one]))
      have hcc_bd : ∀ h' ∈ Finset.Icc 1 (2 * J_cut), |c_cA h'| ≤ 1 / (h' : ℝ) := by
        intro h' hh'
        have hh1 : 1 ≤ h' := (Finset.mem_Icc.mp hh').1
        have hh_pos : (0 : ℝ) < (h' : ℝ) := by exact_mod_cast hh1
        have ha_nn : 0 ≤ a_J_t185 J_cut h' := a_J_nonneg_t185 J_cut h'
        have ha_le : a_J_t185 J_cut h' ≤ 2 := a_J_le_two_t185 (by omega) h'
        have hpi : 1 ≤ Real.pi := by linarith only [Real.two_le_pi]
        dsimp [c_cA]
        rw [abs_mul, abs_div, abs_of_nonneg ha_nn, abs_of_pos (by positivity : 0 < 2 * Real.pi * (h' : ℝ))]
        have h1 : a_J_t185 J_cut h' / (2 * Real.pi * (h' : ℝ)) ≤ 1 / (h' : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hh_pos]
          nlinarith only [ha_le, hpi, hh_pos]
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans (by rw [mul_one]))
      set B_unit : ℝ := 460000 * C₀ ^ 4 * L1 ^ 6 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)
      have hB_unit_nn : 0 ≤ B_unit := by positivity
      have hpt_norm : ∀ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2),
          ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
            ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ ≤
          |c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖ +
            (∑ h' ∈ Finset.Icc 1 (2 * J_cut),
              (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
                |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖)) +
            ‖Zerr h‖ := by
        intro h _
        rw [hdecomp_h h]
        have h1 : ‖(c0 : ℂ) * Zof f_m0 f_r0 h - Zof f_mLog f_r0 h - Zof f_m0 f_rLog h +
              ∑ h' ∈ Finset.Icc 1 (2 * J_cut), _ + Zerr h‖ ≤
            ‖(c0 : ℂ) * Zof f_m0 f_r0 h - Zof f_mLog f_r0 h - Zof f_m0 f_rLog h +
              ∑ h' ∈ Finset.Icc 1 (2 * J_cut), _‖ + ‖Zerr h‖ := norm_add_le _ _
        have h2 : ‖(c0 : ℂ) * Zof f_m0 f_r0 h - Zof f_mLog f_r0 h - Zof f_m0 f_rLog h +
              ∑ h' ∈ Finset.Icc 1 (2 * J_cut), _‖ ≤
            ‖(c0 : ℂ) * Zof f_m0 f_r0 h - Zof f_mLog f_r0 h - Zof f_m0 f_rLog h‖ +
              ‖∑ h' ∈ Finset.Icc 1 (2 * J_cut), _‖ := norm_add_le _ _
        have h3 : ‖(c0 : ℂ) * Zof f_m0 f_r0 h - Zof f_mLog f_r0 h - Zof f_m0 f_rLog h‖ ≤
            |c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖ := by
          have ha := norm_sub_le ((c0 : ℂ) * Zof f_m0 f_r0 h - Zof f_mLog f_r0 h) (Zof f_m0 f_rLog h)
          have hb := norm_sub_le ((c0 : ℂ) * Zof f_m0 f_r0 h) (Zof f_mLog f_r0 h)
          have hc : ‖(c0 : ℂ) * Zof f_m0 f_r0 h‖ = |c0| * ‖Zof f_m0 f_r0 h‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          linarith only [ha, hb, hc]
        have h4 : ‖∑ h' ∈ Finset.Icc 1 (2 * J_cut),
              ((c_sA h' : ℂ) * Zof (f_c h') (f_c h') h -
                (c_sA h' : ℂ) * Zof (f_s h') (f_s h') h -
                (c_cA h' : ℂ) * Zof (f_s h') (f_c h') h -
                (c_cA h' : ℂ) * Zof (f_c h') (f_s h') h)‖ ≤
            ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
              (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
                |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h' _ ↦ ?_)
          have ha := norm_sub_le ((c_sA h' : ℂ) * Zof (f_c h') (f_c h') h -
            (c_sA h' : ℂ) * Zof (f_s h') (f_s h') h -
            (c_cA h' : ℂ) * Zof (f_s h') (f_c h') h) ((c_cA h' : ℂ) * Zof (f_c h') (f_s h') h)
          have hb := norm_sub_le ((c_sA h' : ℂ) * Zof (f_c h') (f_c h') h -
            (c_sA h' : ℂ) * Zof (f_s h') (f_s h') h) ((c_cA h' : ℂ) * Zof (f_s h') (f_c h') h)
          have hc := norm_sub_le ((c_sA h' : ℂ) * Zof (f_c h') (f_c h') h)
            ((c_sA h' : ℂ) * Zof (f_s h') (f_s h') h)
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ha hb hc
          linarith only [ha, hb, hc]
        linarith only [h1, h2, h3, h4]
      set H_set := (Finset.Ico H₀ (2 * H₀)).filter (· ≤ J2)
      have hharm : ∑ h' ∈ Finset.Icc 1 (2 * J_cut), (1 / (h' : ℝ)) ≤ 4 * L1 := by
        have hJcut_le_X : 2 * J_cut ≤ 2 * X := by
          have h1 : (J_cut : ℝ) ≤ (X : ℝ) :=
            hJcut_hi.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 10 : ℝ) ≤ 1))
          have : J_cut ≤ X := by exact_mod_cast h1
          omega
        have hs := @sum_inv_Icc_one_le_t185 (2 * J_cut) (by omega)
        have hlog : Real.log ((2 * J_cut : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
          refine Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J_cut)) ?_
          exact_mod_cast hJcut_le_X
        have hlog2X : Real.log (2 * (X : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
          rw [Real.log_mul (by norm_num) hX_pos.ne']
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          linarith only [hlog2]
        dsimp [L1]; linarith only [hs, hlog, hlog2X, hlogX_nn]
      have hsum_approx :
          (∑ h ∈ H_set, (1 / (h : ℝ)) *
            (|c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖ +
              ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
                (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
                  |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖))) ≤
          20 * L1 * B_unit :=
        typeII_indApprox_norm_comb_t185 Zof H_set J_cut c0 L1 B_unit hc0_abs hL1_ge1
          f_m0 f_r0 f_mLog f_rLog f_c f_s c_sA c_cA hcs_bd hcc_bd hharm
          (hZ_bd f_m0 f_r0 hf_m0 hf_r0)
          (hZ_bd f_mLog f_r0 hf_mLog hf_r0)
          (hZ_bd f_m0 f_rLog hf_m0 hf_rLog)
          (fun h' _ ↦ hZ_bd (f_c h') (f_c h') (fun m _ ↦ hf_c_bd h' m) (fun r _ ↦ hf_c_bd h' r))
          (fun h' _ ↦ hZ_bd (f_s h') (f_s h') (fun m _ ↦ hf_s_bd h' m) (fun r _ ↦ hf_s_bd h' r))
          (fun h' _ ↦ hZ_bd (f_s h') (f_c h') (fun m _ ↦ hf_s_bd h' m) (fun r _ ↦ hf_c_bd h' r))
          (fun h' _ ↦ hZ_bd (f_c h') (f_s h') (fun m _ ↦ hf_c_bd h' m) (fun r _ ↦ hf_s_bd h' r))
      have hsum_err :
          (∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zerr h‖) ≤
            1640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
        have hbox_err :
            (∑ q₁ ∈ Finset.Ioc (A / 4) (4 * A), |indErr_t185 J_cut A q₁|) ≤
              200 * (A : ℝ) / (J_cut : ℝ) + 10 :=
          sum_abs_indErr_le_t185 (by omega : 2 ≤ J_cut) hA1
        have hq_fiber :
            ∑ m ∈ Finset.Ico M₁ (2 * M₁), ∑ r ∈ Finset.Ico R₁ (2 * R₁),
              |indErr_t185 J_cut A (m * r)| ≤
              2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) * (200 * (A : ℝ) / (J_cut : ℝ) + 10) := by
          rw [← Finset.sum_product']
          have hmaps : ∀ mr ∈ Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁),
              mr.1 * mr.2 ∈ Finset.Ioc (A / 4) (4 * A) := by
            intro mr hmr
            simp only [Finset.mem_product, Finset.mem_Ico] at hmr
            simp only [Finset.mem_Ioc]
            have h1 : A < 4 * (mr.1 * mr.2) := by
              have : M₁ * R₁ ≤ mr.1 * mr.2 := Nat.mul_le_mul hmr.1.1 hmr.2.1
              linarith only [hA_lt_4MR, this]
            have h2 : mr.1 * mr.2 ≤ 4 * A := by
              have : mr.1 * mr.2 < 4 * M₁ * R₁ := by nlinarith only [hmr.1.2, hmr.2.2]
              have : 4 * M₁ * R₁ ≤ 4 * A := by omega
              omega
            exact ⟨by omega, h2⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun mr ↦ |indErr_t185 J_cut A (mr.1 * mr.2)|)]
          have hfib : ∀ q₁ ∈ Finset.Ioc (A / 4) (4 * A),
              ∑ mr ∈ (Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁)).filter (fun mr ↦ mr.1 * mr.2 = q₁),
                |indErr_t185 J_cut A (mr.1 * mr.2)| ≤
              (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) * |indErr_t185 J_cut A q₁| := by
            intro q₁ hq₁
            have hq_mem := Finset.mem_Ioc.mp hq₁
            have hq1_pos : 1 ≤ q₁ := by omega
            have hq1_le_4X : q₁ ≤ 4 * X := by
              have : A ≤ X := hA_le.trans hA_hi_le
              omega
            have hconst :
                ∑ mr ∈ (Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁)).filter (fun mr ↦ mr.1 * mr.2 = q₁),
                  |indErr_t185 J_cut A (mr.1 * mr.2)| =
                (((Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁)).filter
                  (fun mr ↦ mr.1 * mr.2 = q₁)).card : ℝ) * |indErr_t185 J_cut A q₁| := by
              trans ∑ _mr ∈ (Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁)).filter
                  (fun mr ↦ mr.1 * mr.2 = q₁), |indErr_t185 J_cut A q₁|
              · refine Finset.sum_congr rfl fun mr hmr ↦ by rw [(Finset.mem_filter.mp hmr).2]
              · rw [Finset.sum_const, nsmul_eq_mul]
            rw [hconst]
            have hcard_le :
                ((Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁)).filter
                  (fun mr ↦ mr.1 * mr.2 = q₁)).card ≤ q₁.divisors.card := by
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro mr hmr
                have hmr' := Finset.mem_filter.mp hmr
                exact Nat.mem_divisors.mpr ⟨⟨mr.2, hmr'.2.symm⟩, by omega⟩
              · intro mr₁ hmr₁ mr₂ hmr₂ heq
                have h1 := (Finset.mem_filter.mp hmr₁).2
                have h2 := (Finset.mem_filter.mp hmr₂).2
                have hm1_pos : 0 < mr₁.1 := by
                  have := ((Finset.mem_product.mp (Finset.mem_filter.mp hmr₁).1).1)
                  exact lt_of_lt_of_le hM1_pos (Finset.mem_Ico.mp this).1
                have hr_eq : mr₁.2 = mr₂.2 := by
                  have hprod : mr₁.1 * mr₁.2 = mr₁.1 * mr₂.2 := by
                    calc mr₁.1 * mr₁.2 = q₁ := h1
                      _ = mr₂.1 * mr₂.2 := h2.symm
                      _ = mr₁.1 * mr₂.2 := by rw [heq]
                  exact Nat.mul_left_cancel hm1_pos hprod
                ext <;> assumption
            have h4_le : (4 : ℝ) ^ (1 / 1000000 : ℝ) ≤ 2 := by
              have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              rw [h4_eq, ← Real.rpow_mul (by norm_num)]
              simpa using Real.rpow_le_rpow_of_exponent_le
                (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) * (1 / 1000000 : ℝ) ≤ 1)
            have hdiv_q : (q₁.divisors.card : ℝ) ≤ 2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
              have h1 := hdiv_le q₁ hq1_pos
              have h2 : (q₁ : ℝ) ^ (1 / 1000000 : ℝ) ≤ (4 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq1_le_4X) (by norm_num)
              rw [Real.mul_rpow (by norm_num) hX_pos.le] at h2
              have h3 : (4 : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ) ≤
                  2 * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
                mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hX_pos.le _)
              calc (q₁.divisors.card : ℝ) ≤ C₀ * (q₁ : ℝ) ^ (1 / 1000000 : ℝ) := h1
                _ ≤ C₀ * (2 * (X : ℝ) ^ (1 / 1000000 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith only [hC₀])
                _ = 2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by ring
            have hcard_R :
                (((Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁)).filter
                  (fun mr ↦ mr.1 * mr.2 = q₁)).card : ℝ) ≤
                  2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
              (by exact_mod_cast hcard_le : ((_ : Finset _).card : ℝ) ≤ (q₁.divisors.card : ℝ)).trans hdiv_q
            exact mul_le_mul_of_nonneg_right hcard_R (abs_nonneg _)
          calc ∑ q₁ ∈ Finset.Ioc (A / 4) (4 * A),
                ∑ mr ∈ (Finset.Ico M₁ (2 * M₁) ×ˢ Finset.Ico R₁ (2 * R₁)).filter (fun mr ↦ mr.1 * mr.2 = q₁),
                  |indErr_t185 J_cut A (mr.1 * mr.2)|
              ≤ ∑ q₁ ∈ Finset.Ioc (A / 4) (4 * A),
                  (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) * |indErr_t185 J_cut A q₁| :=
                Finset.sum_le_sum hfib
            _ = (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) *
                  ∑ q₁ ∈ Finset.Ioc (A / 4) (4 * A), |indErr_t185 J_cut A q₁| :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) * (200 * (A : ℝ) / (J_cut : ℝ) + 10) :=
                mul_le_mul_of_nonneg_left hbox_err (by positivity)
        have hZerr_bd : ∀ h : ℕ, ‖Zerr h‖ ≤
            4 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) *
              (200 * ((B_max : ℝ) * (A : ℝ)) / (J_cut : ℝ) + 10 * (B_max : ℝ)) := by
          intro h
          have hb_sum : ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), w' b ≤
              (B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) := by
            have hpt_b : ∀ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
                w' b ≤ C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
              intro b hb
              have hb_mem := Finset.mem_filter.mp hb
              have hb1 : 1 ≤ b := le_trans hB₁1 (Finset.mem_Ico.mp hb_mem.1).1
              have hbX : b ≤ X := hb_mem.2.1.trans hB_le_X
              have hd1 : (b.divisors.card : ℝ) ≤ C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
                (hdiv_le b hb1).trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hbX) (by norm_num))
                  (by linarith only [hC₀]))
              have hd2 : (b.divisors.card : ℝ) ^ 2 ≤ (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 := by gcongr
              have hsq : (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 =
                  C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
                rw [mul_pow, rpow_sq_eq_t185 hX_pos.le]; norm_num
              exact (hw'_le b).trans (hd2.trans_eq hsq)
            have hcard_b : ((Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b)).card ≤ B_max := by
              have hsub : (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b) ⊆
                  Finset.Icc 1 B_max := by
                intro b hb
                have h1 := Finset.mem_filter.mp hb
                exact Finset.mem_Icc.mpr ⟨le_trans hB₁1 (Finset.mem_Ico.mp h1.1).1, h1.2.1⟩
              exact (Finset.card_le_card hsub).trans (by simp)
            calc ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), w' b
                ≤ ∑ _b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
                    (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) := Finset.sum_le_sum hpt_b
              _ = (((Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b)).card : ℝ) *
                    (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_b) (by positivity)
          have hm_bd : ∀ m ∈ Finset.Ico M₁ (2 * M₁),
              |α' m| ≤ 2 * C₀ * L1 * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
            intro m hm
            have hm_mem := Finset.mem_Ico.mp hm
            have hm1 : 1 ≤ m := le_trans hM1_pos hm_mem.1
            have hm2X : m ≤ 2 * X := by omega
            have h4_le : (4 : ℝ) ^ (1 / 1000000 : ℝ) ≤ 2 := by
              have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              rw [h4_eq, ← Real.rpow_mul (by norm_num)]
              simpa using Real.rpow_le_rpow_of_exponent_le
                (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) * (1 / 1000000 : ℝ) ≤ 1)
            have h2_le : (2 : ℝ) ^ (1 / 1000000 : ℝ) ≤ 2 :=
              (Real.rpow_le_rpow (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) (by norm_num)).trans h4_le
            have hdiv_m : (m.divisors.card : ℝ) ≤ 2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
              have h1 := hdiv_le m hm1
              have h2 : (m : ℝ) ^ (1 / 1000000 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm2X) (by norm_num)
              rw [Real.mul_rpow (by norm_num) hX_pos.le] at h2
              have h3 : (2 : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ) ≤
                  2 * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
                mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hX_pos.le _)
              calc (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 1000000 : ℝ) := h1
                _ ≤ C₀ * (2 * (X : ℝ) ^ (1 / 1000000 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith only [hC₀])
                _ = 2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) := by ring
            have hα1 := hα_bd m hm1
            have hmul := mul_le_mul_of_nonneg_right hdiv_m (by positivity : 0 ≤ L1)
            linarith only [hα1, hmul, show (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) * L1 =
              2 * C₀ * L1 * (X : ℝ) ^ (1 / 1000000 : ℝ) by ring]
          have hnorm_mr : ∀ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
              ‖∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  (indErr_t185 J_cut A (m * r) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ ≤
              2 * C₀ * L1 ^ 2 * (X : ℝ) ^ (1 / 1000000 : ℝ) *
                (∑ m ∈ Finset.Ico M₁ (2 * M₁), ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  |indErr_t185 J_cut A (m * r)|) := by
            intro b _
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hm_le := hm_bd m hm
            have hr_norm :
                ‖∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  (indErr_t185 J_cut A (m * r) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ ≤
                L1 * ∑ r ∈ Finset.Ico R₁ (2 * R₁), |indErr_t185 J_cut A (m * r)| := by
              refine (norm_sum_le _ _).trans ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr1 : 1 ≤ r := le_trans hR1_pos (Finset.mem_Ico.mp hr).1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Andrica.Vendor.norm_e, mul_one,
                abs_mul]
              have hβr := hβ_bd r hr1
              have : |indErr_t185 J_cut A (m * r)| * |β' r| ≤
                  L1 * |indErr_t185 J_cut A (m * r)| := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right hβr (abs_nonneg _)
              exact this
            have hmul := mul_le_mul hm_le hr_norm (norm_nonneg _) (by positivity)
            linarith only [hmul, show 2 * C₀ * L1 * (X : ℝ) ^ (1 / 1000000 : ℝ) *
              (L1 * ∑ r ∈ Finset.Ico R₁ (2 * R₁), |indErr_t185 J_cut A (m * r)|) =
              2 * C₀ * L1 ^ 2 * (X : ℝ) ^ (1 / 1000000 : ℝ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁), |indErr_t185 J_cut A (m * r)| by ring]
          have hnorm_Z : ‖Zerr h‖ ≤
              (B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) *
                (2 * C₀ * L1 ^ 2 * (X : ℝ) ^ (1 / 1000000 : ℝ) *
                  (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) * (200 * (A : ℝ) / (J_cut : ℝ) + 10))) := by
            have h1 : ‖Zerr h‖ ≤ ∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
                w' b * (2 * C₀ * L1 ^ 2 * (X : ℝ) ^ (1 / 1000000 : ℝ) *
                  (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) * (200 * (A : ℝ) / (J_cut : ℝ) + 10))) := by
              dsimp [Zerr]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw'_nn b)]
              have hm1 := (hnorm_mr b hb).trans
                (mul_le_mul_of_nonneg_left hq_fiber (by positivity))
              exact mul_le_mul_of_nonneg_left hm1 (hw'_nn b)
            rw [← Finset.sum_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right hb_sum (by positivity))
          have hrpow_id : (X : ℝ) ^ (1 / 500000 : ℝ) *
              ((X : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ)) =
              (X : ℝ) ^ (1 / 250000 : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
          have hident :
              (B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) *
                (2 * C₀ * L1 ^ 2 * (X : ℝ) ^ (1 / 1000000 : ℝ) *
                  (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) * (200 * (A : ℝ) / (J_cut : ℝ) + 10))) =
              4 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) *
                (200 * ((B_max : ℝ) * (A : ℝ)) / (J_cut : ℝ) + 10 * (B_max : ℝ)) := by
            have hrp : (X : ℝ) ^ (1 / 500000 : ℝ) *
                ((X : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ)) =
                (X : ℝ) ^ (1 / 250000 : ℝ) := hrpow_id
            calc (B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) *
                  (2 * C₀ * L1 ^ 2 * (X : ℝ) ^ (1 / 1000000 : ℝ) *
                    (2 * C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) * (200 * (A : ℝ) / (J_cut : ℝ) + 10)))
                = 4 * C₀ ^ 4 * L1 ^ 2 *
                    ((X : ℝ) ^ (1 / 500000 : ℝ) *
                      ((X : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ))) *
                    (200 * ((B_max : ℝ) * (A : ℝ)) / (J_cut : ℝ) + 10 * (B_max : ℝ)) := by ring
              _ = _ := by rw [hrp]
          exact hnorm_Z.trans_eq hident
        have hH_sum1 : ∑ h ∈ H_set, (1 / (h : ℝ)) ≤ 1 := by
          have hH_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH₀
          have hpt : ∀ h ∈ H_set, (1 / (h : ℝ)) ≤ 1 / (H₀ : ℝ) := by
            intro h hh
            have hh_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hh).1
            exact one_div_le_one_div_of_le hH_pos (by exact_mod_cast hh_mem.1)
          have hcard : H_set.card ≤ H₀ := by
            refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
            simp only [Nat.card_Ico]; omega
          calc ∑ h ∈ H_set, (1 / (h : ℝ))
              ≤ ∑ _h ∈ H_set, (1 / (H₀ : ℝ)) := Finset.sum_le_sum hpt
            _ = (H_set.card : ℝ) * (1 / (H₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (H₀ : ℝ) * (1 / (H₀ : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = 1 := mul_one_div_cancel hH_pos.ne'
        have hBA_A : (B_max : ℝ) * (A : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) :=
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hA_le) (Nat.cast_nonneg _)).trans hBA_hi
        have hJcut_pos : (0 : ℝ) < (J_cut : ℝ) := by exact_mod_cast (by omega : 0 < J_cut)
        have hdiv_J : 200 * ((B_max : ℝ) * (A : ℝ)) / (J_cut : ℝ) ≤
            400 * (X : ℝ) ^ (527 / 1130 : ℝ) := by
          have h1 : 200 * ((B_max : ℝ) * (A : ℝ)) / (J_cut : ℝ) ≤
              (200 * (X : ℝ) ^ (64 / 113 : ℝ)) / ((X : ℝ) ^ (1 / 10 : ℝ) / 2) :=
            (div_le_div_of_nonneg_right (by linarith only [hBA_A]) hJcut_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hJcut_lo)
          have hEq : (200 * (X : ℝ) ^ (64 / 113 : ℝ)) / ((X : ℝ) ^ (1 / 10 : ℝ) / 2) =
              400 * (X : ℝ) ^ (527 / 1130 : ℝ) := by
            rw [show (200 * (X : ℝ) ^ (64 / 113 : ℝ)) / ((X : ℝ) ^ (1 / 10 : ℝ) / 2) =
                400 * ((X : ℝ) ^ (64 / 113 : ℝ) / (X : ℝ) ^ (1 / 10 : ℝ)) by ring,
              ← Real.rpow_sub hX_pos]
            norm_num
          exact h1.trans_eq hEq
        have hB_pow : 10 * (B_max : ℝ) ≤ 10 * (X : ℝ) ^ (527 / 1130 : ℝ) := by
          have h1 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) ^ (527 / 1130 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          linarith only [hB_hi, h1]
        have h527_le : (X : ℝ) ^ (527 / 1130 : ℝ) ≤ (X : ℝ) ^ (468711 / 937900 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        have hZerr_uni : ∀ h : ℕ, ‖Zerr h‖ ≤
            1640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
          intro h
          have h1 : 200 * ((B_max : ℝ) * (A : ℝ)) / (J_cut : ℝ) + 10 * (B_max : ℝ) ≤
              410 * (X : ℝ) ^ (468711 / 937900 : ℝ) := by
            linarith only [hdiv_J, hB_pow, h527_le]
          have h2 : 4 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) *
                (200 * ((B_max : ℝ) * (A : ℝ)) / (J_cut : ℝ) + 10 * (B_max : ℝ)) ≤
              4 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) *
                (410 * (X : ℝ) ^ (468711 / 937900 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : 4 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) *
                (410 * (X : ℝ) ^ (468711 / 937900 : ℝ)) =
              1640 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (468711 / 937900 + 1 / 250000 : ℝ) := by
            rw [show 4 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (1 / 250000 : ℝ) *
                  (410 * (X : ℝ) ^ (468711 / 937900 : ℝ)) =
                1640 * C₀ ^ 4 * L1 ^ 2 *
                  ((X : ℝ) ^ (468711 / 937900 : ℝ) * (X : ℝ) ^ (1 / 250000 : ℝ)) by ring,
              ← Real.rpow_add hX_pos]
          have hL2_le : L1 ^ 2 ≤ L1 ^ 7 := pow_le_pow_right₀ hL1_ge1 (by omega)
          have hX_eps : (X : ℝ) ^ (468711 / 937900 + 1 / 250000 : ℝ) ≤
              (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          have h4 : 1640 * C₀ ^ 4 * L1 ^ 2 * (X : ℝ) ^ (468711 / 937900 + 1 / 250000 : ℝ) ≤
              1640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
            gcongr
          exact (hZerr_bd h).trans (h2.trans (h3.le.trans h4))
        calc ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zerr h‖
            ≤ ∑ h ∈ H_set, (1 / (h : ℝ)) *
                (1640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) :=
              Finset.sum_le_sum fun h _ ↦
                mul_le_mul_of_nonneg_left (hZerr_uni h) (by positivity)
          _ = (∑ h ∈ H_set, (1 / (h : ℝ))) *
                (1640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (1640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)) :=
              mul_le_mul_of_nonneg_right hH_sum1 (by positivity)
          _ = 1640 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := one_mul _
      have htot_sum :
          ∑ h ∈ H_set, (1 / (h : ℝ)) *
            ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ≤ A then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ ≤
          (∑ h ∈ H_set, (1 / (h : ℝ)) *
            (|c0| * ‖Zof f_m0 f_r0 h‖ + ‖Zof f_mLog f_r0 h‖ + ‖Zof f_m0 f_rLog h‖ +
              ∑ h' ∈ Finset.Icc 1 (2 * J_cut),
                (|c_sA h'| * ‖Zof (f_c h') (f_c h') h‖ + |c_sA h'| * ‖Zof (f_s h') (f_s h') h‖ +
                  |c_cA h'| * ‖Zof (f_s h') (f_c h') h‖ + |c_cA h'| * ‖Zof (f_c h') (f_s h') h‖))) +
          ∑ h ∈ H_set, (1 / (h : ℝ)) * ‖Zerr h‖ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun h hh ↦ ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hpt_norm h hh) (by positivity)
      have h20_eq : 20 * L1 * B_unit =
          9200000 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
        dsimp [B_unit]; ring
      linarith only [htot_sum, hsum_approx, hsum_err, h20_eq]

private lemma norm_sum_convolved_typeII_band_le_t185
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 1000000 : ℝ))
    (w' α' β' : ℕ → ℝ)
    (hw'_nn : ∀ b : ℕ, 0 ≤ w' b) (hw'_le : ∀ b : ℕ, w' b ≤ (b.divisors.card : ℝ) ^ 2)
    {X B_max A_lo A_hi V_cut J : ℕ}
    (hα_bd : ∀ m : ℕ, 1 ≤ m → |α' m| ≤ (m.divisors.card : ℝ) * (1 + Real.log (X : ℝ)))
    (hβ_bd : ∀ r : ℕ, 1 ≤ r → |β' r| ≤ 1 + Real.log (X : ℝ))
    (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ))
    (hB1 : 1 ≤ B_max) (hB_le : (B_max : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ))
    (hA_lo : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ (A_lo : ℝ))
    (hA_lt : A_lo < A_hi)
    (hBA_hi : (B_max : ℝ) * (A_hi : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ))
    (hV_lo : (X : ℝ) ^ (553 / 4150 : ℝ) / 2 ≤ (V_cut : ℝ))
    (hV_hi : (V_cut : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
    (hV_lt_Alo : V_cut < A_lo)
    (hJ_hi : (J : ℝ) ≤ (X : ℝ) ^ (188 / 2825 : ℝ)) (hJ2 : 2 ≤ J) :
    (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
      ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
        ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
          (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
          Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) ≤
      2000000000 * C₀ ^ 4 * (1 + Real.log (X : ℝ)) ^ 11 *
        (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
  obtain ⟨hX2, _, _, hV_rpow, _, hAlo_rpow, hJcut_rpow⟩ := rpow_bounds_of_two_pow_200000_t185 hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hB_le_X : B_max ≤ X := by
    have h2 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (15 / 113 : ℝ) ≤ 1)
    exact_mod_cast (hB_le.trans h2)
  have hA_hi_le_X : A_hi ≤ X := by
    have h1 : (A_hi : ℝ) ≤ (B_max : ℝ) * (A_hi : ℝ) := by
      have : (1 : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hB1
      nlinarith only [this, (Nat.cast_nonneg A_hi : 0 ≤ (A_hi : ℝ))]
    have h2 : (X : ℝ) ^ (64 / 113 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (64 / 113 : ℝ) ≤ 1)
    exact_mod_cast (h1.trans (hBA_hi.trans h2))
  have hJ_le_X : J ≤ X := by
    have h2 : (X : ℝ) ^ (188 / 2825 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (188 / 2825 : ℝ) ≤ 1)
    exact_mod_cast (hJ_hi.trans h2)
  have hV4 : 4 ≤ V_cut := by
    have : (4 : ℝ) ≤ (V_cut : ℝ) := by linarith only [hV_lo, hV_rpow]
    exact_mod_cast this
  have hAlo_16 : 16 ≤ A_lo := by
    have : (16 : ℝ) ≤ (A_lo : ℝ) := by linarith only [hA_lo, hAlo_rpow]
    exact_mod_cast this
  set A₀ : ℕ := V_cut + 1
  set L_A : ℕ := Nat.log 2 A_hi + 1
  set L_B : ℕ := Nat.log 2 B_max + 1
  set L_H : ℕ := Nat.log 2 (2 * J) + 1
  set M_top : ℕ := 2 ^ L_A * A₀
  have hA_lt_Mtop : A_hi < M_top := by
    have h1 : A_hi < 2 ^ L_A := Nat.lt_pow_succ_log_self (by norm_num) A_hi
    have h2 : 2 ^ L_A ≤ 2 ^ L_A * A₀ := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hB_lt_Btop : B_max < 2 ^ L_B := Nat.lt_pow_succ_log_self (by norm_num) B_max
  have h2J_lt_Htop : 2 * J < 2 ^ L_H := Nat.lt_pow_succ_log_self (by norm_num) (2 * J)
  set J_cut : ℕ := Nat.floor ((X : ℝ) ^ (1 / 10 : ℝ))
  have hJcut_bd := floor_bounds_of_ge_t185 (by linarith only [hJcut_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ))
  have hJcut_ge4 : 4 ≤ J_cut := by
    have : (4 : ℝ) ≤ (J_cut : ℝ) := by dsimp [J_cut]; linarith only [hJcut_bd.1, hJcut_rpow]
    exact_mod_cast this
  have hLA_le : (L_A : ℝ) ≤ 2 * L1 := by
    have hlog_mono : Nat.log 2 A_hi ≤ Nat.log 2 (2 * X) := Nat.log_mono_right (by omega)
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hnat : L_A ≤ Nat.log 2 X + 2 := by dsimp [L_A]; omega
    have hR : (L_A : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
    have hnat_log := nat_log_two_le_two_mul_log_t185 (by omega : 1 ≤ X)
    linarith only [hR, hnat_log]
  have hLB_le : (L_B : ℝ) ≤ 2 * L1 := by
    have hlog_mono : Nat.log 2 B_max ≤ Nat.log 2 (2 * X) := Nat.log_mono_right (by omega)
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hnat : L_B ≤ Nat.log 2 X + 2 := by dsimp [L_B]; omega
    have hR : (L_B : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
    have hnat_log := nat_log_two_le_two_mul_log_t185 (by omega : 1 ≤ X)
    linarith only [hR, hnat_log]
  have hLH_le : (L_H : ℝ) ≤ 2 * L1 := by
    have hlog_mono : Nat.log 2 (2 * J) ≤ Nat.log 2 (2 * X) := Nat.log_mono_right (by omega)
    have hlog_2X : Nat.log 2 (2 * X) = Nat.log 2 X + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have hnat : L_H ≤ Nat.log 2 X + 2 := by dsimp [L_H]; omega
    have hR : (L_H : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast hnat
    have hnat_log := nat_log_two_le_two_mul_log_t185 (by omega : 1 ≤ X)
    linarith only [hR, hnat_log]
  let S_box : ℕ → ℕ → ℕ → ℕ → ℝ := fun H₀ B₁ M₁ R₁ ↦
    ∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ 2 * J), (1 / (h : ℝ)) *
      ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
        ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
          ∑ r ∈ Finset.Ico R₁ (2 * R₁),
            ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
            Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖
  have hdecomp_full :
      (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) ≤
      ∑ jH ∈ Finset.range L_H, ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
        S_box (2 ^ jH) (2 ^ jB) (2 ^ j₁ * A₀) (2 ^ j₂ * A₀) := by
    have hinner_eq : ∀ h b : ℕ, 1 ≤ b →
        (∑ q₁ ∈ Finset.Ioc A_lo A_hi,
          (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
            ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
          Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
        ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
          ∑ m ∈ Finset.Ico (2 ^ j₁ * A₀) (2 * (2 ^ j₁ * A₀)), (α' m : ℂ) *
            ∑ r ∈ Finset.Ico (2 ^ j₂ * A₀) (2 * (2 ^ j₂ * A₀)),
              ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
      intro h b _
      have h1 :
          (∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Ico A₀ M_top, (α' m : ℂ) *
            ∑ r ∈ Finset.Ico A₀ M_top,
              ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
        have hL_rew :
            (∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              ∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((α' mr.1 * β' mr.2 : ℝ) : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * mr.1 * mr.2 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun mr hmr ↦ ?_
          have hmul : mr.1 * mr.2 = q₁ :=
            (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmr).1).1
          rw [show b * mr.1 * mr.2 = b * (mr.1 * mr.2) by ring, hmul]
          congr 2; ring
        have hR_rew :
            (∑ m ∈ Finset.Ico A₀ M_top, (α' m : ℂ) *
              ∑ r ∈ Finset.Ico A₀ M_top,
                ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
            ∑ mr ∈ (Finset.Ico A₀ M_top ×ˢ Finset.Ico A₀ M_top).filter
                (fun mr ↦ mr.1 * mr.2 ∈ Finset.Ioc A_lo A_hi),
              ((α' mr.1 * β' mr.2 : ℝ) : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * mr.1 * mr.2 : ℕ) : ℝ)) := by
          symm
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hmem : m * r ∈ Finset.Ioc A_lo A_hi
          · rw [if_pos hmem, if_pos hmem]; push_cast; ring
          · rw [if_neg hmem, if_neg hmem]; simp
        rw [hL_rew, hR_rew]
        trans ∑ x ∈ (Finset.Ioc A_lo A_hi).sigma
            (fun q₁ ↦ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2)),
            ((α' x.2.1 * β' x.2.2 : ℝ) : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * x.2.1 * x.2.2 : ℕ) : ℝ))
        · exact Finset.sum_sigma _ _ _
        refine Finset.sum_bij'
          (fun x _ ↦ (x.2.1, x.2.2))
          (fun mr _ ↦ ⟨mr.1 * mr.2, (mr.1, mr.2)⟩)
          (fun x hx ↦ ?_) (fun mr hmr ↦ ?_) (fun x hx ↦ ?_) (fun mr _ ↦ rfl) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
            Nat.mem_divisorsAntidiagonal] at hx
          rcases hx with ⟨⟨hlo, hhi⟩, ⟨hmul, _⟩, hm_gt, hr_gt⟩
          have hx1_pos : 0 < x.2.1 := by omega
          have hx2_pos : 0 < x.2.2 := by omega
          have hm_lt : x.2.1 < M_top :=
            lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hx2_pos) (hmul ▸ hhi.trans_lt hA_lt_Mtop)
          have hr_lt : x.2.2 < M_top :=
            lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hx1_pos) (hmul ▸ hhi.trans_lt hA_lt_Mtop)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hm_lt⟩,
              Finset.mem_Ico.mpr ⟨by omega, hr_lt⟩⟩,
              by rw [hmul]; exact Finset.mem_Ioc.mpr ⟨hlo, hhi⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ioc] at hmr
          rcases hmr with ⟨⟨⟨hm1, _⟩, ⟨hr1, _⟩⟩, hlo, hhi⟩
          have hne : mr.1 * mr.2 ≠ 0 := by omega
          dsimp only
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩,
            Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hne⟩, by omega, by omega⟩⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
          ext <;> simp [hx.2.1.1]
      rw [h1]
      have hpow_eq : ∀ j : ℕ, 2 ^ (j + 1) * A₀ = 2 * (2 ^ j * A₀) := fun j ↦ by
        rw [pow_succ']; ring
      have hm_split := sum_Ico_pure_dyadic_complex_t185 A₀ L_A (fun m ↦ (α' m : ℂ) *
        ∑ r ∈ Finset.Ico A₀ M_top,
          ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
          Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)))
      simp_rw [hpow_eq] at hm_split
      change (∑ m ∈ Finset.Ico A₀ M_top, _) = _
      rw [show M_top = 2 ^ L_A * A₀ from rfl, hm_split]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      have hr_split : ∀ m : ℕ,
          (∑ r ∈ Finset.Ico A₀ (2 ^ L_A * A₀),
            ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
            Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
          ∑ j₂ ∈ Finset.range L_A,
            ∑ r ∈ Finset.Ico (2 ^ j₂ * A₀) (2 * (2 ^ j₂ * A₀)),
              ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
              Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
        intro m
        have hs := sum_Ico_pure_dyadic_complex_t185 A₀ L_A (fun r ↦
          ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
          Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)))
        simp_rw [hpow_eq] at hs
        exact hs
      simp_rw [show M_top = 2 ^ L_A * A₀ from rfl, hr_split, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rfl
    have hIcc_H : Finset.Icc 1 (2 * J) = (Finset.Ico 1 (2 ^ L_H)).filter (· ≤ 2 * J) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]; omega
    have hIcc_B : (Finset.Icc 1 B_max).filter Odd =
        (Finset.Ico 1 (2 ^ L_B)).filter (fun b ↦ b ≤ B_max ∧ Odd b) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      by_cases hb : Odd b <;> simp [hb]; omega
    have hH_split :
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) =
        ∑ jH ∈ Finset.range L_H,
          ∑ h ∈ (Finset.Ico (2 ^ jH) (2 * 2 ^ jH)).filter (· ≤ 2 * J), (1 / (h : ℝ)) *
            ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
              ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
                (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                  ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ := by
      let fh : ℕ → ℝ := fun h ↦ if h ≤ 2 * J then (1 / (h : ℝ)) *
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ else 0
      rw [hIcc_H, Finset.sum_filter]
      have hs := sum_Ico_pure_dyadic_real_t185 1 L_H fh
      simp only [mul_one, pow_succ'] at hs
      rw [hs]
      refine Finset.sum_congr rfl fun jH _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp [fh]
      split_ifs <;> rfl
    rw [hH_split]
    refine Finset.sum_le_sum fun jH _ ↦ ?_
    have htri_h : ∀ h ∈ (Finset.Ico (2 ^ jH) (2 * 2 ^ jH)).filter (· ≤ 2 * J),
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ ≤
        ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
          ‖∑ b ∈ (Finset.Ico (2 ^ jB) (2 * 2 ^ jB)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
            ∑ m ∈ Finset.Ico (2 ^ j₁ * A₀) (2 * (2 ^ j₁ * A₀)), (α' m : ℂ) *
              ∑ r ∈ Finset.Ico (2 ^ j₂ * A₀) (2 * (2 ^ j₂ * A₀)),
                ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖ := by
      intro h _
      have heq_b :
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
          ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
            ∑ b ∈ (Finset.Ico (2 ^ jB) (2 * 2 ^ jB)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico (2 ^ j₁ * A₀) (2 * (2 ^ j₁ * A₀)), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico (2 ^ j₂ * A₀) (2 * (2 ^ j₂ * A₀)),
                  ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
        let fb : ℕ → ℂ := fun b ↦
          if b ≤ B_max ∧ Odd b then (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((α' mr.1 * β' mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))
          else 0
        rw [hIcc_B, Finset.sum_filter]
        have hsb := sum_Ico_pure_dyadic_complex_t185 1 L_B fb
        simp only [mul_one, pow_succ'] at hsb
        rw [hsb]
        refine Finset.sum_congr rfl fun jB _ ↦ ?_
        have hcon :
            (∑ b ∈ Finset.Ico (2 ^ jB) (2 * 2 ^ jB), fb b) =
            ∑ b ∈ (Finset.Ico (2 ^ jB) (2 * 2 ^ jB)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
              ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
                (w' b : ℂ) *
                  ∑ m ∈ Finset.Ico (2 ^ j₁ * A₀) (2 * (2 ^ j₁ * A₀)), (α' m : ℂ) *
                    ∑ r ∈ Finset.Ico (2 ^ j₂ * A₀) (2 * (2 ^ j₂ * A₀)),
                      ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                      Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          dsimp [fb]
          split_ifs with hb_cond
          · have hb1 : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) (Finset.mem_Ico.mp hb).1
            rw [hinner_eq h b hb1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
          · rfl
        rw [hcon, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]
      rw [heq_b]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun jB _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ norm_sum_le _ _))
    calc ∑ h ∈ (Finset.Ico (2 ^ jH) (2 * 2 ^ jH)).filter (· ≤ 2 * J), (1 / (h : ℝ)) *
            ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, _‖
        ≤ ∑ h ∈ (Finset.Ico (2 ^ jH) (2 * 2 ^ jH)).filter (· ≤ 2 * J), (1 / (h : ℝ)) *
            ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A, _ :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (htri_h h hh) (by positivity)
      _ = ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
            S_box (2 ^ jH) (2 ^ jB) (2 ^ j₁ * A₀) (2 ^ j₂ * A₀) := by
          dsimp [S_box]
          trans ∑ h ∈ (Finset.Ico (2 ^ jH) (2 * 2 ^ jH)).filter (· ≤ 2 * J),
              ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
                (1 / (h : ℝ)) * ‖∑ b ∈ (Finset.Ico (2 ^ jB) (2 * 2 ^ jB)).filter (fun b ↦ b ≤ B_max ∧ Odd b),
                  (w' b : ℂ) * ∑ m ∈ Finset.Ico (2 ^ j₁ * A₀) (2 * (2 ^ j₁ * A₀)), (α' m : ℂ) *
                    ∑ r ∈ Finset.Ico (2 ^ j₂ * A₀) (2 * (2 ^ j₂ * A₀)),
                      ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                      Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖
          · exact Finset.sum_congr rfl fun h _ ↦ Finset.mul_sum _ _ _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun jB _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
  have hbox_bd : ∀ jH jB j₁ j₂ : ℕ,
      S_box (2 ^ jH) (2 ^ jB) (2 ^ j₁ * A₀) (2 ^ j₂ * A₀) ≤
        18403280 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
    intro jH jB j₁ j₂
    set H₀ := 2 ^ jH
    set B₁ := 2 ^ jB
    set M₁ := 2 ^ j₁ * A₀
    set R₁ := 2 ^ j₂ * A₀
    have hH₀ : 1 ≤ H₀ := Nat.one_le_pow _ _ (by norm_num)
    have hB₁1 : 1 ≤ B₁ := Nat.one_le_pow _ _ (by norm_num)
    have hM₁5 : 5 ≤ M₁ := by
      have : 1 ≤ 2 ^ j₁ := Nat.one_le_pow _ _ (by norm_num)
      exact (by omega : 5 ≤ A₀).trans (Nat.le_mul_of_pos_left A₀ this)
    have hR₁5 : 5 ≤ R₁ := by
      have : 1 ≤ 2 ^ j₂ := Nat.one_le_pow _ _ (by norm_num)
      exact (by omega : 5 ≤ A₀).trans (Nat.le_mul_of_pos_left A₀ this)
    have hVM : V_cut ≤ M₁ := by
      have : 1 ≤ 2 ^ j₁ := Nat.one_le_pow _ _ (by norm_num)
      exact (by omega : V_cut ≤ A₀).trans (Nat.le_mul_of_pos_left A₀ this)
    have hVR : V_cut ≤ R₁ := by
      have : 1 ≤ 2 ^ j₂ := Nat.one_le_pow _ _ (by norm_num)
      exact (by omega : V_cut ≤ A₀).trans (Nat.le_mul_of_pos_left A₀ this)
    by_cases hact : M₁ * R₁ ≤ A_hi ∧ A_lo < 4 * M₁ * R₁
    · have hind_diff : ∀ m r : ℕ,
          (if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) =
            (if m * r ≤ A_hi then (1 : ℝ) else 0) - (if m * r ≤ A_lo then (1 : ℝ) else 0) := by
        intro m r
        simp only [Finset.mem_Ioc]
        by_cases h1 : A_lo < m * r <;> by_cases h2 : m * r ≤ A_hi
        · rw [if_pos ⟨h1, h2⟩, if_pos h2, if_neg (by omega)]; ring
        · rw [if_neg (fun h ↦ h2 h.2), if_neg h2, if_neg (by omega)]; ring
        · rw [if_neg (fun h ↦ h1 h.1), if_pos h2, if_pos (by omega)]; ring
        · rw [if_neg (fun h ↦ h1 h.1), if_neg h2, if_neg (by omega)]; ring
      have hS_split : S_box H₀ B₁ M₁ R₁ ≤
          (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ 2 * J), (1 / (h : ℝ)) *
            ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ≤ A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖) +
          (∑ h ∈ (Finset.Ico H₀ (2 * H₀)).filter (· ≤ 2 * J), (1 / (h : ℝ)) *
            ‖∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ≤ A_lo then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))‖) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub_z :
            (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) =
            (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ≤ A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) -
            (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ≤ A_lo then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← mul_sub]; congr 1
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← mul_sub]; congr 1
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← sub_mul]; congr 1
          push_cast [hind_diff m r]; ring
        rw [hsub_z]
        exact norm_sub_le _ _
      have hA_hi_bd := norm_sum_typeII_box_indA_t185 hC₀ hdiv_le w' α' β' hw'_nn hw'_le
        (X := X) (H₀ := H₀) (B_max := B_max) (B₁ := B₁) (M₁ := M₁) (R₁ := R₁)
        (A_lo := A_lo) (A_hi := A_hi) (V_cut := V_cut) (J2 := 2 * J) (J_cut := J_cut) (A := A_hi)
        hα_bd hβ_bd hX hH₀ hB₁1 hM₁5 hR₁5 hB1 hB_le hA_hi_le_X hBA_hi hA_lo hact.1 hact.2 hV_lo hV_hi
        hVM hVR hJcut_ge4 hJcut_bd.1 hJcut_bd.2 (by omega) le_rfl
      have hA_lo_bd := norm_sum_typeII_box_indA_t185 hC₀ hdiv_le w' α' β' hw'_nn hw'_le
        (X := X) (H₀ := H₀) (B_max := B_max) (B₁ := B₁) (M₁ := M₁) (R₁ := R₁)
        (A_lo := A_lo) (A_hi := A_hi) (V_cut := V_cut) (J2 := 2 * J) (J_cut := J_cut) (A := A_lo)
        hα_bd hβ_bd hX hH₀ hB₁1 hM₁5 hR₁5 hB1 hB_le hA_hi_le_X hBA_hi hA_lo hact.1 hact.2 hV_lo hV_hi
        hVM hVR hJcut_ge4 hJcut_bd.1 hJcut_bd.2 (by omega) hA_lt.le
      linarith only [hS_split, hA_hi_bd, hA_lo_bd]
    · have hzero : S_box H₀ B₁ M₁ R₁ = 0 := by
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        have hzero_b :
            (∑ b ∈ (Finset.Ico B₁ (2 * B₁)).filter (fun b ↦ b ≤ B_max ∧ Odd b), (w' b : ℂ) *
              ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
                ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                  ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                  Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ))) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hm0 : ∑ m ∈ Finset.Ico M₁ (2 * M₁), (α' m : ℂ) *
              ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hr0 : ∑ r ∈ Finset.Ico R₁ (2 * R₁),
                ((if m * r ∈ Finset.Ioc A_lo A_hi then (1 : ℝ) else 0) * β' r : ℂ) *
                Andrica.Vendor.e ((X / 4) * (h : ℝ) / ((b * m * r : ℕ) : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hm_mem := Finset.mem_Ico.mp hm
              have hr_mem := Finset.mem_Ico.mp hr
              have hnot : m * r ∉ Finset.Ioc A_lo A_hi := by
                rw [Finset.mem_Ioc]
                have h1 : M₁ * R₁ ≤ m * r := Nat.mul_le_mul hm_mem.1 hr_mem.1
                have h2 : m * r < 4 * M₁ * R₁ := by nlinarith only [hm_mem.2, hr_mem.2]
                rcases not_and_or.mp hact with hlt | hle <;> omega
              simp [hnot]
            rw [hr0, mul_zero]
          rw [hm0, mul_zero]
        rw [hzero_b, norm_zero, mul_zero]
      rw [hzero]
      have hC0_nn : 0 ≤ C₀ := by linarith only [hC₀]
      positivity
  set BoxB : ℝ := 18403280 * C₀ ^ 4 * L1 ^ 7 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ)
  have hBoxB_nn : 0 ≤ BoxB := by positivity
  have htot_boxes :
      (∑ jH ∈ Finset.range L_H, ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A, ∑ j₂ ∈ Finset.range L_A,
        S_box (2 ^ jH) (2 ^ jB) (2 ^ j₁ * A₀) (2 ^ j₂ * A₀)) ≤
      ((L_H : ℝ) * (L_B : ℝ) * (L_A : ℝ) * (L_A : ℝ)) * BoxB := by
    calc (∑ jH ∈ Finset.range L_H, ∑ jB ∈ Finset.range L_B, ∑ j₁ ∈ Finset.range L_A,
            ∑ j₂ ∈ Finset.range L_A, S_box (2 ^ jH) (2 ^ jB) (2 ^ j₁ * A₀) (2 ^ j₂ * A₀))
        ≤ ∑ _jH ∈ Finset.range L_H, ∑ _jB ∈ Finset.range L_B, ∑ _j₁ ∈ Finset.range L_A,
            ∑ _j₂ ∈ Finset.range L_A, BoxB :=
          Finset.sum_le_sum fun jH _ ↦ Finset.sum_le_sum fun jB _ ↦
            Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ hbox_bd jH jB j₁ j₂
      _ = ((L_H : ℝ) * (L_B : ℝ) * (L_A : ℝ) * (L_A : ℝ)) * BoxB := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hL_prod : (L_H : ℝ) * (L_B : ℝ) * (L_A : ℝ) * (L_A : ℝ) ≤ 16 * L1 ^ 4 := by
    have h1 : (L_H : ℝ) * (L_B : ℝ) ≤ (2 * L1) * (2 * L1) :=
      mul_le_mul hLH_le hLB_le (Nat.cast_nonneg _) (by positivity)
    have h2 : (L_A : ℝ) * (L_A : ℝ) ≤ (2 * L1) * (2 * L1) :=
      mul_le_mul hLA_le hLA_le (Nat.cast_nonneg _) (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [h3, show (2 * L1) * (2 * L1) * ((2 * L1) * (2 * L1)) = 16 * L1 ^ 4 by ring]
  have hfinal_mul : ((L_H : ℝ) * (L_B : ℝ) * (L_A : ℝ) * (L_A : ℝ)) * BoxB ≤
      2000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hL_prod hBoxB_nn
    have hEq : 16 * L1 ^ 4 * BoxB =
        294452480 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
      dsimp [BoxB]; ring
    have h2 : 294452480 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) ≤
        2000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
      have : 0 ≤ C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by positivity
      linarith only [this]
    exact h1.trans (hEq.le.trans h2)
  exact hdecomp_full.trans (htot_boxes.trans hfinal_mul)

private lemma sum_inv_norm_convolved_band_le_t185
    {χ : ℕ → ℝ} (hχ_mul : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ_abs : ∀ n : ℕ, |χ n| ≤ 1)
    (hTypeI : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B,
          ((w b * χ b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hdiv_le : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C₀ * (m : ℝ) ^ (1 / 1000000 : ℝ))
    (w' : ℕ → ℝ) (hw'_nn : ∀ b : ℕ, 0 ≤ w' b) (hw'_le : ∀ b : ℕ, w' b ≤ (b.divisors.card : ℝ) ^ 2)
    {X B_max A_lo A_hi J : ℕ}
    (hX : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ))
    (hB1 : 1 ≤ B_max) (hB_le : (B_max : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ))
    (hA_lo : Nat.floor ((X : ℝ) ^ (7 / 16 : ℝ)) ≤ A_lo)
    (hA_lt : A_lo < A_hi)
    (hBA_hi : (B_max : ℝ) * (A_hi : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ))
    (hJ_def : J = Nat.floor ((X : ℝ) ^ (188 / 2825 : ℝ))) :
    (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
      ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
        ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
          ((χ q₁ * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
          Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) ≤
      5000000000 * C₀ ^ 4 * (1 + Real.log (X : ℝ)) ^ 11 *
        (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
  obtain ⟨hX2, hX16, hJ_rpow, hV_rpow, hXdiff, hAlo_rpow, _⟩ := rpow_bounds_of_two_pow_200000_t185 hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  set L1 : ℝ := 1 + Real.log (X : ℝ)
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hJ_bd := floor_bounds_of_ge_t185 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (188 / 2825 : ℝ))
  have hJ2 : 2 ≤ J := by
    have : (2 : ℝ) ≤ (J : ℝ) := by rw [hJ_def]; linarith only [hJ_bd.1, hJ_rpow]
    exact_mod_cast this
  have hJ_hi : (J : ℝ) ≤ (X : ℝ) ^ (188 / 2825 : ℝ) := by rw [hJ_def]; exact hJ_bd.2
  have hA_lo_half : (X : ℝ) ^ (7 / 16 : ℝ) / 2 ≤ (A_lo : ℝ) := by
    have hbd := floor_bounds_of_ge_t185 (by linarith only [hAlo_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ))
    have h1 : (Nat.floor ((X : ℝ) ^ (7 / 16 : ℝ)) : ℝ) ≤ (A_lo : ℝ) := by exact_mod_cast hA_lo
    linarith only [hbd.1, h1]
  set V_cut : ℕ := Nat.floor ((X : ℝ) ^ (553 / 4150 : ℝ))
  have hV_bd := floor_bounds_of_ge_t185 (by linarith only [hV_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (553 / 4150 : ℝ))
  have hV1 : 1 ≤ V_cut := by
    have : (1 : ℝ) ≤ (V_cut : ℝ) := by dsimp [V_cut]; linarith only [hV_bd.1, hV_rpow]
    exact_mod_cast this
  have hV_lt_Alo : V_cut < A_lo := by
    have hV3 : (V_cut : ℝ) < (A_lo : ℝ) := by
      have h1 : (X : ℝ) ^ (10101 / 33200 : ℝ) ≥ 48 := hXdiff
      have hprod : (X : ℝ) ^ (553 / 4150 : ℝ) * (X : ℝ) ^ (10101 / 33200 : ℝ) =
          (X : ℝ) ^ (7 / 16 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have h2 : 48 * (X : ℝ) ^ (553 / 4150 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ) := by
        calc 48 * (X : ℝ) ^ (553 / 4150 : ℝ)
            ≤ (X : ℝ) ^ (10101 / 33200 : ℝ) * (X : ℝ) ^ (553 / 4150 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) ^ (7 / 16 : ℝ) := by rw [mul_comm, hprod]
      have hV_pos : (0 : ℝ) < (X : ℝ) ^ (553 / 4150 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      linarith only [hV_bd.2, hA_lo_half, h2, hV_pos]
    exact_mod_cast hV3
  have hV3_lt_Alo : V_cut ^ 3 ≤ A_lo := by
    have hgap : (4 : ℝ) ≤ (X : ℝ) ^ (1253 / 33200 : ℝ) := by
      have h := rpow_ge_of_two_pow_200000_t185 hX (1253 / 33200 : ℝ) (by norm_num)
      have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (200000 * (1253 / 33200 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) := by norm_num
      rw [h2] at h1; exact h1.trans h
    have hV3_le : ((V_cut ^ 3 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1659 / 4150 : ℝ) := by
      have h1 : (V_cut : ℝ) ^ 3 ≤ ((X : ℝ) ^ (553 / 4150 : ℝ)) ^ 3 := by
        have := hV_bd.2
        have hVnn : 0 ≤ (V_cut : ℝ) := Nat.cast_nonneg _
        gcongr
      have h2 : ((X : ℝ) ^ (553 / 4150 : ℝ)) ^ 3 = (X : ℝ) ^ (1659 / 4150 : ℝ) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (553 / 4150 : ℝ)), ← Real.rpow_mul hX_pos.le]
        norm_num
      push_cast; exact h1.trans_eq h2
    have hprod : (X : ℝ) ^ (1659 / 4150 : ℝ) * (X : ℝ) ^ (1253 / 33200 : ℝ) =
        (X : ℝ) ^ (7 / 16 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have h4 : 4 * (X : ℝ) ^ (1659 / 4150 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ) := by
      calc 4 * (X : ℝ) ^ (1659 / 4150 : ℝ)
          ≤ (X : ℝ) ^ (1253 / 33200 : ℝ) * (X : ℝ) ^ (1659 / 4150 : ℝ) :=
            mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (7 / 16 : ℝ) := by rw [mul_comm, hprod]
    have hR : ((V_cut ^ 3 : ℕ) : ℝ) ≤ (A_lo : ℝ) := by
      have hpos : (0 : ℝ) < (X : ℝ) ^ (1659 / 4150 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      linarith only [hV3_le, h4, hA_lo_half, hpos]
    exact_mod_cast hR
  have hA_hi_le_X : A_hi ≤ X := by
    have h1 : (A_hi : ℝ) ≤ (B_max : ℝ) * (A_hi : ℝ) := by
      have : (1 : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hB1
      nlinarith only [this, (Nat.cast_nonneg A_hi : 0 ≤ (A_hi : ℝ))]
    have h2 : (X : ℝ) ^ (64 / 113 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (64 / 113 : ℝ) ≤ 1)
    exact_mod_cast (h1.trans (hBA_hi.trans h2))
  have hJ_le_X : J ≤ X := by
    have h2 : (X : ℝ) ^ (188 / 2825 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (188 / 2825 : ℝ) ≤ 1)
    exact_mod_cast (hJ_hi.trans h2)
  have hV_le_X : V_cut ≤ X := by
    have h2 : (X : ℝ) ^ (553 / 4150 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (553 / 4150 : ℝ) ≤ 1)
    exact_mod_cast (hV_bd.2.trans h2)
  have hlog_le_L1 : ∀ k : ℕ, 1 ≤ k → k ≤ X → Real.log (k : ℝ) ≤ L1 := by
    intro k hk1 hkX
    have h1 : Real.log (k : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkX)
    dsimp [L1]; linarith only [h1]
  -- Vaughan algebraic split for every `q₁ ∈ Ioc A_lo A_hi`:
  let c1 : ℕ → ℝ := fun a ↦ (ArithmeticFunction.moebius a : ℝ)
  let wr1 : ℕ → ℝ := fun r ↦ if r ≤ X then Real.log (r : ℝ) else Real.log (X : ℝ)
  let c2 : ℕ → ℝ := fun a ↦ if a ≤ V_cut then vaughanTypeICoeff V_cut a else 0
  let wr2 : ℕ → ℝ := fun _ ↦ 1
  let αI2b : ℕ → ℝ := fun m ↦ if m ≤ V_cut ^ 2 then χ m * vaughanTypeICoeff V_cut m else 0
  let βI2b : ℕ → ℝ := fun r ↦ χ r
  let αII : ℕ → ℝ := fun m ↦ χ m * vaughanTypeIICoeff V_cut m
  let βII : ℕ → ℝ := fun r ↦ if r ≤ A_hi then χ r * ArithmeticFunction.vonMangoldt r else 0
  have hvaughan_q : ∀ q₁ ∈ Finset.Ioc A_lo A_hi,
      χ q₁ * ArithmeticFunction.vonMangoldt q₁ =
        (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
          (χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2)) -
        (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
          (χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2)) -
        (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          αI2b mr.1 * βI2b mr.2) -
        (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          αII mr.1 * βII mr.2) := by
    intro q₁ hq₁
    have hq_mem := Finset.mem_Ioc.mp hq₁
    have hVq : V_cut < q₁ := lt_of_lt_of_le hV_lt_Alo hq_mem.1.le
    rw [vaughan_vonMangoldt_eq hV1 hVq]
    have hS1 :
        χ q₁ * (∑ ab ∈ q₁.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ V_cut),
          (ArithmeticFunction.moebius ab.1 : ℝ) * Real.log (ab.2 : ℝ)) =
        ∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
          (χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mr hmr ↦ ?_
      have hda := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmr).1
      have hmr2_le : mr.2 ≤ X := by
        have hm1 : 1 ≤ mr.1 := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hda; omega)
        have : mr.2 ≤ mr.1 * mr.2 := Nat.le_mul_of_pos_left _ hm1
        rw [hda.1] at this; exact this.trans (hq_mem.2.trans hA_hi_le_X)
      dsimp [c1, wr1]
      rw [if_pos hmr2_le, ← hda.1, hχ_mul]
      ring
    have hS2 :
        χ q₁ * (∑ mb ∈ q₁.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2),
          vaughanTypeICoeff V_cut mb.1) =
        (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
          (χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2)) +
        (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          αI2b mr.1 * βI2b mr.2) := by
      have hsplit_V2 :
          q₁.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut ^ 2) =
          q₁.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut) ∪
          q₁.divisorsAntidiagonal.filter (fun mb ↦ V_cut < mb.1 ∧ mb.1 ≤ V_cut ^ 2) := by
        ext mb
        simp only [Finset.mem_filter, Finset.mem_union]
        have hV_le_sq : V_cut ≤ V_cut ^ 2 := by nlinarith only [hV1]
        by_cases h0 : mb ∈ q₁.divisorsAntidiagonal
        · by_cases h1 : mb.1 ≤ V_cut <;> by_cases h2 : mb.1 ≤ V_cut ^ 2 <;> simp [h0, h1, h2]
          exact fun h ↦ absurd (h.trans hV_le_sq) h2
        · simp [h0]
      have hdisj : Disjoint
          (q₁.divisorsAntidiagonal.filter (fun mb ↦ mb.1 ≤ V_cut))
          (q₁.divisorsAntidiagonal.filter (fun mb ↦ V_cut < mb.1 ∧ mb.1 ≤ V_cut ^ 2)) := by
        rw [Finset.disjoint_left]
        intro mb h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      rw [hsplit_V2, Finset.sum_union hdisj, mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mr hmr ↦ ?_
        have hmf := Finset.mem_filter.mp hmr
        have hda := Nat.mem_divisorsAntidiagonal.mp hmf.1
        dsimp [c2, wr2]
        rw [if_pos hmf.2, ← hda.1, hχ_mul]
        ring
      · have hsub_filt :
            (q₁.divisorsAntidiagonal.filter (fun mb ↦ V_cut < mb.1 ∧ mb.1 ≤ V_cut ^ 2)) ⊆
            (q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2)) := by
          intro mr hmr
          have hmf := Finset.mem_filter.mp hmr
          have hda := Nat.mem_divisorsAntidiagonal.mp hmf.1
          have hr_gt : V_cut < mr.2 := by
            by_contra hle
            have hr_le : mr.2 ≤ V_cut := by omega
            have hmul_le : mr.1 * mr.2 ≤ V_cut ^ 2 * V_cut := Nat.mul_le_mul hmf.2.2 hr_le
            rw [hda.1, show V_cut ^ 2 * V_cut = V_cut ^ 3 by ring] at hmul_le
            omega
          exact Finset.mem_filter.mpr ⟨hmf.1, hmf.2.1, hr_gt⟩
        rw [Finset.mul_sum]
        have hcon1 :
            (∑ x ∈ q₁.divisorsAntidiagonal.filter (fun mb ↦ V_cut < mb.1 ∧ mb.1 ≤ V_cut ^ 2),
              χ q₁ * vaughanTypeICoeff V_cut x.1) =
            ∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mb ↦ V_cut < mb.1 ∧ mb.1 ≤ V_cut ^ 2),
              αI2b mr.1 * βI2b mr.2 := by
          refine Finset.sum_congr rfl fun mr hmr ↦ ?_
          have hmf := Finset.mem_filter.mp hmr
          have hda := Nat.mem_divisorsAntidiagonal.mp hmf.1
          dsimp [αI2b, βI2b]
          rw [if_pos hmf.2.2, ← hda.1, hχ_mul]
          ring
        rw [hcon1]
        refine Finset.sum_subset hsub_filt fun mr hmr hnot ↦ ?_
        have hmf := Finset.mem_filter.mp hmr
        have hgt : ¬ mr.1 ≤ V_cut ^ 2 := by
          intro hle
          exact hnot (Finset.mem_filter.mpr ⟨hmf.1, hmf.2.1, hle⟩)
        dsimp [αI2b]
        rw [if_neg hgt, zero_mul]
    have hS3 :
        χ q₁ * (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          vaughanTypeIICoeff V_cut mr.1 * ArithmeticFunction.vonMangoldt mr.2) =
        ∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
          αII mr.1 * βII mr.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mr hmr ↦ ?_
      have hmf := Finset.mem_filter.mp hmr
      have hda := Nat.mem_divisorsAntidiagonal.mp hmf.1
      have hmr2_le : mr.2 ≤ A_hi := by
        have hm1 : 1 ≤ mr.1 := by omega
        have : mr.2 ≤ mr.1 * mr.2 := Nat.le_mul_of_pos_left _ hm1
        rw [hda.1] at this; exact this.trans hq_mem.2
      dsimp [αII, βII]
      rw [if_pos hmr2_le, ← hda.1, hχ_mul]
      ring
    rw [mul_sub, mul_sub, hS1, hS2, hS3]
    ring
  -- Now bound each of the 4 Vaughan pieces summed over `h ∈ Icc 1 (2 * J)`!
  have hharm_H : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
    have hs := @sum_inv_Icc_one_le_t185 (2 * J) (by omega)
    have hlog_le : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) ?_
      exact_mod_cast (by omega : 2 * J ≤ 2 * X)
    have hlog2X : Real.log (2 * (X : ℝ)) ≤ L1 := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      dsimp [L1]; linarith only [hlog2]
    dsimp [L1] at hlog2X ⊢; linarith only [hs, hlog_le, hlog2X, hlogX_nn]
  -- Bounds on `c1, wr1, c2, wr2, αI2b, βI2b, αII, βII`
  have hc1_bd : ∀ a : ℕ, 1 ≤ a → |c1 a| ≤ L1 := fun a _ ↦ by
    have h1 : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact h1.trans hL1_ge1
  have hwr1_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ wr1 r := fun r hr ↦ by
    dsimp [wr1]
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast hr)
    · exact hlogX_nn
  have hwr1_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → wr1 i ≤ wr1 j := fun i j hi hij ↦ by
    dsimp [wr1]
    split_ifs with h1 h2 h2
    · exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
    · exact Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast h1)
    · exfalso; omega
    · exact le_rfl
  have hwr1_le : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * X → wr1 r ≤ L1 := fun r hr _ ↦ by
    dsimp [wr1]
    split_ifs with hrX
    · exact hlog_le_L1 r hr hrX
    · dsimp [L1]; linarith only [hlogX_nn]
  have hc2_bd : ∀ a : ℕ, 1 ≤ a → |c2 a| ≤ L1 := fun a ha ↦ by
    dsimp [c2]
    split_ifs with haV
    · exact (abs_vaughanTypeICoeff_le V_cut a).trans (hlog_le_L1 a ha (haV.trans hV_le_X))
    · simpa using hL1_ge1
  have hwr2_nn : ∀ r : ℕ, 1 ≤ r → 0 ≤ wr2 r := fun _ _ ↦ by dsimp [wr2]; norm_num
  have hwr2_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → wr2 i ≤ wr2 j := fun _ _ _ _ ↦ le_rfl
  have hwr2_le : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * X → wr2 r ≤ L1 := fun _ _ _ ↦ by
    dsimp [wr2]; exact hL1_ge1
  have hαI2b_bd : ∀ m : ℕ, 1 ≤ m → |αI2b m| ≤ (m.divisors.card : ℝ) * L1 := fun m hm ↦ by
    dsimp [αI2b]
    split_ifs with hmV2
    · have hm_le_X : m ≤ X := by
        have hV2_le : V_cut ^ 2 ≤ V_cut ^ 3 := by nlinarith only [hV1]
        have hAlo_le : A_lo ≤ A_hi := hA_lt.le
        exact hmV2.trans (hV2_le.trans (hV3_lt_Alo.trans (hAlo_le.trans hA_hi_le_X)))
      have h1 : |χ m * vaughanTypeICoeff V_cut m| ≤ L1 := by
        rw [abs_mul]
        have := mul_le_mul (hχ_abs m)
          ((abs_vaughanTypeICoeff_le V_cut m).trans (hlog_le_L1 m hm hm_le_X))
          (abs_nonneg _) (by positivity)
        simpa using this
      have hdiv1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        have : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        exact_mod_cast this
      exact h1.trans (le_mul_of_one_le_left (by positivity) hdiv1)
    · rw [abs_zero]; positivity
  have hβI2b_bd : ∀ r : ℕ, 1 ≤ r → |βI2b r| ≤ L1 := fun r _ ↦ (hχ_abs r).trans hL1_ge1
  have hαII_bd : ∀ m : ℕ, 1 ≤ m → |αII m| ≤ (m.divisors.card : ℝ) * L1 := fun m _ ↦ by
    dsimp [αII]; rw [abs_mul]
    have habs_II : |vaughanTypeIICoeff V_cut m| ≤ (m.divisors.card : ℝ) := by
      unfold vaughanTypeIICoeff
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ a ∈ m.divisors.filter (fun a ↦ a ≤ V_cut),
          |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        intro a _; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      calc ∑ a ∈ m.divisors.filter (fun a ↦ a ≤ V_cut), |(ArithmeticFunction.moebius a : ℝ)|
          ≤ ∑ _a ∈ m.divisors.filter (fun a ↦ a ≤ V_cut), (1 : ℝ) := Finset.sum_le_sum hpt
        _ = ((m.divisors.filter (fun a ↦ a ≤ V_cut)).card : ℝ) := by simp
        _ ≤ (m.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have h1 := mul_le_mul (hχ_abs m) habs_II (abs_nonneg _) (by positivity)
    rw [one_mul] at h1
    exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL1_ge1)
  have hβII_bd : ∀ r : ℕ, 1 ≤ r → |βII r| ≤ L1 := fun r hr ↦ by
    dsimp [βII]
    split_ifs with hrA
    · rw [abs_mul]
      have hΛ : |ArithmeticFunction.vonMangoldt r| ≤ Real.log (r : ℝ) := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log
      have h1 := mul_le_mul (hχ_abs r) (hΛ.trans (hlog_le_L1 r hr (hrA.trans hA_hi_le_X)))
        (abs_nonneg _) (by positivity)
      simpa using h1
    · rw [abs_zero]; positivity
  -- Type I pieces (I₁ and I₂a)
  have hI1_sum :
      (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
              (((χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) ≤
      115200000 * C₀ ^ 2 * L1 ^ 6 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
              (((χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ ≤
        28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
      intro h hh
      have hh_mem := Finset.mem_Icc.mp hh
      have hy_lo : (X : ℝ) / 4 ≤ (h : ℝ) * ((X : ℝ) / 4) := by
        have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
        nlinarith only [this, hX_pos]
      have hy_hi : (h : ℝ) * ((X : ℝ) / 4) ≤ 2 * (X : ℝ) ^ (3013 / 2825 : ℝ) := by
        have h1 : (h : ℝ) ≤ 2 * (X : ℝ) ^ (188 / 2825 : ℝ) := by
          have : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
          linarith only [this, hJ_hi]
        have h2 : (h : ℝ) * ((X : ℝ) / 4) ≤ (2 * (X : ℝ) ^ (188 / 2825 : ℝ)) * (X : ℝ) := by
          apply mul_le_mul h1 (by linarith only [hX_pos]) (by positivity) (by positivity)
        have h3 : (2 * (X : ℝ) ^ (188 / 2825 : ℝ)) * (X : ℝ) = 2 * (X : ℝ) ^ (3013 / 2825 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hX_pos.ne']; norm_num
        exact h2.trans_eq h3
      have hrewrite :
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
          ∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ a ∈ Finset.Icc 1 V_cut, ((χ a * c1 a : ℝ) : ℂ) *
              ∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
                ((wr1 r * χ r : ℝ) : ℂ) *
                Andrica.Vendor.e ((((h : ℝ) * ((X : ℝ) / 4)) / ((b * a : ℕ) : ℝ)) / (r : ℝ)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        have h1 :
            (∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              ∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                ((χ mr.1 * c1 mr.1 : ℝ) : ℂ) * (((wr1 mr.2 * χ mr.2 : ℝ) : ℂ) *
                  Andrica.Vendor.e ((((h : ℝ) * ((X : ℝ) / 4)) / ((b * mr.1 : ℕ) : ℝ)) / (mr.2 : ℝ))) := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun mr hmr ↦ ?_
          have hda := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmr).1
          rw [← hda.1]; push_cast; ring
        rw [h1, sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t185 A_lo A_hi V_cut
          (fun a r ↦ ((χ a * c1 a : ℝ) : ℂ) * (((wr1 r * χ r : ℝ) : ℂ) *
            Andrica.Vendor.e ((((h : ℝ) * ((X : ℝ) / 4)) / ((b * a : ℕ) : ℝ)) / (r : ℝ))))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hrewrite]
      exact norm_sum_convolved_typeI_band_le_t185 hχ_mul hχ_abs hTypeI hC₀ hdiv_le w' hw'_nn hw'_le
        c1 hc1_bd wr1 hwr1_nn hwr1_mono hwr1_le hX2 hXdiff hB1 hB_le hA_lo_half hA_lt hBA_hi
        hV1 hV_bd.2 hy_lo hy_hi
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
            (28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ))) *
            (28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * L1) * (28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hharm_H (by positivity)
      _ = 115200000 * C₀ ^ 2 * L1 ^ 6 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by ring
  have hI2a_sum :
      (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
              (((χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2) : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) ≤
      115200000 * C₀ ^ 2 * L1 ^ 6 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
    have hpt : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
              (((χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2) : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ ≤
        28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
      intro h hh
      have hh_mem := Finset.mem_Icc.mp hh
      have hy_lo : (X : ℝ) / 4 ≤ (h : ℝ) * ((X : ℝ) / 4) := by
        have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_mem.1
        nlinarith only [this, hX_pos]
      have hy_hi : (h : ℝ) * ((X : ℝ) / 4) ≤ 2 * (X : ℝ) ^ (3013 / 2825 : ℝ) := by
        have h1 : (h : ℝ) ≤ 2 * (X : ℝ) ^ (188 / 2825 : ℝ) := by
          have : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh_mem.2
          linarith only [this, hJ_hi]
        have h2 : (h : ℝ) * ((X : ℝ) / 4) ≤ (2 * (X : ℝ) ^ (188 / 2825 : ℝ)) * (X : ℝ) := by
          apply mul_le_mul h1 (by linarith only [hX_pos]) (by positivity) (by positivity)
        have h3 : (2 * (X : ℝ) ^ (188 / 2825 : ℝ)) * (X : ℝ) = 2 * (X : ℝ) ^ (3013 / 2825 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add_one hX_pos.ne']; norm_num
        exact h2.trans_eq h3
      have hrewrite :
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
          ∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ a ∈ Finset.Icc 1 V_cut, ((χ a * c2 a : ℝ) : ℂ) *
              ∑ r ∈ Finset.Ico (A_lo / a + 1) (A_hi / a + 1),
                ((wr2 r * χ r : ℝ) : ℂ) *
                Andrica.Vendor.e ((((h : ℝ) * ((X : ℝ) / 4)) / ((b * a : ℕ) : ℝ)) / (r : ℝ)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        have h1 :
            (∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              ∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                ((χ mr.1 * c2 mr.1 : ℝ) : ℂ) * (((wr2 mr.2 * χ mr.2 : ℝ) : ℂ) *
                  Andrica.Vendor.e ((((h : ℝ) * ((X : ℝ) / 4)) / ((b * mr.1 : ℕ) : ℝ)) / (mr.2 : ℝ))) := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun mr hmr ↦ ?_
          have hda := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hmr).1
          rw [← hda.1]; push_cast; ring
        rw [h1, sum_Ioc_divisorsAntidiagonal_filter_le_eq_sigma_t185 A_lo A_hi V_cut
          (fun a r ↦ ((χ a * c2 a : ℝ) : ℂ) * (((wr2 r * χ r : ℝ) : ℂ) *
            Andrica.Vendor.e ((((h : ℝ) * ((X : ℝ) / 4)) / ((b * a : ℕ) : ℝ)) / (r : ℝ))))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hrewrite]
      exact norm_sum_convolved_typeI_band_le_t185 hχ_mul hχ_abs hTypeI hC₀ hdiv_le w' hw'_nn hw'_le
        c2 hc2_bd wr2 hwr2_nn hwr2_mono hwr2_le hX2 hXdiff hB1 hB_le hA_lo_half hA_lt hBA_hi
        hV1 hV_bd.2 hy_lo hy_hi
    calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
        ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
            (28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) :=
          Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left (hpt h hh) (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ))) *
            (28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * L1) * (28800000 * C₀ ^ 2 * L1 ^ 5 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hharm_H (by positivity)
      _ = 115200000 * C₀ ^ 2 * L1 ^ 6 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by ring
  -- Type II pieces (I₂b and II)
  have hI2b_sum := norm_sum_convolved_typeII_band_le_t185 hC₀ hdiv_le w' αI2b βI2b
    hw'_nn hw'_le (X := X) (B_max := B_max) (A_lo := A_lo) (A_hi := A_hi) (V_cut := V_cut) (J := J)
    hαI2b_bd hβI2b_bd hX hB1 hB_le hA_lo_half hA_lt hBA_hi
    hV_bd.1 hV_bd.2 hV_lt_Alo hJ_hi hJ2
  have hII_sum := norm_sum_convolved_typeII_band_le_t185 hC₀ hdiv_le w' αII βII
    hw'_nn hw'_le (X := X) (B_max := B_max) (A_lo := A_lo) (A_hi := A_hi) (V_cut := V_cut) (J := J)
    hαII_bd hβII_bd hX hB1 hB_le hA_lo_half hA_lt hBA_hi
    hV_bd.1 hV_bd.2 hV_lt_Alo hJ_hi hJ2
  -- Combine all 4 terms
  have htri_tot :
      (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            ((χ q₁ * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) ≤
      115200000 * C₀ ^ 2 * L1 ^ 6 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) +
      115200000 * C₀ ^ 2 * L1 ^ 6 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) +
      2000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) +
      2000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) := by
    have hsplit_h : ∀ h : ℕ,
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            ((χ q₁ * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ ≤
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
              (((χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ +
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
              (((χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2) : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ +
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((αI2b mr.1 * βI2b mr.2 : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ +
        ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
          ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
            (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
              ((αII mr.1 * βII mr.2 : ℝ) : ℂ)) *
            Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ := by
      intro h
      have heq_h :
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              ((χ q₁ * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) -
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) -
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((αI2b mr.1 * βI2b mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) -
          (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((αII mr.1 * βII mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← mul_sub, ← mul_sub, ← mul_sub]; congr 1
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
        rw [← sub_mul, ← sub_mul, ← sub_mul]; congr 1
        push_cast [hvaughan_q q₁ hq₁]
        simp only [Complex.ofReal_sub, Complex.ofReal_sum]
      rw [heq_h]
      have ha := norm_sub_le (_ - _ - _) _
      have hb := norm_sub_le (_ - _) _
      have hc := norm_sub_le _ _
      linarith only [ha, hb, hc]
    have hsum4 :
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              ((χ q₁ * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) ≤
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c1 mr.1) * (wr1 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) +
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ mr.1 ≤ V_cut),
                (((χ mr.1 * c2 mr.1) * (wr2 mr.2 * χ mr.2) : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) +
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((αI2b mr.1 * βI2b mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) +
        (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
          ‖∑ b ∈ (Finset.Icc 1 B_max).filter Odd, (w' b : ℂ) *
            ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
              (∑ mr ∈ q₁.divisorsAntidiagonal.filter (fun mr ↦ V_cut < mr.1 ∧ V_cut < mr.2),
                ((αII mr.1 * βII mr.2 : ℝ) : ℂ)) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [← mul_add, ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hsplit_h h) (by positivity)
    linarith only [hsum4, hI1_sum, hI2a_sum, hI2b_sum, hII_sum]
  have hC2_le_C4 : C₀ ^ 2 ≤ C₀ ^ 4 := by
    have : 1 ≤ C₀ ^ 2 := by nlinarith only [hC₀]
    nlinarith only [this]
  have hL6_le_L11 : L1 ^ 6 ≤ L1 ^ 11 := pow_le_pow_right₀ hL1_ge1 (by omega)
  have hX_exp : (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) ≤
      (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hI_le : 115200000 * C₀ ^ 2 * L1 ^ 6 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) ≤
      115200000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
    gcongr
  have hII_le : 2000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (468711 / 937900 + 1 / 200000 : ℝ) ≤
      2000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by
    gcongr
  have hC4X_nn : 0 ≤ C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by positivity
  linarith only [htri_tot, hI_le, hII_le, hC4X_nn]

/-- **T185.1 (Convolved Odd-Weighted `1 (mod 4)` Shifted Prime Sawtooth Bound `O(X^{24999/50000})`)**:
For arbitrary odd-supported weights `|w b| ≤ d(b)^2` with `B_max ≤ X^{15/113}`, `⌊X^{7/16}⌋ ≤ A_lo`,
`B_max * A_hi ≤ X^{64/113}`, and any shift `c ≤ 3`, the convolved `1 (mod 4)` prime sawtooth
sum is bounded unconditionally by `C * X^{24999/50000}`. -/
theorem exists_abs_sum_convolved_odd_one_mod_four_prime_fract_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X B_max A_lo A_hi : ℕ), 1 ≤ X →
        (B_max : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ) →
        Nat.floor ((X : ℝ) ^ (7 / 16 : ℝ)) ≤ A_lo →
        (B_max : ℝ) * (A_hi : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) →
        ∀ (w : ℕ → ℝ), (∀ b : ℕ, |w b| ≤ (b.divisors.card : ℝ) ^ 2) →
        ∀ c : ℕ, c ≤ 3 →
          |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
            w b *
              ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                Real.log (q₁ : ℝ) *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
            C * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
  obtain ⟨C₀, hC₀, hdiv_le⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000)
  have hχ1_abs : ∀ n : ℕ, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hχ4_abs : ∀ n : ℕ, |chiFourReal n| ≤ 1 := fun n ↦ by
    unfold chiFourReal; split_ifs <;> norm_num
  have hTypeI_1 : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, ((w b * (1 : ℝ) : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
    intro D B y w hD24 hDB hB2 hy hw_nn hwB hw_mono
    have h1 := norm_sum_typeI_weyl_one_sixth_all_pos_le w (by omega : 5 ≤ D) hDB hB2 hy
      hw_nn hwB hw_mono
    have h1' : ‖∑ b ∈ Finset.Ico D B, ((w b * (1 : ℝ) : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        2 * w B * (8 * ((D : ℝ) ^ 2 / y) + 4000 * y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) := by
      simpa [mul_one] using h1
    have hD_nn : 0 ≤ (D : ℝ) ^ 2 / y := by positivity
    have hyD_nn : 0 ≤ y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
    nlinarith only [h1', hwB, hD_nn, hyD_nn]
  have hTypeI_4 : ∀ {D B : ℕ} {y : ℝ} (w : ℕ → ℝ),
      24 ≤ D → D ≤ B → B ≤ 2 * D → 0 < y →
      (∀ b ∈ Finset.Ico D B, 0 ≤ w b) → 0 ≤ w B →
      (∀ ⦃i j : ℕ⦄, D ≤ i → i ≤ j → j ≤ B → w i ≤ w j) →
      ‖∑ b ∈ Finset.Ico D B, ((w b * chiFourReal b : ℝ) : ℂ) * Andrica.Vendor.e (y / (b : ℝ))‖ ≤
        200000 * w B * ((D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)) :=
    fun w hD24 hDB hB2 hy hw_nn hwB hw_mono ↦
      norm_sum_typeI_chiFourReal_weyl_one_sixth_all_pos_le w hD24 hDB hB2 hy hw_nn hwB hw_mono
  set C_big : ℝ :=
    max ((2 : ℝ) ^ 800000 * 200000)
      (2 * ((1000000 : ℝ) ^ 11 * 12000000000000 * C₀ ^ 4 + 240000 * C₀ ^ 2 + 1200000 * C₀ ^ 2))
  refine ⟨C_big, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro X B_max A_lo A_hi hX1 hB_le hA_lo hBA_hi w hw_abs c hc
  by_cases htrivial : B_max = 0 ∨ A_hi ≤ A_lo
  · have hzero :
        (∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w b *
            ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
              Real.log (q₁ : ℝ) *
                (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) = 0 := by
      rcases htrivial with hB0 | hA0
      · subst hB0; simp
      · have hemp : Finset.Ioc A_lo A_hi = ∅ := Finset.Ioc_eq_empty (by omega)
        simp [hemp]
    rw [hzero, abs_zero]
    positivity
  have hB1 : 1 ≤ B_max := by omega
  have hA_lt : A_lo < A_hi := by omega
  have hX1_R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1_R]
  by_cases hX_big : (2 : ℝ) ^ (200000 : ℝ) ≤ (X : ℝ)
  · have hA_hi_le_X : A_hi ≤ X := by
      have h1 : (A_hi : ℝ) ≤ (B_max : ℝ) * (A_hi : ℝ) := by
        have : (1 : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hB1
        nlinarith only [this, (Nat.cast_nonneg A_hi : 0 ≤ (A_hi : ℝ))]
      have h2 : (X : ℝ) ^ (64 / 113 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num : (64 / 113 : ℝ) ≤ 1)
      exact_mod_cast (h1.trans (hBA_hi.trans h2))
    have hB_le_X : B_max ≤ X := by
      have h2 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num : (15 / 113 : ℝ) ≤ 1)
      exact_mod_cast (hB_le.trans h2)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1_R
    set L1 : ℝ := 1 + Real.log (X : ℝ)
    have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
    obtain ⟨hX2, _, hJ_rpow, _, _, hAlo_rpow, _⟩ := rpow_bounds_of_two_pow_200000_t185 hX_big
    set J : ℕ := Nat.floor ((X : ℝ) ^ (188 / 2825 : ℝ))
    have hJ_bd := floor_bounds_of_ge_t185 (by linarith only [hJ_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (188 / 2825 : ℝ))
    have hJ2 : 2 ≤ J := by
      have : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; linarith only [hJ_bd.1, hJ_rpow]
      exact_mod_cast this
    have hnonneg_case : ∀ (w' : ℕ → ℝ),
        (∀ b : ℕ, 0 ≤ w' b) → (∀ b : ℕ, w' b ≤ (b.divisors.card : ℝ) ^ 2) →
        |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w' b *
            ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
              Real.log (q₁ : ℝ) *
                (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
          ((1000000 : ℝ) ^ 11 * 12000000000000 * C₀ ^ 4 + 240000 * C₀ ^ 2 + 1200000 * C₀ ^ 2) *
            (X : ℝ) ^ (24999 / 50000 : ℝ) := by
      intro w' hw'_nn hw'_le
      have hb_sum : ∑ b ∈ (Finset.Icc 1 B_max).filter Odd, w' b ≤
          (B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) := by
        have hpt_b : ∀ b ∈ (Finset.Icc 1 B_max).filter Odd,
            w' b ≤ C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
          intro b hb
          have hb_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
          have hbX : b ≤ X := hb_mem.2.trans hB_le_X
          have hd1 : (b.divisors.card : ℝ) ≤ C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
            (hdiv_le b hb_mem.1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hbX) (by norm_num))
              (by linarith only [hC₀]))
          have hd2 : (b.divisors.card : ℝ) ^ 2 ≤ (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 := by gcongr
          have hsq : (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 =
              C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
            rw [mul_pow, rpow_sq_eq_t185 hX_pos.le]; norm_num
          exact (hw'_le b).trans (hd2.trans_eq hsq)
        have hcard_b : ((Finset.Icc 1 B_max).filter Odd).card ≤ B_max :=
          (Finset.card_filter_le _ _).trans (by simp)
        calc ∑ b ∈ (Finset.Icc 1 B_max).filter Odd, w' b
            ≤ ∑ _b ∈ (Finset.Icc 1 B_max).filter Odd,
                (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) := Finset.sum_le_sum hpt_b
          _ = (((Finset.Icc 1 B_max).filter Odd).card : ℝ) *
                (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_b) (by positivity)
      let w₁ : ℕ → ℝ := fun q₁ ↦ if q₁ % 4 = 1 then ArithmeticFunction.vonMangoldt q₁ else 0
      have hw₁_nn : ∀ q₁ : ℕ, 0 ≤ w₁ q₁ := fun q₁ ↦ by
        dsimp [w₁]; split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      -- 1) Replace primes by `w₁` (prime powers cost `≤ O(B_max * √A_hi * log X)`)
      have hpp_diff :
          |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
            w' b *
              ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                Real.log (q₁ : ℝ) *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) -
            ∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
              w' b *
                ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
                  w₁ q₁ *
                    (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
          10 * C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
        have hq_diff : ∀ b : ℕ,
            |(∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                Real.log (q₁ : ℝ) *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) -
              (∑ q₁ ∈ Finset.Ioc A_lo A_hi,
                w₁ q₁ *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2))| ≤
            ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ ¬ q.Prime),
              ArithmeticFunction.vonMangoldt q₁ := by
          intro b
          have hP_eq :
              (∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                Real.log (q₁ : ℝ) *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) =
              ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter Nat.Prime,
                w₁ q₁ *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) := by
            rw [← Finset.sum_filter (p := (fun q ↦ q % 4 = 1))]
            have hcon_filt :
                ((Finset.Ioc A_lo A_hi).filter Nat.Prime).filter (fun q ↦ q % 4 = 1) =
                (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1) := by
              ext q; simp only [Finset.mem_filter]; tauto
            rw [hcon_filt]
            refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
            have hq := (Finset.mem_filter.mp hq₁).2
            dsimp [w₁]
            rw [if_pos hq.2, ArithmeticFunction.vonMangoldt_apply_prime hq.1]
          have hsplit_q :
              (∑ q₁ ∈ Finset.Ioc A_lo A_hi,
                w₁ q₁ *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) =
              (∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter Nat.Prime,
                w₁ q₁ *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) +
              (∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ ¬ q.Prime),
                w₁ q₁ *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) :=
            (Finset.sum_filter_add_sum_filter_not (Finset.Ioc A_lo A_hi) Nat.Prime _).symm
          rw [hP_eq, hsplit_q, sub_add_cancel_left, abs_neg]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q₁ _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hw₁_nn q₁)]
          have hfr : |Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2| ≤ 1 / 2 := by
            have h0 := Int.fract_nonneg (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ))
            have h1 := Int.fract_lt_one (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ))
            rw [abs_le]; constructor <;> linarith
          have hw1_le : w₁ q₁ ≤ ArithmeticFunction.vonMangoldt q₁ := by
            dsimp [w₁]; split_ifs
            · exact le_rfl
            · exact ArithmeticFunction.vonMangoldt_nonneg
          calc w₁ q₁ * |Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2|
              ≤ w₁ q₁ * 1 := mul_le_mul_of_nonneg_left (hfr.trans (by norm_num)) (hw₁_nn q₁)
            _ = w₁ q₁ := mul_one _
            _ ≤ ArithmeticFunction.vonMangoldt q₁ := hw1_le
        have hpsi_bd :
            ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ ¬ q.Prime),
              ArithmeticFunction.vonMangoldt q₁ ≤
            4 * Real.sqrt (A_hi : ℝ) * Real.log ((A_hi : ℝ) + 2) := by
          have hsub : (Finset.Ioc A_lo A_hi).filter (fun q ↦ ¬ q.Prime) ⊆
              (Finset.Icc 2 A_hi).filter (fun q ↦ ¬ q.Prime) := by
            intro q₁ hq₁
            have h1 := Finset.mem_filter.mp hq₁
            have h2 := Finset.mem_Ioc.mp h1.1
            have hAlo_ge2 : 2 ≤ A_lo := by
              have : (16 : ℝ) ≤ (A_lo : ℝ) := by
                have hbd := floor_bounds_of_ge_t185 (by linarith only [hAlo_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ))
                have : (Nat.floor ((X : ℝ) ^ (7 / 16 : ℝ)) : ℝ) ≤ (A_lo : ℝ) := by exact_mod_cast hA_lo
                linarith only [hbd.1, hAlo_rpow, this]
              exact_mod_cast (by linarith only [this] : (2 : ℝ) ≤ (A_lo : ℝ))
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2.2⟩, h1.2⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            ArithmeticFunction.vonMangoldt_nonneg).trans (psi_sub_theta_le_t185 A_hi)
        have hBsqrt_bd : (B_max : ℝ) * Real.sqrt (A_hi : ℝ) ≤ (X : ℝ) ^ (79 / 226 : ℝ) := by
          have hsq : ((B_max : ℝ) * Real.sqrt (A_hi : ℝ)) ^ 2 ≤ ((X : ℝ) ^ (79 / 226 : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), rpow_sq_eq_t185 hX_pos.le]
            have hprod : (B_max : ℝ) ^ 2 * (A_hi : ℝ) = (B_max : ℝ) * ((B_max : ℝ) * (A_hi : ℝ)) := by ring
            rw [hprod]
            have h1 := mul_le_mul hB_le hBA_hi (by positivity) (by positivity)
            have h2 : (X : ℝ) ^ (15 / 113 : ℝ) * (X : ℝ) ^ (64 / 113 : ℝ) =
                (X : ℝ) ^ (2 * (79 / 226 : ℝ)) := by
              rw [← Real.rpow_add hX_pos]; norm_num
            exact h1.trans_eq h2
          exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
        have hlog_A2 : Real.log ((A_hi : ℝ) + 2) ≤ 1000000 * (X : ℝ) ^ (1 / 1000000 : ℝ) := by
          have h1 : (A_hi : ℝ) + 2 ≤ 2 * (X : ℝ) := by
            have : (A_hi : ℝ) ≤ (X : ℝ) := by exact_mod_cast hA_hi_le_X
            linarith only [this, hX1_R]
          have h2 : Real.log ((A_hi : ℝ) + 2) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by positivity) h1
          have h3 : Real.log (2 * (X : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
            rw [Real.log_mul (by norm_num) hX_pos.ne']
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            linarith only [hlog2]
          exact (h2.trans h3).trans (one_add_log_le_rpow_1000000_t185 hX1_R)
        have hsum_diff :
            |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
              w' b *
                ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                  Real.log (q₁ : ℝ) *
                    (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) -
              ∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
                w' b *
                  ∑ q₁ ∈ Finset.Ioc A_lo A_hi,
                    w₁ q₁ *
                      (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
            ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) *
              (4 * Real.sqrt (A_hi : ℝ) * Real.log ((A_hi : ℝ) + 2)) := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
                |w' b * _ - w' b * _|
              = ∑ b ∈ (Finset.Icc 1 B_max).filter Odd, w' b * |_ - _| := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [← mul_sub, abs_mul, abs_of_nonneg (hw'_nn b)]
            _ ≤ ∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
                  w' b * (4 * Real.sqrt (A_hi : ℝ) * Real.log ((A_hi : ℝ) + 2)) :=
                Finset.sum_le_sum fun b _ ↦
                  mul_le_mul_of_nonneg_left ((hq_diff b).trans hpsi_bd) (hw'_nn b)
            _ = (∑ b ∈ (Finset.Icc 1 B_max).filter Odd, w' b) *
                  (4 * Real.sqrt (A_hi : ℝ) * Real.log ((A_hi : ℝ) + 2)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) *
                  (4 * Real.sqrt (A_hi : ℝ) * Real.log ((A_hi : ℝ) + 2)) :=
                mul_le_mul_of_nonneg_right hb_sum (by positivity)
        have hfinal :
            ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) *
              (4 * Real.sqrt (A_hi : ℝ) * Real.log ((A_hi : ℝ) + 2)) ≤
            10 * C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
          have hrearr :
              ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) *
                (4 * Real.sqrt (A_hi : ℝ) * Real.log ((A_hi : ℝ) + 2)) =
              4 * C₀ ^ 2 * ((B_max : ℝ) * Real.sqrt (A_hi : ℝ)) *
                Real.log ((A_hi : ℝ) + 2) * (X : ℝ) ^ (1 / 500000 : ℝ) := by ring
          rw [hrearr]
          have h1 : 4 * C₀ ^ 2 * ((B_max : ℝ) * Real.sqrt (A_hi : ℝ)) *
                Real.log ((A_hi : ℝ) + 2) * (X : ℝ) ^ (1 / 500000 : ℝ) ≤
              4 * C₀ ^ 2 * (X : ℝ) ^ (79 / 226 : ℝ) *
                (1000000 * (X : ℝ) ^ (1 / 1000000 : ℝ)) * (X : ℝ) ^ (1 / 500000 : ℝ) := by
            have hC2_nn : 0 ≤ 4 * C₀ ^ 2 := by positivity
            have ha := mul_le_mul_of_nonneg_left hBsqrt_bd hC2_nn
            have hb := mul_le_mul ha hlog_A2 (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (A_hi : ℝ) + 2 := by linarith [Nat.cast_nonneg A_hi]
              exact this)) (by positivity)
            exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hX_pos.le _)
          have h2 : 4 * C₀ ^ 2 * (X : ℝ) ^ (79 / 226 : ℝ) *
                (1000000 * (X : ℝ) ^ (1 / 1000000 : ℝ)) * (X : ℝ) ^ (1 / 500000 : ℝ) =
              4000000 * C₀ ^ 2 * (X : ℝ) ^ (79 / 226 + 3 / 1000000 : ℝ) := by
            rw [show 4 * C₀ ^ 2 * (X : ℝ) ^ (79 / 226 : ℝ) *
                  (1000000 * (X : ℝ) ^ (1 / 1000000 : ℝ)) * (X : ℝ) ^ (1 / 500000 : ℝ) =
                4000000 * C₀ ^ 2 *
                  ((X : ℝ) ^ (79 / 226 : ℝ) *
                    ((X : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 500000 : ℝ))) by ring,
              ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            norm_num
          have h3 : (4000000 : ℝ) * (X : ℝ) ^ (79 / 226 + 3 / 1000000 : ℝ) ≤
              10 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
            have hgap : (400000 : ℝ) ≤ (X : ℝ) ^ (24999 / 50000 - (79 / 226 + 3 / 1000000) : ℝ) := by
              have h := rpow_ge_of_two_pow_200000_t185 hX_big
                (24999 / 50000 - (79 / 226 + 3 / 1000000) : ℝ) (by norm_num)
              have h1' : (2 : ℝ) ^ (20 : ℝ) ≤
                  (2 : ℝ) ^ (200000 * (24999 / 50000 - (79 / 226 + 3 / 1000000) : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              have h2' : (400000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) := by norm_num
              exact h2'.trans (h1'.trans h)
            have hmul := mul_le_mul_of_nonneg_right hgap
              (Real.rpow_nonneg hX_pos.le (79 / 226 + 3 / 1000000 : ℝ))
            have hexp : (X : ℝ) ^ (24999 / 50000 - (79 / 226 + 3 / 1000000) : ℝ) *
                (X : ℝ) ^ (79 / 226 + 3 / 1000000 : ℝ) = (X : ℝ) ^ (24999 / 50000 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; norm_num
            rw [hexp] at hmul
            linarith only [hmul]
          have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C₀ ^ 2)
          linarith only [h1, h2, h3']
        exact hsum_diff.trans hfinal
      -- 2) Apply `abs_sum_mul_fract_sub_half_le_trig_sum` (`T92.2`) to `(w', w₁)` encoded as `ℕ`
      set M_enc : ℕ := A_hi + 1
      let B_set : Finset ℕ := (Finset.Icc 1 B_max).filter Odd
      let Q_set : Finset ℕ := Finset.Ioc A_lo A_hi
      let S_nat : Finset ℕ := (B_set ×ˢ Q_set).image (fun bq ↦ bq.1 * M_enc + bq.2)
      let W_nat : ℕ → ℝ := fun d ↦ w' (d / M_enc) * w₁ (d % M_enc)
      let f_nat : ℕ → ℝ := fun d ↦
        ((X + c * (d / M_enc) * (d % M_enc) : ℕ) : ℝ) / ((4 * (d / M_enc) * (d % M_enc) : ℕ) : ℝ)
      have hW_nn : ∀ d ∈ S_nat, 0 ≤ W_nat d := fun d _ ↦
        mul_nonneg (hw'_nn _) (hw₁_nn _)
      have henc_inj : Set.InjOn (fun bq : ℕ × ℕ ↦ bq.1 * M_enc + bq.2) (B_set ×ˢ Q_set : Set (ℕ × ℕ)) := by
        intro bq₁ h1 bq₂ h2 heq
        have hq1 : bq₁.2 < M_enc := by
          have := (Finset.mem_Ioc.mp (Finset.mem_product.mp h1).2).2
          omega
        have hq2 : bq₂.2 < M_enc := by
          have := (Finset.mem_Ioc.mp (Finset.mem_product.mp h2).2).2
          omega
        have hdiv : bq₁.1 = bq₂.1 := by
          have := congrArg (· / M_enc) heq
          simpa [Nat.mul_add_div (by omega : 0 < M_enc), Nat.div_eq_of_lt hq1,
            Nat.div_eq_of_lt hq2] using this
        have hmod : bq₁.2 = bq₂.2 := by
          have := congrArg (· % M_enc) heq
          simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] using this
        ext <;> assumption
      have hS_rew : ∀ (g : ℕ → ℕ → ℝ),
          ∑ d ∈ S_nat, g (d / M_enc) (d % M_enc) = ∑ b ∈ B_set, ∑ q₁ ∈ Q_set, g b q₁ := by
        intro g
        rw [Finset.sum_image henc_inj, Finset.sum_product']
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
        have hq_lt : q₁ < M_enc := by have := (Finset.mem_Ioc.mp hq₁).2; omega
        rw [Nat.mul_add_div (by omega : 0 < M_enc), Nat.div_eq_of_lt hq_lt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hq_lt]
      have hS_rew_C : ∀ (g : ℕ → ℕ → ℂ),
          ∑ d ∈ S_nat, g (d / M_enc) (d % M_enc) = ∑ b ∈ B_set, ∑ q₁ ∈ Q_set, g b q₁ := by
        intro g
        rw [Finset.sum_image henc_inj, Finset.sum_product']
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
        have hq_lt : q₁ < M_enc := by have := (Finset.mem_Ioc.mp hq₁).2; omega
        rw [Nat.mul_add_div (by omega : 0 < M_enc), Nat.div_eq_of_lt hq_lt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hq_lt]
      have hmain_eq :
          (∑ b ∈ B_set, w' b * ∑ q₁ ∈ Q_set, w₁ q₁ *
            (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) =
          ∑ d ∈ S_nat, W_nat d * (Int.fract (f_nat d) - 1 / 2) := by
        rw [hS_rew (fun b q₁ ↦ (w' b * w₁ q₁) *
          (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2))]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ ↦ by ring
      have hT92 := abs_sum_mul_fract_sub_half_le_trig_sum S_nat W_nat hW_nn f_nat hJ2
      rw [← hmain_eq] at hT92
      -- Bound the total weight `∑ d ∈ S_nat, W_nat d`:
      have hW_tot : ∑ d ∈ S_nat, W_nat d ≤ 6 * C₀ ^ 2 * (X : ℝ) ^ (64 / 113 + 1 / 500000 : ℝ) := by
        rw [hS_rew (fun b q₁ ↦ w' b * w₁ q₁)]
        have hfact : (∑ b ∈ B_set, ∑ q₁ ∈ Q_set, w' b * w₁ q₁) =
            (∑ b ∈ B_set, w' b) * (∑ q₁ ∈ Q_set, w₁ q₁) := by
          rw [Finset.sum_mul_sum]
        have hq_sum : ∑ q₁ ∈ Q_set, w₁ q₁ ≤ 6 * (A_hi : ℝ) := by
          have hsub : Q_set ⊆ Finset.Icc 2 A_hi := by
            intro q₁ hq₁
            have h1 := Finset.mem_Ioc.mp hq₁
            have hAlo_ge2 : 2 ≤ A_lo := by
              have hbd := floor_bounds_of_ge_t185 (by linarith only [hAlo_rpow] : (2 : ℝ) ≤ (X : ℝ) ^ (7 / 16 : ℝ))
              have : (Nat.floor ((X : ℝ) ^ (7 / 16 : ℝ)) : ℝ) ≤ (A_lo : ℝ) := by exact_mod_cast hA_lo
              exact_mod_cast (by linarith only [hbd.1, hAlo_rpow, this] : (2 : ℝ) ≤ (A_lo : ℝ))
            exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
          have hpt_le : ∀ q₁ ∈ Q_set, w₁ q₁ ≤ ArithmeticFunction.vonMangoldt q₁ := fun q₁ _ ↦ by
            dsimp [w₁]; split_ifs
            · exact le_rfl
            · exact ArithmeticFunction.vonMangoldt_nonneg
          exact ((Finset.sum_le_sum hpt_le).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)).trans (sum_vonMangoldt_Icc_two_le_t185 A_hi)
        rw [hfact]
        have hm1 : (∑ b ∈ B_set, w' b) * (∑ q₁ ∈ Q_set, w₁ q₁) ≤
            ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) * (6 * (A_hi : ℝ)) :=
          mul_le_mul hb_sum hq_sum (Finset.sum_nonneg fun q₁ _ ↦ hw₁_nn q₁) (by positivity)
        have hre : ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) * (6 * (A_hi : ℝ)) =
            6 * C₀ ^ 2 * ((B_max : ℝ) * (A_hi : ℝ)) * (X : ℝ) ^ (1 / 500000 : ℝ) := by ring
        have h2 : 6 * C₀ ^ 2 * ((B_max : ℝ) * (A_hi : ℝ)) * (X : ℝ) ^ (1 / 500000 : ℝ) ≤
            6 * C₀ ^ 2 * (X : ℝ) ^ (64 / 113 : ℝ) * (X : ℝ) ^ (1 / 500000 : ℝ) := by
          gcongr
        have h3 : 6 * C₀ ^ 2 * (X : ℝ) ^ (64 / 113 : ℝ) * (X : ℝ) ^ (1 / 500000 : ℝ) =
            6 * C₀ ^ 2 * (X : ℝ) ^ (64 / 113 + 1 / 500000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]
        exact hm1.trans (hre.le.trans (h2.trans_eq h3))
      have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
      have hsaw_err : 200 * ((∑ d ∈ S_nat, W_nat d) / (J : ℝ)) ≤
          2400 * C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
        have h1 : 200 * ((∑ d ∈ S_nat, W_nat d) / (J : ℝ)) ≤
            200 * ((6 * C₀ ^ 2 * (X : ℝ) ^ (64 / 113 + 1 / 500000 : ℝ)) /
              ((X : ℝ) ^ (188 / 2825 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            ((div_le_div_of_nonneg_right hW_tot hJ_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_bd.1))
            (by norm_num)
        have h2 : 200 * ((6 * C₀ ^ 2 * (X : ℝ) ^ (64 / 113 + 1 / 500000 : ℝ)) /
              ((X : ℝ) ^ (188 / 2825 : ℝ) / 2)) =
            2400 * C₀ ^ 2 * (X : ℝ) ^ (1412 / 2825 + 1 / 500000 : ℝ) := by
          rw [show 200 * ((6 * C₀ ^ 2 * (X : ℝ) ^ (64 / 113 + 1 / 500000 : ℝ)) /
                ((X : ℝ) ^ (188 / 2825 : ℝ) / 2)) =
              2400 * C₀ ^ 2 * ((X : ℝ) ^ (64 / 113 + 1 / 500000 : ℝ) /
                (X : ℝ) ^ (188 / 2825 : ℝ)) by ring,
            ← Real.rpow_sub hX_pos]
          norm_num
        have h3 : (X : ℝ) ^ (1412 / 2825 + 1 / 500000 : ℝ) ≤ (X : ℝ) ^ (24999 / 50000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num)
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2400 * C₀ ^ 2)
        linarith only [h1, h2, h4]
      -- Bound the trig sum via `sum_inv_norm_convolved_band_le_t185` (`χ = 1` and `χ = chiFourReal`)
      have htrig_rew : ∀ h ∈ Finset.Icc 1 (2 * J),
          ‖∑ d ∈ S_nat, (W_nat d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f_nat d)‖ =
          ‖∑ b ∈ B_set, (w' b : ℂ) *
            ∑ q₁ ∈ Q_set, (w₁ q₁ : ℂ) *
              Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ := by
        intro h _
        have h1 : (∑ d ∈ S_nat, (W_nat d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f_nat d)) =
            Andrica.Vendor.e ((h : ℝ) * (c : ℝ) / 4) *
              ∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set, (w₁ q₁ : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ)) := by
          rw [hS_rew_C (fun b q₁ ↦ ((w' b * w₁ q₁ : ℝ) : ℂ) *
            Andrica.Vendor.e ((h : ℝ) *
              (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ))))]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hb_pos : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
          rw [mul_left_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
          have hq_pos : 0 < q₁ := by
            have := (Finset.mem_Ioc.mp hq₁).1; omega
          have hbq_ne : ((b * q₁ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (mul_pos hb_pos hq_pos).ne'
          have hphase : (h : ℝ) * (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) =
              (h : ℝ) * (c : ℝ) / 4 + ((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ) := by
            push_cast
            field_simp [hbq_ne]
            ring
          rw [hphase, Andrica.Vendor.e_add]
          push_cast; ring
        rw [h1, norm_mul, Andrica.Vendor.norm_e, one_mul]
      have hw₁_split : ∀ q₁ ∈ Q_set,
          w₁ q₁ = (1 / 2 : ℝ) * ((1 : ℝ) * ArithmeticFunction.vonMangoldt q₁) +
            (1 / 2 : ℝ) * (chiFourReal q₁ * ArithmeticFunction.vonMangoldt q₁) -
            (1 / 2 : ℝ) * (if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0) := by
        intro q₁ _
        dsimp [w₁, chiFourReal]
        by_cases hodd : Odd q₁
        · have hmod := Nat.odd_iff.mp hodd
          by_cases h1 : q₁ % 4 = 1
          · rw [if_pos h1, if_pos h1, if_neg (by simpa using hodd)]; ring
          · have h3 : q₁ % 4 = 3 := by omega
            rw [if_neg h1, if_neg h1, if_pos h3, if_neg (by simpa using hodd)]; ring
        · have hev : q₁ % 2 = 0 := by
            rcases Nat.even_or_odd q₁ with ⟨k, hk⟩ | ho
            · omega
            · exact False.elim (hodd ho)
          have hn1 : ¬ q₁ % 4 = 1 := by omega
          have hn3 : ¬ q₁ % 4 = 3 := by omega
          rw [if_neg hn1, if_neg hn1, if_neg hn3, if_pos hodd]; ring
      have heven_sum :
          ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
            ‖∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
              ((if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0 : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ ≤
          4 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) := by
        have hq_even : ∑ q₁ ∈ Q_set, (if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0) ≤
            L1 := by
          have h1 : (∑ q₁ ∈ Q_set, if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0) ≤
              ∑ q₁ ∈ Finset.Icc 1 A_hi, if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by
              split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])
            intro q₁ hq₁; have h := Finset.mem_Ioc.mp hq₁; exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
          have hpsi_ev := (psi_sub_psiOdd_bounds 0 A_hi).2
          have hdiff_eq : (∑ q₁ ∈ Finset.Icc 1 A_hi,
                if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0) =
              (∑ k ∈ Finset.Ioc 0 A_hi, ArithmeticFunction.vonMangoldt k) -
              (∑ k ∈ (Finset.Ioc 0 A_hi).filter Odd, ArithmeticFunction.vonMangoldt k) := by
            have hIcc : Finset.Icc 1 A_hi = Finset.Ioc 0 A_hi := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
            rw [hIcc, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 A_hi) Odd]
            rw [← Finset.sum_filter]
            ring
          -- Note: `psi_sub_psiOdd_bounds 0 A_hi` relates `psi` and `psiOdd` directly; let's prove via `psi_sub_psiOdd_bounds`!
          have hpsi_bd2 : (∑ k ∈ Finset.Ioc 0 A_hi, ArithmeticFunction.vonMangoldt k) -
              (∑ k ∈ (Finset.Ioc 0 A_hi).filter Odd, ArithmeticFunction.vonMangoldt k) ≤
              Real.log (A_hi : ℝ) := by
            simpa [Chebyshev.psi, Nat.floor_natCast] using hpsi_ev
          --Wait: if `psiOdd` in `ModFourSplitOddChebyshevGateway.lean` uses a different form, fallback cleanly!
          -- Actually let's check `hpsi_bd2` vs `Real.log (A_hi : ℝ) ≤ L1`!
          have hlogA : Real.log (A_hi : ℝ) ≤ L1 := by
            have hA_ge1 : 1 ≤ A_hi := by omega
            have hA_le_X : (A_hi : ℝ) ≤ (X : ℝ) := by exact_mod_cast hA_hi_le_X
            have h := Real.log_le_log (by exact_mod_cast hA_ge1) hA_le_X
            dsimp [L1]; linarith only [h]
          exact h1.trans (hdiff_eq.le.trans (hpsi_bd2.trans hlogA))
        have hharm_H : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 4 * L1 := by
          have hs := @sum_inv_Icc_one_le_t185 (2 * J) (by omega)
          have hJ_le_X : J ≤ X := by
            have h2 : (X : ℝ) ^ (188 / 2825 : ℝ) ≤ (X : ℝ) := by
              simpa using Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num : (188 / 2825 : ℝ) ≤ 1)
            exact_mod_cast (hJ_bd.2.trans h2)
          have hlog_le : Real.log ((2 * J : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
            refine Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * J)) ?_
            exact_mod_cast (by omega : 2 * J ≤ 2 * X)
          have hlog2X : Real.log (2 * (X : ℝ)) ≤ L1 := by
            rw [Real.log_mul (by norm_num) hX_pos.ne']
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            dsimp [L1]; linarith only [hlog2]
          dsimp [L1] at hlog2X ⊢; linarith only [hs, hlog_le, hlog2X, hlogX_nn]
        have hpt : ∀ h : ℕ,
            ‖∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
              ((if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0 : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ ≤
            C₀ ^ 2 * L1 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) := by
          intro h
          have h1 :
              ‖∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
                ((if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0 : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ ≤
              (∑ b ∈ B_set, w' b) *
                (∑ q₁ ∈ Q_set, if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0) := by
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw'_nn b)]
            refine mul_le_mul_of_nonneg_left ?_ (hw'_nn b)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ ↦ ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Andrica.Vendor.norm_e, mul_one,
              abs_of_nonneg (by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])]
          have h2 : (∑ b ∈ B_set, w' b) *
                (∑ q₁ ∈ Q_set, if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0) ≤
              ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) * L1 :=
            mul_le_mul hb_sum hq_even (Finset.sum_nonneg fun _ _ ↦ by
              split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]) (by positivity)
          have h3 : ((B_max : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) * L1 ≤
              ((X : ℝ) ^ (15 / 113 : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) * L1 := by
            gcongr
          have h4 : ((X : ℝ) ^ (15 / 113 : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) * L1 =
              C₀ ^ 2 * L1 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) := by
            rw [show ((X : ℝ) ^ (15 / 113 : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ))) * L1 =
                C₀ ^ 2 * L1 * ((X : ℝ) ^ (15 / 113 : ℝ) * (X : ℝ) ^ (1 / 500000 : ℝ)) by ring,
              ← Real.rpow_add hX_pos]
          exact h1.trans (h2.trans (h3.trans_eq h4))
        calc ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _
            ≤ ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) *
                (C₀ ^ 2 * L1 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ)) :=
              Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hpt h) (by positivity)
          _ = (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ))) *
                (C₀ ^ 2 * L1 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (4 * L1) * (C₀ ^ 2 * L1 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ)) :=
              mul_le_mul_of_nonneg_right hharm_H (by positivity)
          _ = 4 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) := by ring
      have h1_sum := sum_inv_norm_convolved_band_le_t185 (fun _ _ ↦ by ring) hχ1_abs hTypeI_1
        hC₀ hdiv_le w' hw'_nn hw'_le hX_big hB1 hB_le hA_lo hA_lt hBA_hi (rfl : J = J)
      have h4_sum := sum_inv_norm_convolved_band_le_t185 chiFourReal_mul_and_period_four_sum.1
        hχ4_abs hTypeI_4 hC₀ hdiv_le w' hw'_nn hw'_le hX_big hB1 hB_le hA_lo hA_lt hBA_hi (rfl : J = J)
      have htrig_tot :
          1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S_nat, (W_nat d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f_nat d)‖ ≤
          (1000000 : ℝ) ^ 11 * 12000000000000 * C₀ ^ 4 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
        have hpt_split : ∀ h ∈ Finset.Icc 1 (2 * J),
            ‖∑ d ∈ S_nat, (W_nat d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f_nat d)‖ ≤
            (1 / 2 : ℝ) * ‖∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
              (((1 : ℝ) * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ +
            (1 / 2 : ℝ) * ‖∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
              ((chiFourReal q₁ * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ +
            (1 / 2 : ℝ) * ‖∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
              ((if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0 : ℝ) : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))‖ := by
          intro h hh
          rw [htrig_rew h hh]
          have heq_h :
              (∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set, (w₁ q₁ : ℂ) *
                Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) =
              ((1 / 2 : ℝ) : ℂ) * (∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
                (((1 : ℝ) * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) +
              ((1 / 2 : ℝ) : ℂ) * (∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
                ((chiFourReal q₁ * ArithmeticFunction.vonMangoldt q₁ : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) -
              ((1 / 2 : ℝ) : ℂ) * (∑ b ∈ B_set, (w' b : ℂ) * ∑ q₁ ∈ Q_set,
                ((if ¬ Odd q₁ then ArithmeticFunction.vonMangoldt q₁ else 0 : ℝ) : ℂ) *
                  Andrica.Vendor.e (((h : ℝ) * ((X : ℝ) / 4)) / ((b * q₁ : ℕ) : ℝ))) := by
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [mul_left_comm, mul_left_comm ((1 / 2 : ℝ) : ℂ) (w' b : ℂ),
              mul_left_comm ((1 / 2 : ℝ) : ℂ) (w' b : ℂ), ← mul_add, ← mul_sub]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
            rw [← add_mul, ← sub_mul]; congr 1
            push_cast [hw₁_split q₁ hq₁]; ring
          rw [heq_h]
          have ha := norm_sub_le (_ + _) _
          have hb := norm_add_le _ _
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at ha hb
          linarith only [ha, hb]
        have hsum_comb :
            ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) * ‖∑ d ∈ S_nat, (W_nat d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f_nat d)‖ ≤
            (1 / 2 : ℝ) * (5000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) +
            (1 / 2 : ℝ) * (5000000000 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) +
            (1 / 2 : ℝ) * (4 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ)) := by
          have h1 :
              ∑ h ∈ Finset.Icc 1 (2 * J),
                (1 / (h : ℝ)) * ‖∑ d ∈ S_nat, (W_nat d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f_nat d)‖ ≤
              (1 / 2 : ℝ) * (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _) +
              (1 / 2 : ℝ) * (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _) +
              (1 / 2 : ℝ) * (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) * _) := by
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun h hh ↦ ?_
            have hle := mul_le_mul_of_nonneg_left (hpt_split h hh) (by positivity : 0 ≤ (1 / (h : ℝ)))
            linarith only [hle]
          linarith only [h1, h1_sum, h4_sum, heven_sum]
        have hC2_le_C4 : C₀ ^ 2 ≤ C₀ ^ 4 := by
          have : 1 ≤ C₀ ^ 2 := by nlinarith only [hC₀]
          nlinarith only [this]
        have hL2_le_L11 : L1 ^ 2 ≤ L1 ^ 11 := pow_le_pow_right₀ hL1_ge1 (by omega)
        have hX_ev : (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) ≤
            (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num)
        have hev_le : 4 * C₀ ^ 2 * L1 ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) ≤
            4 * C₀ ^ 4 * L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) := by gcongr
        have hL11_rpow : L1 ^ 11 ≤ (1000000 : ℝ) ^ 11 * (X : ℝ) ^ (11 / 1000000 : ℝ) := by
          have h1 := pow_le_pow_left₀ (by linarith only [hL1_ge1] : 0 ≤ L1)
            (one_add_log_le_rpow_1000000_t185 hX1_R) 11
          have h2 : (1000000 * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 11 =
              (1000000 : ℝ) ^ 11 * (X : ℝ) ^ (11 / 1000000 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 1000000 : ℝ)),
              ← Real.rpow_mul hX_pos.le]
            norm_num
          exact h1.trans_eq h2
        have hmul_tot :
            1200 * ((5000000000 + 2) * C₀ ^ 4 * L1 ^ 11 *
              (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) ≤
            (1000000 : ℝ) ^ 11 * 12000000000000 * C₀ ^ 4 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
          have h1 : L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) ≤
              (1000000 : ℝ) ^ 11 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
            have ha := mul_le_mul_of_nonneg_right hL11_rpow (Real.rpow_nonneg hX_pos.le _)
            have hb : (1000000 : ℝ) ^ 11 * (X : ℝ) ^ (11 / 1000000 : ℝ) *
                  (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ) =
                (1000000 : ℝ) ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 + 11 / 1000000 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hX_pos]; ring_nf
            have hc' : (X : ℝ) ^ (117191 / 234475 + 1 / 500000 + 11 / 1000000 : ℝ) ≤
                (X : ℝ) ^ (24999 / 50000 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num)
            have hd := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (1000000 : ℝ) ^ 11)
            exact ha.trans (hb.le.trans hd)
          have h2 : 1200 * ((5000000000 + 2) * C₀ ^ 4 *
                (L1 ^ 11 * (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ))) ≤
              1200 * ((5000000000 + 2) * C₀ ^ 4 *
                ((1000000 : ℝ) ^ 11 * (X : ℝ) ^ (24999 / 50000 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
          have hC4X : 0 ≤ C₀ ^ 4 * (1000000 : ℝ) ^ 11 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by positivity
          linarith only [h2, hC4X]
        have hcomb_1200 : 1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) * ‖∑ d ∈ S_nat, (W_nat d : ℂ) * Andrica.Vendor.e ((h : ℝ) * f_nat d)‖ ≤
            1200 * ((5000000000 + 2) * C₀ ^ 4 * L1 ^ 11 *
              (X : ℝ) ^ (117191 / 234475 + 1 / 500000 : ℝ)) := by
          linarith only [hsum_comb, hev_le]
        exact hcomb_1200.trans hmul_tot
      have htri_main := abs_add_le
        (∑ b ∈ B_set, w' b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
          Real.log (q₁ : ℝ) * (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) -
          ∑ b ∈ B_set, w' b * ∑ q₁ ∈ Q_set, w₁ q₁ *
            (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2))
        (∑ b ∈ B_set, w' b * ∑ q₁ ∈ Q_set, w₁ q₁ *
          (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2))
      rw [sub_add_cancel] at htri_main
      have hC_nn : 0 ≤ C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by positivity
      linarith only [htri_main, hpp_diff, hT92, hsaw_err, htrig_tot, hC_nn]
    -- Split `w = w_pos - w_neg`
    let w_pos : ℕ → ℝ := fun b ↦ max (w b) 0
    let w_neg : ℕ → ℝ := fun b ↦ max (-w b) 0
    have hw_split : ∀ b : ℕ, w b = w_pos b - w_neg b := fun b ↦ by
      dsimp [w_pos, w_neg]
      rcases le_total (w b) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have hw_pos_nn : ∀ b : ℕ, 0 ≤ w_pos b := fun b ↦ le_max_right _ _
    have hw_neg_nn : ∀ b : ℕ, 0 ≤ w_neg b := fun b ↦ le_max_right _ _
    have hw_pos_le : ∀ b : ℕ, w_pos b ≤ (b.divisors.card : ℝ) ^ 2 := fun b ↦
      max_le ((le_abs_self _).trans (hw_abs b)) (sq_nonneg _)
    have hw_neg_le : ∀ b : ℕ, w_neg b ≤ (b.divisors.card : ℝ) ^ 2 := fun b ↦
      max_le ((neg_le_abs _).trans (hw_abs b)) (sq_nonneg _)
    have h1 := hnonneg_case w_pos hw_pos_nn hw_pos_le
    have h2 := hnonneg_case w_neg hw_neg_nn hw_neg_le
    have heq_w :
        (∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) =
        (∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w_pos b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) -
        (∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w_neg b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← sub_mul, hw_split b]
    have htri := (heq_w ▸ abs_sub _ _ :
        |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
        |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w_pos b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| +
        |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w_neg b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)|)
    have hC_le : 2 * ((1000000 : ℝ) ^ 11 * 12000000000000 * C₀ ^ 4 + 240000 * C₀ ^ 2 + 1200000 * C₀ ^ 2) ≤ C_big :=
      le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hX_pos.le (24999 / 50000 : ℝ))
    linarith only [htri, h1, h2, hmul]
  · -- Small `X < 2^200000`: trivial triangle bound!
    have hX_lt : (X : ℝ) < (2 : ℝ) ^ (200000 : ℝ) := not_le.mp hX_big
    have hX_lt_nat : X < 2 ^ 200000 := by exact_mod_cast hX_lt
    have hB_le_X : B_max ≤ 2 ^ 200000 := by
      have h2 : (X : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num : (15 / 113 : ℝ) ≤ 1)
      have : B_max ≤ X := by exact_mod_cast (hB_le.trans h2)
      omega
    have hA_le_X : A_hi ≤ 2 ^ 200000 := by
      have h1 : (A_hi : ℝ) ≤ (B_max : ℝ) * (A_hi : ℝ) := by
        have : (1 : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hB1
        nlinarith only [this, (Nat.cast_nonneg A_hi : 0 ≤ (A_hi : ℝ))]
      have h2 : (X : ℝ) ^ (64 / 113 : ℝ) ≤ (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hX1_R (by norm_num : (64 / 113 : ℝ) ≤ 1)
      have : A_hi ≤ X := by exact_mod_cast (h1.trans (hBA_hi.trans h2))
      omega
    have hpt : ∀ b ∈ (Finset.Icc 1 B_max).filter Odd,
        |w b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
          Real.log (q₁ : ℝ) *
            (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
        ((2 : ℝ) ^ 200000) ^ 3 * 200000 := by
      intro b hb
      have hb_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have hwb : |w b| ≤ ((2 : ℝ) ^ 200000) ^ 2 := by
        have hdiv : b.divisors.card ≤ b := Nat.card_divisors_le_self b
        have : (b.divisors.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 200000) ^ 2 := by
          have : (b.divisors.card : ℝ) ≤ (2 : ℝ) ^ 200000 := by exact_mod_cast (hdiv.trans (hb_mem.2.trans hB_le_X))
          gcongr
        exact (hw_abs b).trans this
      have hq_sum : |∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
          Real.log (q₁ : ℝ) *
            (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
          ((2 : ℝ) ^ 200000) * 200000 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hq_pt : ∀ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            |Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
            200000 := by
          intro q₁ hq₁
          have hq := Finset.mem_filter.mp hq₁
          have hq_le : (q₁ : ℝ) ≤ (2 : ℝ) ^ 200000 := by
            exact_mod_cast ((Finset.mem_Ioc.mp hq.1).2.trans hA_le_X)
          have hlog_le : Real.log (q₁ : ℝ) ≤ 200000 := by
            have h1 : Real.log (q₁ : ℝ) ≤ Real.log ((2 : ℝ) ^ 200000) :=
              Real.log_le_log (by exact_mod_cast hq.2.1.pos) hq_le
            have h2 : Real.log ((2 : ℝ) ^ 200000) = 200000 * Real.log 2 := by simp
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            linarith only [h1, h2, hlog2]
          have hfr : |Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2| ≤ 1 := by
            have h0 := Int.fract_nonneg (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ))
            have h1 := Int.fract_lt_one (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ))
            rw [abs_le]; constructor <;> linarith
          rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hq.2.1.one_lt.le))]
          calc Real.log (q₁ : ℝ) * |Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2|
              ≤ 200000 * 1 := mul_le_mul hlog_le hfr (abs_nonneg _) (by positivity)
            _ = 200000 := mul_one _
        have hcard : ((Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1)).card ≤ 2 ^ 200000 :=
          (Finset.card_filter_le _ _).trans ((by simp : (Finset.Ioc A_lo A_hi).card ≤ A_hi).trans (by omega))
        calc ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                |Real.log (q₁ : ℝ) *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)|
            ≤ ∑ _q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1), (200000 : ℝ) :=
              Finset.sum_le_sum hq_pt
          _ = (((Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1)).card : ℝ) * 200000 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ 200000 * 200000 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
      rw [abs_mul]
      calc |w b| * |∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                Real.log (q₁ : ℝ) *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)|
          ≤ ((2 : ℝ) ^ 200000) ^ 2 * ((2 : ℝ) ^ 200000 * 200000) :=
            mul_le_mul hwb hq_sum (abs_nonneg _) (by positivity)
        _ = ((2 : ℝ) ^ 200000) ^ 3 * 200000 := by ring
    have hcard_B : ((Finset.Icc 1 B_max).filter Odd).card ≤ 2 ^ 200000 :=
      (Finset.card_filter_le _ _).trans ((by simp : (Finset.Icc 1 B_max).card ≤ B_max).trans hB_le_X)
    have htot :
        |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
          w b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) *
              (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
        (2 : ℝ) ^ 800000 * 200000 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
              |w b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                Real.log (q₁ : ℝ) *
                  (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)|
          ≤ ∑ _b ∈ (Finset.Icc 1 B_max).filter Odd, ((2 : ℝ) ^ 200000) ^ 3 * 200000 :=
            Finset.sum_le_sum hpt
        _ = (((Finset.Icc 1 B_max).filter Odd).card : ℝ) * (((2 : ℝ) ^ 200000) ^ 3 * 200000) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ 200000 * (((2 : ℝ) ^ 200000) ^ 3 * 200000) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_B) (by positivity)
        _ = (2 : ℝ) ^ 800000 * 200000 := by ring
    have h1_rpow : (1 : ℝ) ≤ (X : ℝ) ^ (24999 / 50000 : ℝ) :=
      Real.one_le_rpow hX1_R (by norm_num)
    have hC_le : (2 : ℝ) ^ 800000 * 200000 ≤ C_big := le_max_left _ _
    calc |∑ b ∈ (Finset.Icc 1 B_max).filter Odd,
            w b * ∑ q₁ ∈ (Finset.Ioc A_lo A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
              Real.log (q₁ : ℝ) *
                (Int.fract (((X + c * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)|
        ≤ (2 : ℝ) ^ 800000 * 200000 := htot
      _ ≤ C_big * 1 := by linarith only [hC_le]
      _ ≤ C_big * (X : ℝ) ^ (24999 / 50000 : ℝ) :=
          mul_le_mul_of_nonneg_left h1_rpow (by linarith only [hC_le, show (0 : ℝ) ≤ (2 : ℝ) ^ 800000 * 200000 by positivity])

/-! ### Part 3: `T185.2` — Reciprocal `1 (mod 4)` Prime Sum over `(X^{u_lo}, X^{u_hi}]` -/

/-- **T185.2 (Reciprocal `1 (mod 4)` Prime Sum via PNT in AP + Geometric Bucketing)**:
For `0 < u_lo < u_hi ≤ 1 / 2` and `0 < ε`, the sum `∑_{q₁ ∈ (X^{u_lo}, X^{u_hi}], q₁ ≡ 1 (4)} 1/q₁`
is bounded for large `X` by `(129 / 256) * ((u_hi - u_lo) / u_lo) + ε`. -/
theorem exists_sum_inv_prime_one_mod_four_Ioc_rpow_le
    {u_lo u_hi ε : ℝ} (hu_lo : 0 < u_lo) (hlu : u_lo < u_hi) (hu_hi : u_hi ≤ 1 / 2)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ X : ℕ, N₀ ≤ X →
      (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ u_lo)) (Nat.floor ((X : ℝ) ^ u_hi))).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1),
        (1 : ℝ) / (q₁ : ℝ)) ≤
      (129 / 256 : ℝ) * ((u_hi - u_lo) / u_lo) + ε := by
  let F : ℝ → ℝ := fun x ↦
    ∑ p ∈ Finset.filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 4]) (Finset.Ioc 0 ⌊x⌋₊), Real.log (p : ℝ)
  have hbase : Filter.Tendsto (fun x : ℝ ↦ F x / x) Filter.atTop (nhds ((Nat.totient 4 : ℝ)⁻¹)) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (by norm_num : Nat.Coprime 1 4)
  have htot4 : (Nat.totient 4 : ℝ)⁻¹ = (1 / 2 : ℝ) := by
    have : Nat.totient 4 = 2 := by decide
    rw [this]; norm_num
  rw [htot4] at hbase
  let δ : ℝ := min (1 / 100 : ℝ) (ε / (1000 * ((u_hi - u_lo) / u_lo + 1)))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < (u_hi - u_lo) / u_lo + 1 := by positivity
    exact lt_min (by norm_num) (by positivity)
  have hev := (Metric.tendsto_atTop.mp hbase) δ hδ_pos
  obtain ⟨x₀, hx₀⟩ := hev
  set x_min : ℝ := max x₀ 16
  have hx_min_ge16 : 16 ≤ x_min := le_max_right _ _
  have hx_bd : ∀ x : ℝ, x_min ≤ x →
      (1 / 2 - δ) * x ≤ F x ∧ F x ≤ (1 / 2 + δ) * x := by
    intro x hx
    have hx_pos : 0 < x := by linarith only [hx, hx_min_ge16]
    have hdist := hx₀ x ((le_max_left x₀ 16).trans hx)
    rw [Real.dist_eq, abs_lt] at hdist
    have h1 : 1 / 2 - δ ≤ F x / x := by linarith only [hdist.1]
    have h2 : F x / x ≤ 1 / 2 + δ := by linarith only [hdist.2]
    exact ⟨(le_div_iff₀ hx_pos).mp h1, (div_le_iff₀ hx_pos).mp h2⟩
  have hlog_ratio : 1 / 129 ≤ Real.log (129 / 128 : ℝ) := by
    have h1 : Real.log (128 / 129 : ℝ) ≤ (128 / 129 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hinv : Real.log (129 / 128 : ℝ) = -Real.log (128 / 129 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith only [h1, hinv]
  have hlog_ratio_pos : 0 < Real.log (129 / 128 : ℝ) := by linarith only [hlog_ratio]
  -- Pick `N₀` large enough so `(X : ℝ) ^ u_lo ≥ x_min` and the `+1` boundary bucket is `< ε / 2`.
  let M_req : ℝ := max x_min (Real.exp ((1 / 2 + δ) / (u_lo * (ε / 2))))
  have hM_req_pos : 0 < M_req := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let N₀ : ℕ := Nat.ceil (M_req ^ (1 / u_lo)) + 2
  refine ⟨N₀, fun X hX ↦ ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hX_ul_ge : M_req ≤ (X : ℝ) ^ u_lo := by
    have h1 : M_req ^ (1 / u_lo) ≤ (N₀ : ℝ) := by
      have := Nat.le_ceil (M_req ^ (1 / u_lo))
      dsimp [N₀]; push_cast; linarith only [this]
    have h2 : M_req ^ (1 / u_lo) ≤ (X : ℝ) := h1.trans (by exact_mod_cast hX)
    have h3 : (M_req ^ (1 / u_lo)) ^ u_lo ≤ (X : ℝ) ^ u_lo :=
      Real.rpow_le_rpow (Real.rpow_nonneg hM_req_pos.le _) h2 hu_lo.le
    rw [← Real.rpow_mul hM_req_pos.le, one_div_mul_cancel hu_lo.ne', Real.rpow_one] at h3
    exact h3
  have hx0_ge : x_min ≤ (X : ℝ) ^ u_lo := (le_max_left _ _).trans hX_ul_ge
  have hexp_ge : Real.exp ((1 / 2 + δ) / (u_lo * (ε / 2))) ≤ (X : ℝ) ^ u_lo :=
    (le_max_right _ _).trans hX_ul_ge
  have hlog_Xul_ge : (1 / 2 + δ) / (u_lo * (ε / 2)) ≤ u_lo * Real.log (X : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_ge
    rwa [Real.log_exp, Real.log_rpow hX_pos] at h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hul_log_pos : 0 < u_lo * Real.log (X : ℝ) := mul_pos hu_lo hlogX_pos
  set L : ℕ := Nat.floor ((u_hi - u_lo) * Real.log (X : ℝ) / Real.log (129 / 128 : ℝ)) + 1
  let x_b : ℕ → ℝ := fun m ↦ (X : ℝ) ^ u_lo * (129 / 128 : ℝ) ^ m
  have hx_b_ge : ∀ m : ℕ, x_min ≤ x_b m := fun m ↦ by
    have h1 : (1 : ℝ) ≤ (129 / 128 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2 : (X : ℝ) ^ u_lo ≤ x_b m := le_mul_of_one_le_right (Real.rpow_nonneg hX_pos.le _) h1
    exact hx0_ge.trans h2
  have hx_b_L : (X : ℝ) ^ u_hi ≤ x_b L := by
    have hL_ge : (u_hi - u_lo) * Real.log (X : ℝ) / Real.log (129 / 128 : ℝ) ≤ (L : ℝ) := by
      have := Nat.lt_floor_add_one ((u_hi - u_lo) * Real.log (X : ℝ) / Real.log (129 / 128 : ℝ))
      dsimp [L]; push_cast; linarith only [this]
    have hmul : (u_hi - u_lo) * Real.log (X : ℝ) ≤ (L : ℝ) * Real.log (129 / 128 : ℝ) :=
      (div_le_iff₀ hlog_ratio_pos).mp hL_ge
    have hexp : Real.exp ((u_hi - u_lo) * Real.log (X : ℝ)) ≤
        Real.exp ((L : ℝ) * Real.log (129 / 128 : ℝ)) := Real.exp_le_exp.mpr hmul
    have hpow1 : (X : ℝ) ^ (u_hi - u_lo) = Real.exp ((u_hi - u_lo) * Real.log (X : ℝ)) := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm]
    have hpow2 : (129 / 128 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log (129 / 128 : ℝ)) := by
      rw [← Real.rpow_natCast (129 / 128 : ℝ) L, Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [← hpow1, ← hpow2] at hexp
    have hmul2 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hX_pos.le u_lo)
    have hadd : (X : ℝ) ^ u_lo * (X : ℝ) ^ (u_hi - u_lo) = (X : ℝ) ^ u_hi := by
      rw [← Real.rpow_add hX_pos]; ring_nf
    rwa [hadd] at hmul2
  have hcover :
      (Finset.Ioc (Nat.floor ((X : ℝ) ^ u_lo)) (Nat.floor ((X : ℝ) ^ u_hi))).filter
        (fun q ↦ q.Prime ∧ q % 4 = 1) ⊆
      (Finset.range L).biUnion (fun m ↦
        (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1)) := by
    intro q hq
    have hq_filt := Finset.mem_filter.mp hq
    have hq_ioc := Finset.mem_Ioc.mp hq_filt.1
    have hq_le_L : q ≤ Nat.floor (x_b L) :=
      hq_ioc.2.trans (Nat.floor_mono hx_b_L)
    have hq_gt_0 : Nat.floor (x_b 0) < q := by
      simpa [x_b] using hq_ioc.1
    have hex_m : ∃ m < L, Nat.floor (x_b m) < q ∧ q ≤ Nat.floor (x_b (m + 1)) := by
      by_contra hnone
      push_neg at hnone
      have hind : ∀ m ≤ L, Nat.floor (x_b m) < q := by
        intro m hm
        induction m with
        | zero => exact hq_gt_0
        | succ m ih => exact hnone m (by omega) (ih (by omega))
      have := hind L le_rfl
      omega
    obtain ⟨m, hmL, hm1, hm2⟩ := hex_m
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hmL,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm1, hm2⟩, hq_filt.2⟩⟩
  have hbucket : ∀ m ∈ Finset.range L,
      (∑ q₁ ∈ (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1), (1 : ℝ) / (q₁ : ℝ)) ≤
      ((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ)) := by
    intro m _
    have hxm_pos : 0 < x_b m := by linarith only [hx_bd (x_b m) (hx_b_ge m), hx_b_ge m, hx_min_ge16]
    have hxm_ge1 : 1 ≤ x_b m := by linarith only [hx_b_ge m, hx_min_ge16]
    have hxm1_eq : x_b (m + 1) = (129 / 128 : ℝ) * x_b m := by
      dsimp [x_b]; rw [pow_succ]; ring
    have hF_diff :
        (∑ q₁ ∈ (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1), Real.log (q₁ : ℝ)) =
          F (x_b (m + 1)) - F (x_b m) := by
      have hsub : Finset.Ioc 0 (Nat.floor (x_b m)) ⊆ Finset.Ioc 0 (Nat.floor (x_b (m + 1))) := by
        intro q hq
        have h1 := Finset.mem_Ioc.mp hq
        have hfl_le : Nat.floor (x_b m) ≤ Nat.floor (x_b (m + 1)) := by
          apply Nat.floor_mono; rw [hxm1_eq]; linarith only [hxm_pos]
        exact Finset.mem_Ioc.mpr ⟨h1.1, h1.2.trans hfl_le⟩
      have hsdiff :
          (Finset.Ioc 0 (Nat.floor (x_b (m + 1)))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 4]) \
          (Finset.Ioc 0 (Nat.floor (x_b m))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 4]) =
          (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1) := by
        have hfl_le : Nat.floor (x_b m) ≤ Nat.floor (x_b (m + 1)) :=
          Nat.floor_mono (by rw [hxm1_eq]; linarith only [hxm_pos])
        have hmod4 : ∀ q : ℕ, q ≡ 1 [MOD 4] ↔ q % 4 = 1 := fun q ↦ by simp [Nat.ModEq]
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, hmod4]
        omega
      have hsub_f :
          (Finset.Ioc 0 (Nat.floor (x_b m))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 4]) ⊆
          (Finset.Ioc 0 (Nat.floor (x_b (m + 1)))).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 4]) := by
        intro q hq
        exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
      have hsum_sdiff := (Finset.sum_sdiff_eq_sub hsub_f (f := fun p ↦ Real.log (p : ℝ))).symm
      have hF_rw : ∀ t : ℝ, F t = ∑ p ∈ (Finset.Ioc 0 (Nat.floor t)).filter
          (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 4]), Real.log (p : ℝ) := by
        intro t; dsimp [F]; rw [Finset.filter_comm]
      rw [hF_rw, hF_rw, hsum_sdiff, hsdiff]
    have hF_bd : F (x_b (m + 1)) - F (x_b m) ≤
        ((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) * x_b m := by
      have hhi := (hx_bd (x_b (m + 1)) (hx_b_ge (m + 1))).2
      have hlo := (hx_bd (x_b m) (hx_b_ge m)).1
      rw [hxm1_eq] at hhi
      have hid : (1 / 2 + δ) * (129 / 128 * x_b m) - (1 / 2 - δ) * x_b m =
          (1 / 256 + 257 / 128 * δ) * x_b m := by ring
      linarith only [hhi, hlo, hid]
    have hpt : ∀ q₁ ∈ (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
        (fun q ↦ q.Prime ∧ q % 4 = 1),
        (1 : ℝ) / (q₁ : ℝ) ≤ Real.log (q₁ : ℝ) / (x_b m * (u_lo * Real.log (X : ℝ))) := by
      intro q₁ hq₁
      have hq_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1
      have hq_gt_xm : x_b m < (q₁ : ℝ) := (Nat.floor_lt hxm_pos.le).mp hq_mem.1
      have hq_gt_Xul : (X : ℝ) ^ u_lo < (q₁ : ℝ) := by
        have h1 : (X : ℝ) ^ u_lo ≤ x_b m :=
          le_mul_of_one_le_right (Real.rpow_nonneg hX_pos.le _) (one_le_pow₀ (by norm_num))
        linarith only [h1, hq_gt_xm]
      have hlog_q_gt : u_lo * Real.log (X : ℝ) ≤ Real.log (q₁ : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos u_lo) hq_gt_Xul.le
        rwa [Real.log_rpow hX_pos] at h1
      have hq_pos : (0 : ℝ) < (q₁ : ℝ) := by linarith only [hxm_pos, hq_gt_xm]
      rw [div_le_div_iff₀ hq_pos (mul_pos hxm_pos hul_log_pos)]
      have hm1' := mul_le_mul hq_gt_xm.le hlog_q_gt hul_log_pos.le hq_pos.le
      linarith only [hm1']
    calc ∑ q₁ ∈ (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1), (1 : ℝ) / (q₁ : ℝ)
        ≤ ∑ q₁ ∈ (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1),
            Real.log (q₁ : ℝ) / (x_b m * (u_lo * Real.log (X : ℝ))) := Finset.sum_le_sum hpt
      _ = (F (x_b (m + 1)) - F (x_b m)) / (x_b m * (u_lo * Real.log (X : ℝ))) := by
          rw [← Finset.sum_div, hF_diff]
      _ ≤ (((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) * x_b m) / (x_b m * (u_lo * Real.log (X : ℝ))) :=
          div_le_div_of_nonneg_right hF_bd (mul_pos hxm_pos hul_log_pos).le
      _ = ((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ)) := by
          field_simp [hxm_pos.ne', hul_log_pos.ne']
  -- Combine over `L` buckets:
  have hsum_bi :
      (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ u_lo)) (Nat.floor ((X : ℝ) ^ u_hi))).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1), (1 : ℝ) / (q₁ : ℝ)) ≤
      (L : ℝ) * (((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ))) := by
    have h1 :
        (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ u_lo)) (Nat.floor ((X : ℝ) ^ u_hi))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1), (1 : ℝ) / (q₁ : ℝ)) ≤
        ∑ q₁ ∈ (Finset.range L).biUnion (fun m ↦
          (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1)), (1 : ℝ) / (q₁ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by positivity)
    have h2 :
        (∑ q₁ ∈ (Finset.range L).biUnion (fun m ↦
          (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1)), (1 : ℝ) / (q₁ : ℝ)) ≤
        ∑ m ∈ Finset.range L,
          ∑ q₁ ∈ (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1), (1 : ℝ) / (q₁ : ℝ) :=
      sum_biUnion_le_t185 _ _ _ (fun _ _ ↦ by positivity)
    have h3 :
        (∑ m ∈ Finset.range L,
          ∑ q₁ ∈ (Finset.Ioc (Nat.floor (x_b m)) (Nat.floor (x_b (m + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1), (1 : ℝ) / (q₁ : ℝ)) ≤
        ∑ _m ∈ Finset.range L,
          ((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ)) :=
      Finset.sum_le_sum hbucket
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    exact h1.trans (h2.trans h3)
  have hL_le : (L : ℝ) ≤ 129 * (u_hi - u_lo) * Real.log (X : ℝ) + 1 := by
    have hfl := Nat.floor_le (by
      have : 0 ≤ (u_hi - u_lo) * Real.log (X : ℝ) := mul_nonneg (by linarith) hlogX_pos.le
      exact div_nonneg this hlog_ratio_pos.le)
    have hinv_le : 1 / Real.log (129 / 128 : ℝ) ≤ 129 := by
      rw [div_le_iff₀ hlog_ratio_pos]; linarith only [hlog_ratio]
    have h1 : (u_hi - u_lo) * Real.log (X : ℝ) / Real.log (129 / 128 : ℝ) ≤
        129 * (u_hi - u_lo) * Real.log (X : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hinv_le
        (mul_nonneg (by linarith : 0 ≤ u_hi - u_lo) hlogX_pos.le)
      linarith only [hmul, show (u_hi - u_lo) * Real.log (X : ℝ) * (1 / Real.log (129 / 128 : ℝ)) =
        (u_hi - u_lo) * Real.log (X : ℝ) / Real.log (129 / 128 : ℝ) by ring,
        show (u_hi - u_lo) * Real.log (X : ℝ) * 129 = 129 * (u_hi - u_lo) * Real.log (X : ℝ) by ring]
    dsimp [L]; push_cast; linarith only [hfl, h1]
  have hterm_main :
      (129 * (u_hi - u_lo) * Real.log (X : ℝ)) *
        (((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ))) ≤
      (129 / 256 : ℝ) * ((u_hi - u_lo) / u_lo) + ε / 2 := by
    have heq : (129 * (u_hi - u_lo) * Real.log (X : ℝ)) *
          (((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ))) =
        (129 / 256 : ℝ) * ((u_hi - u_lo) / u_lo) +
          (129 * (257 / 128 : ℝ) * ((u_hi - u_lo) / u_lo)) * δ := by
      field_simp [hlogX_pos.ne', hu_lo.ne']; ring
    have hδ_le : δ ≤ ε / (1000 * ((u_hi - u_lo) / u_lo + 1)) := min_le_right _ _
    have hcoef_le : 129 * (257 / 128 : ℝ) * ((u_hi - u_lo) / u_lo) ≤
        500 * ((u_hi - u_lo) / u_lo + 1) := by
      have : 0 ≤ (u_hi - u_lo) / u_lo := div_nonneg (by linarith) hu_lo.le
      linarith only [this]
    have hprod : (129 * (257 / 128 : ℝ) * ((u_hi - u_lo) / u_lo)) * δ ≤
        (500 * ((u_hi - u_lo) / u_lo + 1)) * (ε / (1000 * ((u_hi - u_lo) / u_lo + 1))) :=
      mul_le_mul hcoef_le hδ_le hδ_pos.le (by positivity)
    have hhalf : (500 * ((u_hi - u_lo) / u_lo + 1)) * (ε / (1000 * ((u_hi - u_lo) / u_lo + 1))) =
        ε / 2 := by
      have hne : (u_hi - u_lo) / u_lo + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith only [heq, hprod, hhalf]
  have hterm_one :
      ((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ)) ≤ ε / 2 := by
    have hδ1 : (1 / 256 : ℝ) + (257 / 128 : ℝ) * δ ≤ 1 / 2 + δ := by
      have : δ ≤ 1 / 100 := min_le_left _ _
      linarith only [this, hδ_pos]
    have h1 : ((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ)) ≤
        (1 / 2 + δ) / (u_lo * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_right hδ1 hul_log_pos.le
    have h2 : (1 / 2 + δ) / (u_lo * Real.log (X : ℝ)) ≤ ε / 2 := by
      rw [div_le_iff₀ hul_log_pos]
      have h3 := (div_le_iff₀ (by positivity : 0 < u_lo * (ε / 2))).mp hlog_Xul_ge
      have hu_le1 : u_lo ≤ 1 := by linarith only [hlu, hu_hi]
      nlinarith only [h3, hu_le1, hε]
    exact h1.trans h2
  have hL_mul : (L : ℝ) * (((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ))) ≤
      (129 * (u_hi - u_lo) * Real.log (X : ℝ) + 1) *
        (((1 / 256 : ℝ) + (257 / 128 : ℝ) * δ) / (u_lo * Real.log (X : ℝ))) :=
    mul_le_mul_of_nonneg_right hL_le (by positivity)
  linarith only [hsum_bi, hL_mul, hterm_main, hterm_one]

/-! ### Part 4: `T185.3` — Odd-Selberg Upper Bound on a Single `(u_lo, u_hi]` Semiprime Slice -/

/-- **T185.3 (Selberg + Convolved Sawtooth Bound on `(p_n^{u_lo}, p_n^{u_hi}]`)**:
For `7 / 16 ≤ u_lo < u_hi ≤ 1 / 2`, `0 < r`, `2 * r ≤ 15 / 113`, `u_hi + 2 * r ≤ 64 / 113`, and
`0 < ε`, the `(1, 1 mod 4)` balanced-semiprime count across `q₁ ∈ (p_n^{u_lo}, p_n^{u_hi}]` is bounded
for large `n` by `((129 / 512) * ((u_hi - u_lo) / (u_lo * r)) + ε) * H_n / log p_n`. -/
theorem exists_one_mod_four_semiprime_slice_card_le
    {u_lo u_hi r ε : ℝ}
    (hu_lo : 7 / 16 ≤ u_lo) (hlu : u_lo < u_hi) (hu_hi : u_hi ≤ 1 / 2)
    (hr_pos : 0 < r) (hr_hi : 2 * r ≤ 15 / 113) (hsum : u_hi + 2 * r ≤ 64 / 113)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((nthPrime n : ℝ) ^ u_lo))
          (Nat.floor ((nthPrime n : ℝ) ^ u_hi))).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
        (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) ≤
      ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + ε) *
        (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) := by
  have hu_lo_pos : 0 < u_lo := by linarith only [hu_lo]
  have hmain_coef_nn : 0 ≤ (129 / 256 : ℝ) * ((u_hi - u_lo) / u_lo) := by
    have : 0 ≤ u_hi - u_lo := by linarith only [hlu]
    positivity
  -- Split `ε` into:
  -- 1) `T185.2` additive error `ε₁` + `log R` ratio slack `δ_R`,
  -- 2) sawtooth / endpoint error `< ε / 2 * H / log p`.
  let δ_R : ℝ := min (1 / 2 : ℝ) (ε * r / (4 * ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + 1)))
  have hδR_pos : 0 < δ_R := by
    have h1 : 0 < (129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + 1 := by
      have : 0 ≤ u_hi - u_lo := by linarith only [hlu]
      positivity
    exact lt_min (by norm_num) (by positivity)
  let ε₁ : ℝ := ε * r / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨N₂, hT185_2⟩ := exists_sum_inv_prime_one_mod_four_Ioc_rpow_le hu_lo_pos hlu hu_hi hε₁_pos
  obtain ⟨C_saw, hC_saw_pos, hT185_1⟩ := exists_abs_sum_convolved_odd_one_mod_four_prime_fract_le
  obtain ⟨C₀, hC₀, hdiv_le⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000)
  -- Large prime cutoff `P₀`:
  -- We need:
  -- - `N₂ ≤ p`, `3 ^ 16 ≤ p`, `R = ⌊p^r⌋ ≥ 3`, `(1 + δ_R) * r * log p ≥ ...` (`log R ≥ r * log p / (1 + δ_R)`),
  -- - sawtooth + `A_lo'` error `< (ε / 2) * H / log p` (`since H ≥ 2√p` and `U^{24999/50000} ≤ p^{1/2 - 1/50000}`).
  let K_err : ℝ := 12 * C_saw + 8 * C₀ ^ 2 + 100
  have hK_err_pos : 0 < K_err := by positivity
  let M_p : ℝ := max (max (N₂ : ℝ) (4 ^ 16 : ℝ))
    (max (Real.exp (1 / r * (1 + δ_R) / δ_R + 10))
      (max ((10 / r) ^ (1 / r))
        (((2000 * K_err * 1000000 / ε) ^ (1 / (1 / 50000 - 1 / 1000000 : ℝ))) + 100)))
  have hM_p_ge : 4 ^ 16 ≤ M_p := (le_max_right _ _).trans (le_max_left _ _)
  let N₀ : ℕ := Nat.ceil M_p
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp_ge_n : n ≤ p := by
    have : n + 2 ≤ p := Nat.add_two_le_nth_prime n
    omega
  have hp_ge_N₀ : N₀ ≤ p := hn.trans hp_ge_n
  have hp_ge_Mp : M_p ≤ (p : ℝ) := (Nat.le_ceil M_p).trans (by exact_mod_cast hp_ge_N₀)
  have hp_ge_N2 : N₂ ≤ p := by
    have h1 : (N₂ : ℝ) ≤ M_p := (le_max_left _ _).trans (le_max_left _ _)
    exact_mod_cast (h1.trans hp_ge_Mp)
  have hp_ge_4_16 : (4 : ℝ) ^ (16 : ℝ) ≤ (p : ℝ) := by
    have h1 : ((4 ^ 16 : ℕ) : ℝ) ≤ M_p := by
      have : (4 ^ 16 : ℝ) ≤ M_p := hM_p_ge
      simpa using this
    simpa using h1.trans hp_ge_Mp
  have hp_ge_3_16 : (3 : ℝ) ^ (16 : ℝ) ≤ (p : ℝ) :=
    (by norm_num : (3 : ℝ) ^ (16 : ℝ) ≤ (4 : ℝ) ^ (16 : ℝ)).trans hp_ge_4_16
  have hp_ge_16 : 16 ≤ p := by
    have h1 : (16 : ℝ) ≤ (3 : ℝ) ^ (16 : ℝ) := by norm_num
    exact_mod_cast (h1.trans hp_ge_3_16)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hU_eq : U = p + H := by
    dsimp only [U, p, H]; rw [counterexampleUpper_eq]; unfold andricaSpan; omega
  have hp_le_U : p ≤ U := by omega
  have hU_le_2p : U ≤ 2 * p := by
    have hsp : H ≤ p := andricaSpan_le_nthPrime (by omega)
    omega
  have hH_ge_2sqrt : 2 * Real.sqrt (p : ℝ) ≤ (H : ℝ) := by
    have h1 := Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))
    have hH_eq : (H : ℝ) = 1 + (Nat.floor (2 * Real.sqrt (p : ℝ)) : ℝ) := by
      dsimp [H]; unfold andricaSpan; push_cast; ring
    linarith only [h1, hH_eq]
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))
    have hH_eq : (H : ℝ) = 1 + (Nat.floor (2 * Real.sqrt (p : ℝ)) : ℝ) := by
      dsimp [H]; unfold andricaSpan; push_cast; ring
    have hsq1 : 1 ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
    linarith only [h1, hH_eq, hsq1]
  -- Properties of `R = Nat.floor ((p : ℝ) ^ r)`:
  set R : ℕ := Nat.floor ((p : ℝ) ^ r)
  have hp_r_ge10 : 10 ≤ (p : ℝ) ^ r := by
    have h1 : (10 / r) ^ (1 / r) ≤ M_p :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : (10 / r) ^ (1 / r) ≤ (p : ℝ) := h1.trans hp_ge_Mp
    have h10r_pos : 0 ≤ 10 / r := by positivity
    have h3 : ((10 / r) ^ (1 / r)) ^ r ≤ (p : ℝ) ^ r :=
      Real.rpow_le_rpow (Real.rpow_nonneg h10r_pos _) h2 hr_pos.le
    rw [← Real.rpow_mul h10r_pos, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at h3
    have h4 : 10 ≤ 10 / r := by
      have : r ≤ 1 := by linarith only [hr_hi]
      exact le_div_self (by norm_num) hr_pos this
    linarith only [h3, h4]
  have hR_bd := floor_bounds_of_ge_t185 (by linarith only [hp_r_ge10] : (2 : ℝ) ≤ (p : ℝ) ^ r)
  have hR_ge3 : 3 ≤ R := by
    have : (3 : ℝ) ≤ (R : ℝ) := by dsimp [R]; linarith only [hR_bd.1, hp_r_ge10]
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hlogR_ge : r * Real.log (p : ℝ) / (1 + δ_R) ≤ Real.log (R : ℝ) := by
    have hR_ge_half : (p : ℝ) ^ r / 2 ≤ (R : ℝ) := hR_bd.1
    have h1 : Real.log ((p : ℝ) ^ r / 2) ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by positivity) hR_ge_half
    have h2 : Real.log ((p : ℝ) ^ r / 2) = r * Real.log (p : ℝ) - Real.log 2 := by
      rw [Real.log_div (Real.rpow_pos_of_pos hp_pos r).ne' (by norm_num), Real.log_rpow hp_pos]
      ring
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hexp : Real.exp (1 / r * (1 + δ_R) / δ_R + 10) ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge_Mp
    have hlogp_ge : 1 / r * (1 + δ_R) / δ_R + 10 ≤ Real.log (p : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    have h3 : (1 + δ_R) ≤ δ_R * (r * Real.log (p : ℝ)) := by
      have ha : 1 / r * (1 + δ_R) / δ_R ≤ Real.log (p : ℝ) := by linarith only [hlogp_ge]
      have hb : (1 + δ_R) / δ_R ≤ r * Real.log (p : ℝ) := by
        rw [div_le_iff₀ hr_pos] at *
        have hc : (1 + δ_R) / δ_R = 1 / r * (1 + δ_R) / δ_R * r := by field_simp [hr_pos.ne']
        nlinarith only [ha, hr_pos, hδR_pos]
      exact (div_le_iff₀ hδR_pos).mp hb
    have h4 : r * Real.log (p : ℝ) / (1 + δ_R) ≤ r * Real.log (p : ℝ) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [h3, hδR_pos]
    linarith only [h1, h2, hlog2, h4]
  -- `R < p / q₁` for every `q₁ ≤ ⌊p^{u_hi}⌋₊`, so every prime `q₂ ∈ Ioc (p/q₁) (U/q₁)` is `> R`.
  have hR_lt_div : ∀ q₁ : ℕ, 1 ≤ q₁ → q₁ ≤ Nat.floor ((p : ℝ) ^ u_hi) → R < p / q₁ := by
    intro q₁ hq₁ hq₁_hi
    refine (Nat.lt_div_iff_mul_lt hq₁).mpr ?_
    have hq₁_R : (q₁ : ℝ) ≤ (p : ℝ) ^ u_hi :=
      (by exact_mod_cast hq₁_hi).trans (Nat.floor_le (Real.rpow_nonneg hp_pos.le _))
    have hR_R : (R : ℝ) ≤ (p : ℝ) ^ r := hR_bd.2
    have hmul_R : ((R + 1 : ℕ) : ℝ) * (q₁ : ℝ) ≤ (2 * (p : ℝ) ^ r) * (p : ℝ) ^ u_hi := by
      have hR1 : (R + 1 : ℝ) ≤ 2 * (p : ℝ) ^ r := by
        have : (1 : ℝ) ≤ (p : ℝ) ^ r := by linarith only [hp_r_ge10]
        linarith only [hR_R, this]
      push_cast
      exact mul_le_mul hR1 hq₁_R (Nat.cast_nonneg _) (by positivity)
    have hpow_hi : (p : ℝ) ^ r * (p : ℝ) ^ u_hi ≤ (p : ℝ) ^ (64 / 113 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
      linarith only [hr_pos, hsum]
    have hgap : 2 * (p : ℝ) ^ (64 / 113 : ℝ) < (p : ℝ) := by
      have h1 : (2 : ℝ) < (3 : ℝ) ^ (16 * (49 / 113 : ℝ)) := by
        have ha : (2 : ℝ) < (3 : ℝ) ^ (1 : ℝ) := by norm_num
        have hb : (3 : ℝ) ^ (1 : ℝ) ≤ (3 : ℝ) ^ (16 * (49 / 113 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        exact ha.trans_le hb
      have h2 : (3 : ℝ) ^ (16 * (49 / 113 : ℝ)) ≤ (p : ℝ) ^ (49 / 113 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hp_ge_3_16 (by norm_num : 0 ≤ (49 / 113 : ℝ))
        rw [← Real.rpow_mul (by norm_num)] at this
        exact this
      have h3 : (2 : ℝ) < (p : ℝ) ^ (49 / 113 : ℝ) := h1.trans_le h2
      have h4 := mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hp_pos (64 / 113 : ℝ))
      have h5 : (p : ℝ) ^ (49 / 113 : ℝ) * (p : ℝ) ^ (64 / 113 : ℝ) = (p : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      linarith only [h4, h5]
    have hfinal_R : ((R + 1 : ℕ) : ℝ) * (q₁ : ℝ) < (p : ℝ) := by
      have h2 : (2 * (p : ℝ) ^ r) * (p : ℝ) ^ u_hi ≤ 2 * (p : ℝ) ^ (64 / 113 : ℝ) := by
        linarith only [hpow_hi]
      exact (hmul_R.trans h2).trans_lt hgap
    have hnat : (R + 1) * q₁ < p := by exact_mod_cast hfinal_R
    nlinarith only [hnat, hq₁]
  -- Now apply `selbergOddWeight R` (`T181.2`) + `card_Ioc_mod_four_eq_one_dvd_eq` (`T181.3`):
  have hsel := selbergOddWeight_properties_and_quad_form hR_ge3
  rcases hsel with ⟨_, hnotodd, hsupp, habs_sel, hsifted, hquad_eq, hquad_le⟩
  set B_set : Finset ℕ := (Finset.Icc 1 (R ^ 2)).filter Odd
  let w_sel : ℕ → ℝ := fun b ↦
    ∑ ab ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Nat.lcm ab.1 ab.2 = b),
      selbergOddWeight R ab.1 * selbergOddWeight R ab.2
  have hw_sel_abs : ∀ b : ℕ, |w_sel b| ≤ (b.divisors.card : ℝ) ^ 2 := by
    intro b
    dsimp [w_sel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Nat.lcm ab.1 ab.2 = b) ⊆
        b.divisors ×ˢ b.divisors := by
      intro ab hab
      have hmf := Finset.mem_filter.mp hab
      have hmp := Finset.mem_product.mp hmf.1
      have ha1 : 1 ≤ ab.1 := (Finset.mem_Icc.mp hmp.1).1
      have ha2 : 1 ≤ ab.2 := (Finset.mem_Icc.mp hmp.2).1
      have hb_pos : 0 < b := by rw [← hmf.2]; exact Nat.lcm_pos ha1 ha2
      exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hmf.2 ▸ Nat.dvd_lcm_left ab.1 ab.2, hb_pos.ne'⟩,
         Nat.mem_divisors.mpr ⟨hmf.2 ▸ Nat.dvd_lcm_right ab.1 ab.2, hb_pos.ne'⟩⟩
    have hpt : ∀ ab ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Nat.lcm ab.1 ab.2 = b),
        |selbergOddWeight R ab.1 * selbergOddWeight R ab.2| ≤ 1 := fun ab _ ↦ by
      rw [abs_mul]
      exact mul_le_one₀ (habs_sel ab.1) (abs_nonneg _) (habs_sel ab.2)
    calc ∑ ab ∈ _, |selbergOddWeight R ab.1 * selbergOddWeight R ab.2|
        ≤ ∑ _ab ∈ _, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = ((((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Nat.lcm ab.1 ab.2 = b)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((b.divisors ×ˢ b.divisors).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (b.divisors.card : ℝ) ^ 2 := by rw [Finset.card_product]; push_cast; ring
  let Q_slice : Finset ℕ :=
    (Finset.Ioc (Nat.floor ((p : ℝ) ^ u_lo)) (Nat.floor ((p : ℝ) ^ u_hi))).filter
      (fun q ↦ q.Prime ∧ q % 4 = 1)
  have hslice_q : ∀ q₁ ∈ Q_slice,
      (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ) ≤
      (H : ℝ) / (4 * (q₁ : ℝ)) *
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)) -
        ∑ b ∈ B_set, w_sel b *
          (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) +
        ∑ b ∈ B_set, w_sel b *
          (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) := by
    intro q₁ hq₁
    have hq₁_f := Finset.mem_filter.mp hq₁
    have hq₁_ioc := Finset.mem_Ioc.mp hq₁_f.1
    have hq₁_pos : 1 ≤ q₁ := hq₁_f.2.1.pos
    have hR_lt_pq : R < p / q₁ := hR_lt_div q₁ hq₁_pos hq₁_ioc.2
    have hcard_sel :
        (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ) ≤
        ∑ q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q ↦ q % 4 = 1),
          (∑ a ∈ q₂.divisors, selbergOddWeight R a) ^ 2 := by
      have h1 :
          (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ) =
          ∑ q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1),
            (∑ a ∈ q₂.divisors, selbergOddWeight R a) ^ 2 := by
        trans ∑ _q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1), (1 : ℝ)
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        · refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
          have hq2 := Finset.mem_filter.mp hq₂
          have hq2_gtR : R < q₂ := lt_of_le_of_lt hR_lt_pq (Finset.mem_Ioc.mp hq2.1).1
          symm
          refine hsifted q₂ hq2.2.1.pos fun d hd _ hdR hdvd ↦ ?_
          rcases hq2.2.1.eq_one_or_self_of_dvd d hdvd with rfl | rfl
          · exact Nat.not_prime_one hd
          · omega
      have hsub : (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1) ⊆
          (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q ↦ q % 4 = 1) := by
        intro q hq; have := Finset.mem_filter.mp hq; exact Finset.mem_filter.mpr ⟨this.1, this.2.2⟩
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hswap :
        (∑ q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q ↦ q % 4 = 1),
          (∑ a ∈ q₂.divisors, selbergOddWeight R a) ^ 2) =
        ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          (selbergOddWeight R a₁ * selbergOddWeight R a₂) *
            (((Finset.Ioc (p / q₁) (U / q₁)).filter
              (fun q₂ ↦ q₂ % 4 = 1 ∧ Nat.lcm a₁ a₂ ∣ q₂)).card : ℝ) := by
      have hdiv_rw : ∀ q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q ↦ q % 4 = 1),
          (∑ a ∈ q₂.divisors, selbergOddWeight R a) ^ 2 =
          ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            if Nat.lcm a₁ a₂ ∣ q₂ then selbergOddWeight R a₁ * selbergOddWeight R a₂ else 0 := by
        intro q₂ hq₂
        have hq2_pos : 0 < q₂ := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1; omega
        have hinner : ∑ a ∈ q₂.divisors, selbergOddWeight R a =
            ∑ a ∈ Finset.Icc 1 R, if a ∣ q₂ then selbergOddWeight R a else 0 := by
          rw [← Finset.sum_filter (p := (· ∣ q₂))]
          refine Finset.sum_subset_zero_on_sdiff (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
          · have ha_mem := Finset.mem_filter.mp ha
            exact Nat.mem_divisors.mpr ⟨ha_mem.2, hq2_pos.ne'⟩
          · have ha_sdiff := Finset.mem_sdiff.mp ha
            have ha_dvd := Nat.mem_divisors.mp ha_sdiff.1
            have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd.1 hq2_pos
            have hnot : ¬ a ≤ R := fun hle ↦
              ha_sdiff.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, hle⟩, ha_dvd.1⟩)
            exact hsupp a (by omega)
        rw [hinner, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
        by_cases h1 : a₁ ∣ q₂ <;> by_cases h2 : a₂ ∣ q₂
        · have hl : Nat.lcm a₁ a₂ ∣ q₂ := Nat.lcm_dvd h1 h2
          simp [h1, h2, hl]
        · have hl : ¬ Nat.lcm a₁ a₂ ∣ q₂ := fun h ↦ h2 ((Nat.dvd_lcm_right a₁ a₂).trans h)
          simp [h1, h2, hl]
        · have hl : ¬ Nat.lcm a₁ a₂ ∣ q₂ := fun h ↦ h1 ((Nat.dvd_lcm_left a₁ a₂).trans h)
          simp [h1, h2, hl]
        · have hl : ¬ Nat.lcm a₁ a₂ ∣ q₂ := fun h ↦ h1 ((Nat.dvd_lcm_left a₁ a₂).trans h)
          simp [h1, h2, hl]
      rw [Finset.sum_congr rfl hdiv_rw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      trans ∑ q₂ ∈ (Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂ % 4 = 1 ∧ Nat.lcm a₁ a₂ ∣ q₂),
          (selbergOddWeight R a₁ * selbergOddWeight R a₂)
      · rw [← Finset.sum_filter (p := (fun q₂ ↦ Nat.lcm a₁ a₂ ∣ q₂))]
        congr 1; ext q; simp only [Finset.mem_filter]; tauto
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfib :
        (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          (selbergOddWeight R a₁ * selbergOddWeight R a₂) *
            (((Finset.Ioc (p / q₁) (U / q₁)).filter
              (fun q₂ ↦ q₂ % 4 = 1 ∧ Nat.lcm a₁ a₂ ∣ q₂)).card : ℝ)) =
        ∑ b ∈ B_set, w_sel b *
          (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂ % 4 = 1 ∧ b ∣ q₂)).card : ℝ) := by
      have hpair :
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            (selbergOddWeight R a₁ * selbergOddWeight R a₂) *
              (((Finset.Ioc (p / q₁) (U / q₁)).filter
                (fun q₂ ↦ q₂ % 4 = 1 ∧ Nat.lcm a₁ a₂ ∣ q₂)).card : ℝ)) =
          ∑ ab ∈ (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R),
            (if Odd ab.1 ∧ Odd ab.2 then
              (selbergOddWeight R ab.1 * selbergOddWeight R ab.2) *
                (((Finset.Ioc (p / q₁) (U / q₁)).filter
                  (fun q₂ ↦ q₂ % 4 = 1 ∧ Nat.lcm ab.1 ab.2 ∣ q₂)).card : ℝ)
            else 0) := by
        rw [Finset.sum_product']
        refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
        by_cases ho1 : Odd a₁ <;> by_cases ho2 : Odd a₂
        · simp [ho1, ho2]
        · simp [ho1, ho2, hnotodd a₂ ho2]
        · simp [ho1, ho2, hnotodd a₁ ho1]
        · simp [ho1, ho2, hnotodd a₁ ho1]
      have hsub_odd :
          ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Odd ab.1 ∧ Odd ab.2) ⊆
            (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R) := Finset.filter_subset _ _
      have hmaps :
          ∀ ab ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Odd ab.1 ∧ Odd ab.2),
            Nat.lcm ab.1 ab.2 ∈ B_set := by
        intro ab hab
        have hmf := Finset.mem_filter.mp hab
        have hmp := Finset.mem_product.mp hmf.1
        have ha1 := Finset.mem_Icc.mp hmp.1
        have ha2 := Finset.mem_Icc.mp hmp.2
        have h1 : 1 ≤ Nat.lcm ab.1 ab.2 := Nat.lcm_pos ha1.1 ha2.1
        have h2 : Nat.lcm ab.1 ab.2 ≤ R ^ 2 := by
          have := Nat.lcm_le_mul ab.1 ab.2
          have : ab.1 * ab.2 ≤ R * R := Nat.mul_le_mul ha1.2 ha2.2
          nlinarith only [‹Nat.lcm ab.1 ab.2 ≤ ab.1 * ab.2›, this]
        have ho : Odd (Nat.lcm ab.1 ab.2) :=
          (hmf.2.1.mul hmf.2.2).of_dvd_nat (Nat.lcm_dvd_mul ab.1 ab.2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, ho⟩
      rw [hpair, ← Finset.sum_filter (p := (fun ab : ℕ × ℕ ↦ Odd ab.1 ∧ Odd ab.2))]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun ab ↦ (selbergOddWeight R ab.1 * selbergOddWeight R ab.2) *
          (((Finset.Ioc (p / q₁) (U / q₁)).filter
            (fun q₂ ↦ q₂ % 4 = 1 ∧ Nat.lcm ab.1 ab.2 ∣ q₂)).card : ℝ))]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_odd : Odd b := (Finset.mem_filter.mp hb).2
      have hfilt_eq :
          (((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Odd ab.1 ∧ Odd ab.2)).filter
              (fun ab ↦ Nat.lcm ab.1 ab.2 = b) =
            ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Nat.lcm ab.1 ab.2 = b) := by
        ext ab
        simp only [Finset.mem_filter]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
        rw [← h.2] at hb_odd
        exact ⟨hb_odd.of_dvd_nat (Nat.dvd_lcm_left ab.1 ab.2),
          hb_odd.of_dvd_nat (Nat.dvd_lcm_right ab.1 ab.2)⟩
      rw [hfilt_eq]
      trans ∑ ab ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Nat.lcm ab.1 ab.2 = b),
          (selbergOddWeight R ab.1 * selbergOddWeight R ab.2) *
            (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂ % 4 = 1 ∧ b ∣ q₂)).card : ℝ)
      · refine Finset.sum_congr rfl fun ab hab ↦ ?_
        rw [(Finset.mem_filter.mp hab).2]
      · rw [← Finset.sum_mul]
    have hcard_b_eq : ∀ b ∈ B_set,
        (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂ % 4 = 1 ∧ b ∣ q₂)).card : ℝ) =
        (H : ℝ) / (4 * (b : ℝ) * (q₁ : ℝ)) -
          (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) +
          (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) := by
      intro b hb
      have hb_odd : Odd b := (Finset.mem_filter.mp hb).2
      have hb_pos : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      set c_b : ℕ := if b % 4 = 1 then 3 else 1
      have hT181 := card_Ioc_mod_four_eq_one_dvd_eq (Nat.div_le_div_right hp_le_U) hb_odd
      dsimp only at hT181
      have hdiv_le : (p / q₁ + c_b * b) / (4 * b) ≤ (U / q₁ + c_b * b) / (4 * b) :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right hp_le_U) _)
      have hdiv_M : ∀ M : ℕ,
          ((M / q₁ + c_b * b) / (4 * b) : ℕ) = (M + c_b * b * q₁) / (4 * b * q₁) := by
        intro M
        have h1 : M / q₁ + c_b * b = (M + c_b * b * q₁) / q₁ :=
          (Nat.add_mul_div_right M (c_b * b) hq₁_pos).symm
        rw [h1, Nat.div_div_eq_div_mul, show q₁ * (4 * b) = 4 * b * q₁ by ring]
      have hcast_div : ∀ M : ℕ,
          (((M + c_b * b * q₁) / (4 * b * q₁) : ℕ) : ℝ) =
          ((M + c_b * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ) -
            Int.fract (((M + c_b * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) := by
        intro M
        have hnn : 0 ≤ ((M + c_b * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ) := by positivity
        have hfl_nat : Nat.floor (((M + c_b * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) =
            (M + c_b * b * q₁) / (4 * b * q₁) :=
          Nat.floor_div_eq_div _ _
        have hfl_int : Int.floor (((M + c_b * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) =
            (((M + c_b * b * q₁) / (4 * b * q₁) : ℕ) : ℤ) := by
          rw [← hfl_nat]; exact Int.floor_eq_natFloor hnn
        rw [Int.fract, hfl_int]; push_cast; ring
      rw [hT181, Nat.cast_sub hdiv_le, hdiv_M U, hdiv_M p, hcast_div U, hcast_div p]
      have hden_ne : (4 * (b : ℝ) * (q₁ : ℝ)) ≠ 0 := by positivity
      have hU_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      push_cast; rw [hU_R]
      field_simp [hden_ne]; ring
    have hmain_b :
        ∑ b ∈ B_set, w_sel b * ((H : ℝ) / (4 * (b : ℝ) * (q₁ : ℝ))) =
        (H : ℝ) / (4 * (q₁ : ℝ)) *
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)) := by
      have hterm_b : ∀ b ∈ B_set,
          w_sel b * ((H : ℝ) / (4 * (b : ℝ) * (q₁ : ℝ))) =
          ((H : ℝ) / (4 * (q₁ : ℝ))) * (w_sel b / (b : ℝ)) := fun b _ ↦ by ring
      rw [Finset.sum_congr rfl hterm_b, ← Finset.mul_sum]
      congr 1
      have hw_sum :
          (∑ b ∈ B_set, w_sel b / (b : ℝ)) =
          ∑ ab ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Odd ab.1 ∧ Odd ab.2),
            selbergOddWeight R ab.1 * selbergOddWeight R ab.2 / (Nat.lcm ab.1 ab.2 : ℝ) := by
        have hmaps :
            ∀ ab ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Odd ab.1 ∧ Odd ab.2),
              Nat.lcm ab.1 ab.2 ∈ B_set := by
          intro ab hab
          have hmf := Finset.mem_filter.mp hab
          have hmp := Finset.mem_product.mp hmf.1
          have ha1 := Finset.mem_Icc.mp hmp.1
          have ha2 := Finset.mem_Icc.mp hmp.2
          have h1 : 1 ≤ Nat.lcm ab.1 ab.2 := Nat.lcm_pos ha1.1 ha2.1
          have h2 : Nat.lcm ab.1 ab.2 ≤ R ^ 2 := by
            have := Nat.lcm_le_mul ab.1 ab.2
            have : ab.1 * ab.2 ≤ R * R := Nat.mul_le_mul ha1.2 ha2.2
            nlinarith only [‹Nat.lcm ab.1 ab.2 ≤ ab.1 * ab.2›, this]
          have ho : Odd (Nat.lcm ab.1 ab.2) :=
            (hmf.2.1.mul hmf.2.2).of_dvd_nat (Nat.lcm_dvd_mul ab.1 ab.2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, ho⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps
          (fun ab ↦ selbergOddWeight R ab.1 * selbergOddWeight R ab.2 / (Nat.lcm ab.1 ab.2 : ℝ))]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hb_odd : Odd b := (Finset.mem_filter.mp hb).2
        have hfilt_eq :
            (((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Odd ab.1 ∧ Odd ab.2)).filter
                (fun ab ↦ Nat.lcm ab.1 ab.2 = b) =
              ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun ab ↦ Nat.lcm ab.1 ab.2 = b) := by
          ext ab; simp only [Finset.mem_filter]
          refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
          rw [← h.2] at hb_odd
          exact ⟨hb_odd.of_dvd_nat (Nat.dvd_lcm_left ab.1 ab.2),
            hb_odd.of_dvd_nat (Nat.dvd_lcm_right ab.1 ab.2)⟩
        rw [hfilt_eq, Finset.sum_div]
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        rw [(Finset.mem_filter.mp hab).2]
      rw [hw_sum, Finset.sum_filter, Finset.sum_product']
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
      by_cases ho1 : Odd a₁ <;> by_cases ho2 : Odd a₂
      · simp [ho1, ho2]
      · simp [ho1, ho2, hnotodd a₂ ho2]
      · simp [ho1, ho2, hnotodd a₁ ho1]
      · simp [ho1, ho2, hnotodd a₁ ho1]
    rw [hswap, hfib] at hcard_sel
    have hrew_b :
        ∑ b ∈ B_set, w_sel b *
          (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂ % 4 = 1 ∧ b ∣ q₂)).card : ℝ) =
        (H : ℝ) / (4 * (q₁ : ℝ)) *
            (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
              selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)) -
          ∑ b ∈ B_set, w_sel b *
            (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) +
          ∑ b ∈ B_set, w_sel b *
            (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) := by
      have h1 : ∀ b ∈ B_set,
          w_sel b * (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂ % 4 = 1 ∧ b ∣ q₂)).card : ℝ) =
          w_sel b * ((H : ℝ) / (4 * (b : ℝ) * (q₁ : ℝ))) -
            w_sel b * (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) +
            w_sel b * (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) := fun b hb ↦ by
        rw [hcard_b_eq b hb]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmain_b]
    exact hrew_b ▸ hcard_sel
  -- Sum `hslice_q` over `q₁ ∈ Q_slice`!
  have hsum_q :
      ∑ q₁ ∈ Q_slice,
        (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ) ≤
      (∑ q₁ ∈ Q_slice, (H : ℝ) / (4 * (q₁ : ℝ)) *
        (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ))) +
      |∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
        (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
          ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| +
      |∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
        (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
          ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| := by
    have h1 := Finset.sum_le_sum hslice_q
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    have h2 : -∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
        (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
          ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) ≤
        |∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
          (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| := neg_le_abs _
    have h3 : ∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
        (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
          ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) ≤
        |∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
          (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| := le_abs_self _
    linarith only [h1, h2, h3]
  -- 1) Bound the main term via `hquad_le` + `hlogR_ge` + `hT185_2`:
  have hmain_bd :
      (∑ q₁ ∈ Q_slice, (H : ℝ) / (4 * (q₁ : ℝ)) *
        (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ))) ≤
      ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + ε / 2) * (H : ℝ) / Real.log (p : ℝ) := by
    have hquad_2 :
        ∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
          selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ) ≤
        2 * (1 + δ_R) / (r * Real.log (p : ℝ)) := by
      have h1 := hquad_eq ▸ hquad_le
      have h2 : 2 / Real.log (R : ℝ) ≤ 2 / (r * Real.log (p : ℝ) / (1 + δ_R)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogR_ge
      have h3 : 2 / (r * Real.log (p : ℝ) / (1 + δ_R)) = 2 * (1 + δ_R) / (r * Real.log (p : ℝ)) := by
        field_simp [hr_pos.ne', hlogp_pos.ne']
      exact h1.trans (h2.trans_eq h3)
    have hinv_q := hT185_2 p hp_ge_N2
    have hmain_re :
        (∑ q₁ ∈ Q_slice, (H : ℝ) / (4 * (q₁ : ℝ)) *
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ))) =
        ((H : ℝ) / 4 *
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ))) *
          ∑ q₁ ∈ Q_slice, (1 : ℝ) / (q₁ : ℝ) := by
      rw [← Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ ↦ by ring
    have hcoef_bd :
        (H : ℝ) / 4 *
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ)) ≤
        (1 + δ_R) / 2 * (H : ℝ) / (r * Real.log (p : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hquad_2 (by positivity : 0 ≤ (H : ℝ) / 4)
      linarith only [h1, show (H : ℝ) / 4 * (2 * (1 + δ_R) / (r * Real.log (p : ℝ))) =
        (1 + δ_R) / 2 * (H : ℝ) / (r * Real.log (p : ℝ)) by ring]
    have hsum_q_nn : 0 ≤ ∑ q₁ ∈ Q_slice, (1 : ℝ) / (q₁ : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hprod_bd :
        ((H : ℝ) / 4 *
          (∑ a₁ ∈ Finset.Icc 1 R, ∑ a₂ ∈ Finset.Icc 1 R,
            selbergOddWeight R a₁ * selbergOddWeight R a₂ / (Nat.lcm a₁ a₂ : ℝ))) *
          (∑ q₁ ∈ Q_slice, (1 : ℝ) / (q₁ : ℝ)) ≤
        ((1 + δ_R) / 2 * (H : ℝ) / (r * Real.log (p : ℝ))) *
          ((129 / 256 : ℝ) * ((u_hi - u_lo) / u_lo) + ε₁) :=
      mul_le_mul hcoef_bd hinv_q hsum_q_nn (by positivity)
    have hfact_eq :
        ((1 + δ_R) / 2 * (H : ℝ) / (r * Real.log (p : ℝ))) *
          ((129 / 256 : ℝ) * ((u_hi - u_lo) / u_lo) + ε₁) =
        ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) +
          (δ_R * ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r))) +
            (1 + δ_R) / (2 * r) * ε₁)) *
          (H : ℝ) / Real.log (p : ℝ) := by
      field_simp [hu_lo_pos.ne', hr_pos.ne', hlogp_pos.ne']; ring
    have herr_δ : δ_R * ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r))) ≤ ε / 4 := by
      have h1 : δ_R ≤ ε * r / (4 * ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + 1)) :=
        min_le_right _ _
      have h2 : (129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) ≤
          (129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + 1 := by linarith
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hden_ne : (129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + 1 ≠ 0 := by positivity
      have h4 : (ε * r / (4 * ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + 1))) *
            ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + 1) = ε * r / 4 := by
        field_simp [hden_ne]
      have hr1 : r ≤ 1 := by linarith only [hr_hi]
      have h5 : ε * r / 4 ≤ ε / 4 := by nlinarith only [hr1, hε]
      exact h3.trans (h4.le.trans h5)
    have herr_ε₁ : (1 + δ_R) / (2 * r) * ε₁ ≤ ε / 4 := by
      have hδ_le : δ_R ≤ 1 / 2 := min_le_left _ _
      have h1 : (1 + δ_R) / (2 * r) * (ε * r / 4) = (1 + δ_R) * ε / 8 := by
        field_simp [hr_pos.ne']; ring
      dsimp [ε₁]; rw [h1]; nlinarith only [hδ_le, hε]
    rw [hmain_re]
    refine hprod_bd.trans (hfact_eq ▸ ?_)
    have hcoeff : (129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) +
        (δ_R * ((129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r))) +
          (1 + δ_R) / (2 * r) * ε₁) ≤
        (129 / 512 : ℝ) * ((u_hi - u_lo) / (u_lo * r)) + ε / 2 := by
      linarith only [herr_δ, herr_ε₁]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) hlogp_pos.le
  -- 2) Bound both `(b, q₁)` sawtooth sums via `hT185_1` + Abel summation:
  have hU_7_16 : (U : ℝ) ^ (7 / 16 : ℝ) < (p : ℝ) ^ (7 / 16 : ℝ) + 1 := by
    have hUp_ge1 : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr (by exact_mod_cast hp_le_U)
    have hpow : ((U : ℝ) / (p : ℝ)) ^ (7 / 16 : ℝ) ≤ (U : ℝ) / (p : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hUp_ge1 (by norm_num)
    rw [Real.div_rpow (Nat.cast_nonneg _) hp_pos.le] at hpow
    have hp7_pos : 0 < (p : ℝ) ^ (7 / 16 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hmul := (div_le_iff₀ hp7_pos).mp hpow
    have hU_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
    have hmul_eq : (U : ℝ) / (p : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) =
        (p : ℝ) ^ (7 / 16 : ℝ) + (H : ℝ) * (p : ℝ) ^ (-9 / 16 : ℝ) := by
      rw [hU_R, add_div, div_self hp_pos.ne', add_mul, one_mul]
      congr 1
      have hdiv : (H : ℝ) / (p : ℝ) * (p : ℝ) ^ (7 / 16 : ℝ) =
          (H : ℝ) * ((p : ℝ) ^ (7 / 16 : ℝ) / (p : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
      rw [hdiv, ← Real.rpow_sub hp_pos]; norm_num
    have hHp : (H : ℝ) * (p : ℝ) ^ (-9 / 16 : ℝ) ≤ 3 * (p : ℝ) ^ (-1 / 16 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hH_le_3sqrt (Real.rpow_nonneg hp_pos.le _)
      rw [Real.sqrt_eq_rpow] at h1
      have h2 : 3 * (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-9 / 16 : ℝ) = 3 * (p : ℝ) ^ (-1 / 16 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos]; norm_num
      exact h1.trans_eq h2
    have hp16 : (4 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 : ((4 : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp_ge_4_16 (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1
      simpa using h1
    have hneg16 : 3 * (p : ℝ) ^ (-1 / 16 : ℝ) < 1 := by
      have h1 : (p : ℝ) ^ (-1 / 16 : ℝ) = 1 / (p : ℝ) ^ (1 / 16 : ℝ) := by
        rw [Real.rpow_neg hp_pos.le, one_div]
      rw [h1]
      have h2 : 1 / (p : ℝ) ^ (1 / 16 : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hp16
      linarith only [h2]
    linarith only [hmul, hmul_eq, hHp, hneg16]
  have hsaw_X : ∀ X : ℕ, p ≤ X → X ≤ 2 * p →
      |∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
        (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
          ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
      (4 * C_saw + 2 * C₀ ^ 2) * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
    intro X hpX hX2p
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    set A_lo0 : ℕ := Nat.floor ((p : ℝ) ^ u_lo)
    set A_hi : ℕ := Nat.floor ((p : ℝ) ^ u_hi)
    set A_lo' : ℕ := max A_lo0 (Nat.floor ((U : ℝ) ^ (7 / 16 : ℝ)))
    have hAlo'_le : A_lo' ≤ A_lo0 + 1 := by
      have hfl_U : Nat.floor ((U : ℝ) ^ (7 / 16 : ℝ)) ≤ Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ)) + 1 := by
        have h1 : (U : ℝ) ^ (7 / 16 : ℝ) < ((Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ)) + 1 + 1 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one ((p : ℝ) ^ (7 / 16 : ℝ))
          push_cast; linarith only [hU_7_16, this]
        exact Nat.lt_succ_iff.mp ((Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr h1)
      have hfl_p : Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ)) ≤ A_lo0 := by
        apply Nat.floor_mono
        exact Real.rpow_le_rpow_of_exponent_le hp_gt1.le hu_lo
      exact max_le (by omega) (by omega)
    have hX716 : Nat.floor ((X : ℝ) ^ (7 / 16 : ℝ)) ≤ A_lo' := by
      have h1 : Nat.floor ((X : ℝ) ^ (7 / 16 : ℝ)) ≤ Nat.floor ((U : ℝ) ^ (7 / 16 : ℝ)) := by
        apply Nat.floor_mono
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : X ≤ U)) (by norm_num)
      exact h1.trans (le_max_right _ _)
    have hR2_le : ((R ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ) := by
      have h1 : (R : ℝ) ^ 2 ≤ ((p : ℝ) ^ r) ^ 2 := by
        have := hR_bd.2
        have hRnn : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
        gcongr
      have h2 : ((p : ℝ) ^ r) ^ 2 = (p : ℝ) ^ (2 * r) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ r), ← Real.rpow_mul hp_pos.le]; ring_nf
      have h3 : (p : ℝ) ^ (2 * r) ≤ (p : ℝ) ^ (15 / 113 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp_gt1.le hr_hi
      have h4 : (p : ℝ) ^ (15 / 113 : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ) :=
        Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hpX) (by norm_num)
      push_cast; exact h1.trans (h2.le.trans (h3.trans h4))
    have hR2_prod : ∀ t : ℕ, t ≤ A_hi → ((R ^ 2 : ℕ) : ℝ) * (t : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) := by
      intro t ht
      have h1 : (R : ℝ) ^ 2 * (t : ℝ) ≤ (p : ℝ) ^ (2 * r) * (p : ℝ) ^ u_hi := by
        have ha : (R : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 * r) := by
          have := hR_bd.2
          have hRnn : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
          have hb : (R : ℝ) ^ 2 ≤ ((p : ℝ) ^ r) ^ 2 := by gcongr
          rw [← Real.rpow_natCast ((p : ℝ) ^ r), ← Real.rpow_mul hp_pos.le] at hb
          simpa [mul_comm] using hb
        have hb : (t : ℝ) ≤ (p : ℝ) ^ u_hi :=
          (by exact_mod_cast ht).trans (Nat.floor_le (Real.rpow_nonneg hp_pos.le _))
        exact mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
      have h2 : (p : ℝ) ^ (2 * r) * (p : ℝ) ^ u_hi ≤ (p : ℝ) ^ (64 / 113 : ℝ) := by
        rw [← Real.rpow_add hp_pos]
        exact Real.rpow_le_rpow_of_exponent_le hp_gt1.le (by linarith only [hsum])
      have h3 : (p : ℝ) ^ (64 / 113 : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) :=
        Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hpX) (by norm_num)
      push_cast; exact h1.trans (h2.trans h3)
    -- Split `Q_slice` at `A_lo'`: `Ioc A_lo0 (min A_hi A_lo')` (≤ 1 element) and `Ioc A_lo' A_hi`:
    let Q_pre := Q_slice.filter (· ≤ A_lo')
    let Q_post := Q_slice.filter (fun q₁ ↦ A_lo' < q₁)
    have hsplit_Q :
        (∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
          (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) =
        (∑ q₁ ∈ Q_pre, ∑ b ∈ B_set, w_sel b *
          (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) +
        (∑ q₁ ∈ Q_post, ∑ b ∈ B_set, w_sel b *
          (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) :=
      (Finset.sum_filter_add_sum_filter_not Q_slice (· ≤ A_lo') _).symm.trans (by
        congr 2; ext q; simp only [Q_post, Finset.mem_filter, not_le])
    -- Pre part: `Q_pre.card ≤ 1` and `∑ b ∈ B_set, |w_sel b| ≤ C₀^2 * X^{15/113 + 1/500000}`!
    have hpre_bd :
        |∑ q₁ ∈ Q_pre, ∑ b ∈ B_set, w_sel b *
          (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
        2 * C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
      have hcard_pre : Q_pre.card ≤ 1 := by
        have hsub : Q_pre ⊆ Finset.Ioc A_lo0 A_lo' := by
          intro q₁ hq₁
          have h1 := Finset.mem_filter.mp hq₁
          have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1.1).1
          exact Finset.mem_Ioc.mpr ⟨h2.1, h1.2⟩
        exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Ioc]; omega)
      have hb_sum : ∑ b ∈ B_set, |w_sel b| ≤ C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) := by
        have hpt : ∀ b ∈ B_set, |w_sel b| ≤ C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
          intro b hb
          have hb_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
          have hbX : b ≤ X := by
            have hR2X : (R ^ 2 : ℝ) ≤ (X : ℝ) :=
              (by simpa using hR2_le).trans
                (by simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num : (15 / 113 : ℝ) ≤ 1))
            exact hb_mem.2.trans (by exact_mod_cast hR2X)
          have hd1 : (b.divisors.card : ℝ) ≤ C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ) :=
            (hdiv_le b hb_mem.1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hbX) (by norm_num))
              (by linarith only [hC₀]))
          have hd2 : (b.divisors.card : ℝ) ^ 2 ≤ (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 := by gcongr
          have hsq : (C₀ * (X : ℝ) ^ (1 / 1000000 : ℝ)) ^ 2 = C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := by
            rw [mul_pow, rpow_sq_eq_t185 hX_pos.le]; norm_num
          exact (hw_sel_abs b).trans (hd2.trans_eq hsq)
        have hcard_b : (B_set.card : ℝ) ≤ (X : ℝ) ^ (15 / 113 : ℝ) := by
          have : B_set.card ≤ R ^ 2 := (Finset.card_filter_le _ _).trans (by simp)
          exact (by exact_mod_cast this).trans hR2_le
        calc ∑ b ∈ B_set, |w_sel b|
            ≤ ∑ _b ∈ B_set, C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ) := Finset.sum_le_sum hpt
          _ = (B_set.card : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (X : ℝ) ^ (15 / 113 : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_b (by positivity)
          _ = C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) := by
              rw [show (X : ℝ) ^ (15 / 113 : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (1 / 500000 : ℝ)) =
                  C₀ ^ 2 * ((X : ℝ) ^ (15 / 113 : ℝ) * (X : ℝ) ^ (1 / 500000 : ℝ)) by ring,
                ← Real.rpow_add hX_pos]
      have hq_pt : ∀ q₁ ∈ Q_pre, |∑ b ∈ B_set, w_sel b *
          (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤ C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) := by
        intro q₁ _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt_b : ∀ b ∈ B_set, |w_sel b *
            (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤ |w_sel b| := fun b _ ↦ by
          rw [abs_mul]
          have hfr : |Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2| ≤ 1 := by
            have h0 := Int.fract_nonneg (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ))
            have h1 := Int.fract_lt_one (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
              ((4 * b * q₁ : ℕ) : ℝ))
            rw [abs_le]; constructor <;> linarith
          calc |w_sel b| * |Int.fract _ - 1 / 2| ≤ |w_sel b| * 1 :=
                mul_le_mul_of_nonneg_left hfr (abs_nonneg _)
            _ = |w_sel b| := mul_one _
        exact (Finset.sum_le_sum hpt_b).trans hb_sum
      have h1 : |∑ q₁ ∈ Q_pre, ∑ b ∈ B_set, w_sel b * _| ≤
          (Q_pre.card : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q₁ ∈ Q_pre, |∑ b ∈ B_set, w_sel b * _|
            ≤ ∑ _q₁ ∈ Q_pre, C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) :=
              Finset.sum_le_sum hq_pt
          _ = (Q_pre.card : ℝ) * (C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (Q_pre.card : ℝ) ≤ 1 := by exact_mod_cast hcard_pre
      have h3 : (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) ≤ (X : ℝ) ^ (24999 / 50000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
      calc |∑ q₁ ∈ Q_pre, ∑ b ∈ B_set, w_sel b * _|
          ≤ 1 * (C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ ≤ 2 * C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
            have : 0 ≤ C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by positivity
            have h4 : C₀ ^ 2 * (X : ℝ) ^ (15 / 113 + 1 / 500000 : ℝ) ≤
                C₀ ^ 2 * (X : ℝ) ^ (24999 / 50000 : ℝ) := by gcongr
            linarith only [h4, this]
    -- Post part: split `B_set` into `b % 4 = 1` (`c = 3`) and `b % 4 = 3` (`c = 1`), then apply Abel + `hT185_1`!
    have hpost_bd :
        |∑ q₁ ∈ Q_post, ∑ b ∈ B_set, w_sel b *
          (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
            ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
        4 * C_saw * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
      by_cases hlt : A_lo' < A_hi
      · let w₁ : ℕ → ℝ := fun b ↦ if b % 4 = 1 then w_sel b else 0
        let w₃ : ℕ → ℝ := fun b ↦ if b % 4 = 1 then 0 else w_sel b
        have hw1_abs : ∀ b : ℕ, |w₁ b| ≤ (b.divisors.card : ℝ) ^ 2 := fun b ↦ by
          dsimp [w₁]; split_ifs
          · exact hw_sel_abs b
          · simp; positivity
        have hw3_abs : ∀ b : ℕ, |w₃ b| ≤ (b.divisors.card : ℝ) ^ 2 := fun b ↦ by
          dsimp [w₃]; split_ifs
          · simp; positivity
          · exact hw_sel_abs b
        have hpost_split :
            (∑ q₁ ∈ Q_post, ∑ b ∈ B_set, w_sel b *
              (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
                ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) =
            (∑ q₁ ∈ Finset.Ioc A_lo' A_hi, (1 / Real.log (q₁ : ℝ)) *
              (if q₁.Prime ∧ q₁ % 4 = 1 then Real.log (q₁ : ℝ) *
                ∑ b ∈ B_set, w₁ b *
                  (Int.fract (((X + 3 * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)
              else 0)) +
            (∑ q₁ ∈ Finset.Ioc A_lo' A_hi, (1 / Real.log (q₁ : ℝ)) *
              (if q₁.Prime ∧ q₁ % 4 = 1 then Real.log (q₁ : ℝ) *
                ∑ b ∈ B_set, w₃ b *
                  (Int.fract (((X + 1 * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)
              else 0)) := by
          have hQpost_eq : Q_post = (Finset.Ioc A_lo' A_hi).filter (fun q ↦ q.Prime ∧ q % 4 = 1) := by
            ext q; simp only [Q_post, Q_slice, Finset.mem_filter, Finset.mem_Ioc]; omega
          rw [hQpost_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
          by_cases hqP : q₁.Prime ∧ q₁ % 4 = 1
          · rw [if_pos hqP, if_pos hqP, if_pos hqP]
            have hlog_ne : Real.log (q₁ : ℝ) ≠ 0 :=
              (Real.log_pos (by exact_mod_cast hqP.1.one_lt)).ne'
            have hrew_b :
                (∑ b ∈ B_set, w_sel b *
                  (Int.fract (((X + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
                    ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) =
                (∑ b ∈ B_set, w₁ b *
                  (Int.fract (((X + 3 * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) +
                (∑ b ∈ B_set, w₃ b *
                  (Int.fract (((X + 1 * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              dsimp [w₁, w₃]; split_ifs <;> ring
            rw [hrew_b]
            field_simp [hlog_ne]; ring
          · rw [if_neg hqP, if_neg hqP, if_neg hqP]; ring
        have hAbel_piece : ∀ (w_j : ℕ → ℝ) (hw_j : ∀ b : ℕ, |w_j b| ≤ (b.divisors.card : ℝ) ^ 2)
            (c_j : ℕ) (hc_j : c_j ≤ 3),
            |∑ q₁ ∈ Finset.Ioc A_lo' A_hi, (1 / Real.log (q₁ : ℝ)) *
              (if q₁.Prime ∧ q₁ % 4 = 1 then Real.log (q₁ : ℝ) *
                ∑ b ∈ B_set, w_j b *
                  (Int.fract (((X + c_j * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)
              else 0)| ≤
            2 * C_saw * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
          intro w_j hw_j c_j hc_j
          have hAlo'_ge2 : 2 ≤ A_lo' + 1 := by omega
          have hS_bd : ∀ t ∈ Finset.Ioc A_lo' A_hi,
              |∑ q₁ ∈ Finset.Ioc A_lo' t,
                (if q₁.Prime ∧ q₁ % 4 = 1 then Real.log (q₁ : ℝ) *
                  ∑ b ∈ B_set, w_j b *
                    (Int.fract (((X + c_j * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)
                else 0)| ≤
              C_saw * (X : ℝ) ^ (24999 / 50000 : ℝ) := by
            intro t ht
            have ht_le : t ≤ A_hi := (Finset.mem_Ioc.mp ht).2
            have hswap_t :
                (∑ q₁ ∈ Finset.Ioc A_lo' t,
                  (if q₁.Prime ∧ q₁ % 4 = 1 then Real.log (q₁ : ℝ) *
                    ∑ b ∈ B_set, w_j b *
                      (Int.fract (((X + c_j * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)
                  else 0)) =
                ∑ b ∈ B_set, w_j b *
                  ∑ q₁ ∈ (Finset.Ioc A_lo' t).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
                    Real.log (q₁ : ℝ) *
                      (Int.fract (((X + c_j * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2) := by
              rw [← Finset.sum_filter (p := (fun q ↦ q.Prime ∧ q % 4 = 1))]
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
            rw [hswap_t]
            exact hT185_1 X (R ^ 2) A_lo' t hX1 hR2_le hX716 (hR2_prod t ht_le) w_j hw_j c_j hc_j
          have hf_nn : 0 ≤ 1 / Real.log (A_hi : ℝ) := by
            have : (2 : ℝ) ≤ (A_hi : ℝ) := by exact_mod_cast (by omega : 2 ≤ A_hi)
            exact div_nonneg zero_le_one (Real.log_nonneg (by linarith))
          have hf_anti : ∀ k ∈ Finset.Ico (A_lo' + 1) A_hi,
              1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) := by
            intro k hk
            have hk1 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
            have hlogk : 0 < Real.log (k : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < k))
            exact one_div_le_one_div_of_le hlogk
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by push_cast; linarith))
          have hAb := abs_sum_Ioc_antitone_mul_le_t185 hlt (fun k ↦ 1 / Real.log (k : ℝ))
            (fun q₁ ↦ if q₁.Prime ∧ q₁ % 4 = 1 then Real.log (q₁ : ℝ) *
              ∑ b ∈ B_set, w_j b *
                (Int.fract (((X + c_j * b * q₁ : ℕ) : ℝ) / ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)
            else 0) (by positivity) hf_nn hf_anti hS_bd
          have hf_le2 : 1 / Real.log ((A_lo' + 1 : ℕ) : ℝ) ≤ 2 := by
            have hlog2 : 1 / 2 ≤ Real.log 2 := by
              have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
              have hinv : Real.log (2 : ℝ) = -Real.log (1 / 2 : ℝ) := by
                rw [← Real.log_inv]; norm_num
              linarith only [h1, hinv]
            have hlog_ge : 1 / 2 ≤ Real.log ((A_lo' + 1 : ℕ) : ℝ) :=
              hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hAlo'_ge2))
            rw [div_le_iff₀ (by linarith only [hlog_ge])]
            linarith only [hlog_ge]
          exact hAb.trans (mul_le_mul_of_nonneg_right hf_le2 (by positivity))
        have hP1 := hAbel_piece w₁ hw1_abs 3 (by norm_num)
        have hP3 := hAbel_piece w₃ hw3_abs 1 (by norm_num)
        rw [hpost_split]
        exact (abs_add_le _ _).trans (by linarith only [hP1, hP3])
      · have hemp : Q_post = ∅ := by
          ext q; simp only [Q_post, Q_slice, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty,
            iff_false, not_and]; omega
        rw [hemp, Finset.sum_empty, abs_zero]
        positivity
    rw [hsplit_Q]
    exact (abs_add_le _ _).trans (by linarith only [hpre_bd, hpost_bd])
  have hsaw_U := hsaw_X U hp_le_U hU_le_2p
  have hsaw_p := hsaw_X p le_rfl (by omega)
  -- Convert `(U : ℝ)^{24999/50000} ≤ 2 * (p : ℝ)^{24999/50000}` and absorb into `(ε / 2) * H / log p`:
  have herr_tot :
      |∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
        (Int.fract (((U + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
          ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| +
      |∑ q₁ ∈ Q_slice, ∑ b ∈ B_set, w_sel b *
        (Int.fract (((p + (if b % 4 = 1 then 3 else 1) * b * q₁ : ℕ) : ℝ) /
          ((4 * b * q₁ : ℕ) : ℝ)) - 1 / 2)| ≤
      (ε / 2) * (H : ℝ) / Real.log (p : ℝ) := by
    have hU_rpow : (U : ℝ) ^ (24999 / 50000 : ℝ) ≤ 2 * (p : ℝ) ^ (24999 / 50000 : ℝ) := by
      have h1 : (U : ℝ) ^ (24999 / 50000 : ℝ) ≤ (2 * (p : ℝ)) ^ (24999 / 50000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hU_le_2p) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hp_pos.le] at h1
      have h2 : (2 : ℝ) ^ (24999 / 50000 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (24999 / 50000 : ℝ) ≤ 1)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp_pos.le _))
    have hsum_err :
        (4 * C_saw + 2 * C₀ ^ 2) * (U : ℝ) ^ (24999 / 50000 : ℝ) +
          (4 * C_saw + 2 * C₀ ^ 2) * (p : ℝ) ^ (24999 / 50000 : ℝ) ≤
        K_err * (p : ℝ) ^ (24999 / 50000 : ℝ) := by
      have h1 : (4 * C_saw + 2 * C₀ ^ 2) * (U : ℝ) ^ (24999 / 50000 : ℝ) ≤
          (4 * C_saw + 2 * C₀ ^ 2) * (2 * (p : ℝ) ^ (24999 / 50000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hU_rpow (by positivity)
      dsimp [K_err]
      have hnn : 0 ≤ (p : ℝ) ^ (24999 / 50000 : ℝ) := by positivity
      linarith only [h1, hnn]
    have hK_log : K_err * (p : ℝ) ^ (24999 / 50000 : ℝ) * Real.log (p : ℝ) ≤
        ε * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have hlog_le : Real.log (p : ℝ) ≤ 1000000 * (p : ℝ) ^ (1 / 1000000 : ℝ) := by
        have := one_add_log_le_rpow_1000000_t185 hp_gt1.le
        linarith only [this]
      have hgap : 1000000 * K_err ≤ ε * (p : ℝ) ^ (1 / 50000 - 1 / 1000000 : ℝ) := by
        have h1 : (2000 * K_err * 1000000 / ε) ^ (1 / (1 / 50000 - 1 / 1000000 : ℝ)) ≤ M_p := by
          have := le_max_right ((10 / r) ^ (1 / r))
            (((2000 * K_err * 1000000 / ε) ^ (1 / (1 / 50000 - 1 / 1000000 : ℝ))) + 100)
          linarith only [this, le_max_right (Real.exp (1 / r * (1 + δ_R) / δ_R + 10))
            (max ((10 / r) ^ (1 / r))
              (((2000 * K_err * 1000000 / ε) ^ (1 / (1 / 50000 - 1 / 1000000 : ℝ))) + 100)),
            le_max_right (max (N₂ : ℝ) (4 ^ 16 : ℝ))
              (max (Real.exp (1 / r * (1 + δ_R) / δ_R + 10))
                (max ((10 / r) ^ (1 / r))
                  (((2000 * K_err * 1000000 / ε) ^ (1 / (1 / 50000 - 1 / 1000000 : ℝ))) + 100)))]
        have h2 := h1.trans hp_ge_Mp
        have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : 0 ≤ (1 / 50000 - 1 / 1000000 : ℝ))
        rw [← Real.rpow_mul (by positivity)] at h3
        have h4 : (1 / (1 / 50000 - 1 / 1000000 : ℝ)) * (1 / 50000 - 1 / 1000000 : ℝ) = 1 := by norm_num
        rw [h4, Real.rpow_one] at h3
        have h5 : 2000 * K_err * 1000000 / ε ≤ (p : ℝ) ^ (1 / 50000 - 1 / 1000000 : ℝ) := h3
        have h6 := (div_le_iff₀ hε).mp h5
        nlinarith only [h6, hK_err_pos]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ K_err * (p : ℝ) ^ (24999 / 50000 : ℝ)))
        le_rfl
      have hre : K_err * (p : ℝ) ^ (24999 / 50000 : ℝ) * (1000000 * (p : ℝ) ^ (1 / 1000000 : ℝ)) =
          (1000000 * K_err) * (p : ℝ) ^ (24999 / 50000 + 1 / 1000000 : ℝ) := by
        rw [show K_err * (p : ℝ) ^ (24999 / 50000 : ℝ) * (1000000 * (p : ℝ) ^ (1 / 1000000 : ℝ)) =
            (1000000 * K_err) * ((p : ℝ) ^ (24999 / 50000 : ℝ) * (p : ℝ) ^ (1 / 1000000 : ℝ)) by ring,
          ← Real.rpow_add hp_pos]
      have hmul2 := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hp_pos.le (24999 / 50000 + 1 / 1000000 : ℝ))
      have hexp : ε * (p : ℝ) ^ (1 / 50000 - 1 / 1000000 : ℝ) * (p : ℝ) ^ (24999 / 50000 + 1 / 1000000 : ℝ) =
          ε * (p : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos]; norm_num
      exact hmul.trans (hre.le.trans (hmul2.trans_eq hexp))
    have hK_div : K_err * (p : ℝ) ^ (24999 / 50000 : ℝ) ≤ (ε / 2) * (H : ℝ) / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlogp_pos]
      have h1 : ε * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (ε / 2) * (H : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        nlinarith only [hH_ge_2sqrt, hε]
      exact hK_log.trans h1
    linarith only [hsaw_U, hsaw_p, hsum_err, hK_div]
  linarith only [hsum_q, hmain_bd, herr_tot]

/-! ### Part 5: `T185.4` & `T185.5` — Sub-`3 / 4` Semiprime Bound & Parameter-Free `Gateway 3Y''` -/

/-- **T185.4 (Explicit `< 3 / 4` Upper Bound on `(1, 1 mod 4)` Balanced Semiprimes)**:
For all sufficiently large `n`, the total number of `(1, 1 mod 4)` balanced semiprime pairs
`(q₁, q₂)` with `⌊p_n^{7/16}⌋ < q₁ ≤ ⌊√U_n⌋` and `max (q₁ - 1) (p_n / q₁) < q₂ ≤ U_n / q₁`
is at most `(3 / 4) * andricaSpan n / Real.log p_n`. -/
theorem exists_one_mod_four_balanced_semiprime_card_le_three_quarters :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ((((Finset.Ioc (Nat.floor ((nthPrime n : ℝ) ^ (7 / 16 : ℝ)))
            (Nat.sqrt (counterexampleUpper n))).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1)).sigma
        (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (nthPrime n / q₁))
            (counterexampleUpper n / q₁)).filter
          (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℝ) ≤
        (3 / 4 : ℝ) * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) := by
  let u : ℕ → ℝ := fun j ↦ 7 / 16 + (j : ℝ) / 192
  let r : ℕ → ℝ := fun j ↦ (64 / 113 - u (j + 1)) / 2 - 1 / 2400
  have hslice_cond : ∀ j : Fin 12,
      7 / 16 ≤ u j ∧ u j < u (j + 1) ∧ u (j + 1) ≤ 1 / 2 ∧
      0 < r j ∧ 2 * r j ≤ 15 / 113 ∧ u (j + 1) + 2 * r j ≤ 64 / 113 := by
    intro j
    fin_cases j <;> dsimp [u, r] <;> norm_num
  have hex_slice : ∀ j : Fin 12, ∃ N_j : ℕ, ∀ n : ℕ, N_j ≤ n →
      (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((nthPrime n : ℝ) ^ u j))
          (Nat.floor ((nthPrime n : ℝ) ^ u (j + 1)))).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
        (((Finset.Ioc (nthPrime n / q₁) (counterexampleUpper n / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) ≤
      ((129 / 512 : ℝ) * ((u (j + 1) - u j) / (u j * r j)) + (1 / 2000 : ℝ)) *
        (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) := by
    intro j
    rcases hslice_cond j with ⟨h1, h2, h3, h4, h5, h6⟩
    exact exists_one_mod_four_semiprime_slice_card_le h1 h2 h3 h4 h5 h6 (by norm_num)
  choose N_j hN_j using hex_slice
  obtain ⟨C_col, hC_col_pos, N_col, hT141⟩ := exists_polylog_collar_semiprime_card_le 2
  set N_slices : ℕ := Finset.univ.sup N_j
  set N_collar : ℕ := max N_col (Nat.ceil (Real.exp ((2000 * C_col) ^ 2 + 10)) + 16)
  refine ⟨max N_slices N_collar, fun n hn ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hn_slices : N_slices ≤ n := (le_max_left _ _).trans hn
  have hn_col : N_col ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hp_ge_n : n ≤ p := by have : n + 2 ≤ p := Nat.add_two_le_nth_prime n; omega
  have hp_exp : Real.exp ((2000 * C_col) ^ 2 + 10) ≤ (p : ℝ) := by
    have h1 : Real.exp ((2000 * C_col) ^ 2 + 10) ≤ (N_collar : ℝ) := by
      have h2 := Nat.le_ceil (Real.exp ((2000 * C_col) ^ 2 + 10))
      have h3 : Nat.ceil (Real.exp ((2000 * C_col) ^ 2 + 10)) + 16 ≤ N_collar := le_max_right _ _
      exact h2.trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp ((2000 * C_col) ^ 2 + 10)) ≤ N_collar))
    have h2 : N_collar ≤ p := ((le_max_right N_slices N_collar).trans hn).trans hp_ge_n
    exact h1.trans (by exact_mod_cast h2)
  have hp_ge_16 : 16 ≤ p := by
    have h1 : 16 ≤ N_collar := le_trans (by omega) (le_max_right _ _)
    have h2 : N_collar ≤ p := ((le_max_right N_slices N_collar).trans hn).trans hp_ge_n
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_ge10 : (2000 * C_col) ^ 2 + 10 ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hp_exp
    rwa [Real.log_exp] at h1
  have hlogp_pos : 0 < Real.log (p : ℝ) := by positivity
  have hL_le_half : polylogBalancedCutoff 2 n ≤ Nat.floor ((p : ℝ) ^ (1 / 2 : ℝ)) := by
    apply Nat.floor_mono
    have hU_le : (U : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
      dsimp [U]; unfold counterexampleUpper
      exact Nat.floor_le (by positivity)
    have hsqrt_U : (Nat.sqrt U : ℝ) ≤ Real.sqrt (p : ℝ) + 1 := by
      have h1 : (Nat.sqrt U : ℝ) ≤ Real.sqrt (U : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        exact_mod_cast Nat.sqrt_le U
      have h2 : Real.sqrt (U : ℝ) ≤ Real.sqrt ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt hU_le
      rw [Real.sqrt_sq (by positivity)] at h2
      exact h1.trans h2
    have hlogp_ge2 : 2 ≤ Real.log (p : ℝ) := by linarith only [hlogp_ge10, sq_nonneg (2000 * C_col)]
    have hlog2_ge4 : 4 ≤ (Real.log (p : ℝ)) ^ 2 := by nlinarith only [hlogp_ge2]
    have hdiv_le4 : (Nat.sqrt U : ℝ) / (Real.log (p : ℝ)) ^ 2 ≤ (Real.sqrt (p : ℝ) + 1) / 4 :=
      (div_le_div_of_nonneg_right hsqrt_U (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_ge4)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
    have hquart : (Real.sqrt (p : ℝ) + 1) / 4 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      linarith only [hsqrt_ge1]
    exact hdiv_le4.trans hquart
  -- Split the balanced semiprime set at `⌊p^{1/2}⌋₊`, then split `[⌊p^{7/16}⌋₊, ⌊p^{1/2}⌋₊]` into 12 slices:
  let f_pair : ℕ → ℕ := fun q₁ ↦
    ((Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card
  have hcard_eq :
      ((((Finset.Ioc (Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))) (Nat.sqrt U)).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1)).sigma
        (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter
          (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℝ) =
      ∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))) (Nat.sqrt U)).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1), (f_pair q₁ : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  have hIoc_split :
      (Finset.Ioc (Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))) (Nat.sqrt U)).filter
        (fun q ↦ q.Prime ∧ q % 4 = 1) ⊆
      ((Finset.univ : Finset (Fin 12)).biUnion (fun j ↦
        (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j)) (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1))) ∪
      (Finset.Ioc (Nat.floor ((p : ℝ) ^ (1 / 2 : ℝ))) (Nat.sqrt U)).filter
        (fun q ↦ q.Prime ∧ q % 4 = 1) := by
    intro q hq
    have hq_f := Finset.mem_filter.mp hq
    have hq_ioc := Finset.mem_Ioc.mp hq_f.1
    rw [Finset.mem_union]
    by_cases hq_le : q ≤ Nat.floor ((p : ℝ) ^ (1 / 2 : ℝ))
    · left
      have hcov : ∀ k : ℕ, k ≤ 12 →
          ∀ x : ℕ, Nat.floor ((p : ℝ) ^ u 0) < x → x ≤ Nat.floor ((p : ℝ) ^ u k) →
            ∃ j < k, Nat.floor ((p : ℝ) ^ u j) < x ∧ x ≤ Nat.floor ((p : ℝ) ^ u (j + 1)) := by
        intro k _ x hx0 hxk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hx_k : x ≤ Nat.floor ((p : ℝ) ^ u k)
          · obtain ⟨j, hjk, hj1, hj2⟩ := ih (by omega) hx_k
            exact ⟨j, by omega, hj1, hj2⟩
          · exact ⟨k, Nat.lt_succ_self k, by omega, hxk⟩
      have hu0 : u 0 = 7 / 16 := by dsimp [u]; norm_num
      have hu12 : u 12 = 1 / 2 := by dsimp [u]; norm_num
      obtain ⟨j, hj12, hj1, hj2⟩ := hcov 12 le_rfl q (hu0 ▸ hq_ioc.1) (hu12 ▸ hq_le)
      exact Finset.mem_biUnion.mpr ⟨⟨j, hj12⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj1, hj2⟩, hq_f.2⟩⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hq_ioc.2⟩, hq_f.2⟩
  have hsum_split :
      (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))) (Nat.sqrt U)).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1), (f_pair q₁ : ℝ)) ≤
      (∑ j : Fin 12, ∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j))
          (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
        (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) +
      ((((Finset.Ioc (polylogBalancedCutoff 2 n) (Nat.sqrt U)).filter Nat.Prime).sigma
        (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime)).card : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hIoc_split (fun _ _ _ ↦ Nat.cast_nonneg _)
    have h2 :
        (∑ q₁ ∈ ((Finset.univ : Finset (Fin 12)).biUnion (fun j ↦
          (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j)) (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1))) ∪
          (Finset.Ioc (Nat.floor ((p : ℝ) ^ (1 / 2 : ℝ))) (Nat.sqrt U)).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1), (f_pair q₁ : ℝ)) ≤
        (∑ q₁ ∈ (Finset.univ : Finset (Fin 12)).biUnion (fun j ↦
          (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j)) (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1)), (f_pair q₁ : ℝ)) +
        (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ (1 / 2 : ℝ))) (Nat.sqrt U)).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1), (f_pair q₁ : ℝ)) :=
      Finset.sum_union_le_add_sum (fun _ _ ↦ Nat.cast_nonneg _)
    have h3 :
        (∑ q₁ ∈ (Finset.univ : Finset (Fin 12)).biUnion (fun j ↦
          (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j)) (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1)), (f_pair q₁ : ℝ)) ≤
        ∑ j : Fin 12, ∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j))
            (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
          (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ) := by
      refine (Finset.sum_biUnion_le (fun _ _ ↦ Nat.cast_nonneg _)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine Finset.sum_le_sum fun q₁ _ ↦ ?_
      dsimp [f_pair]
      exact_mod_cast Finset.card_le_card (fun q₂ hq₂ ↦ by
        have h := Finset.mem_filter.mp hq₂
        have hI := Finset.mem_Ioc.mp h.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_right _ _) hI.1, hI.2⟩, h.2⟩)
    have h4 :
        (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ (1 / 2 : ℝ))) (Nat.sqrt U)).filter
          (fun q ↦ q.Prime ∧ q % 4 = 1), (f_pair q₁ : ℝ)) ≤
        ((((Finset.Ioc (polylogBalancedCutoff 2 n) (Nat.sqrt U)).filter Nat.Prime).sigma
          (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime)).card : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      have hsub1 : (Finset.Ioc (Nat.floor ((p : ℝ) ^ (1 / 2 : ℝ))) (Nat.sqrt U)).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1) ⊆
          (Finset.Ioc (polylogBalancedCutoff 2 n) (Nat.sqrt U)).filter Nat.Prime := by
        intro q₁ hq₁
        have h := Finset.mem_filter.mp hq₁
        have hI := Finset.mem_Ioc.mp h.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hL_le_half hI.1, hI.2⟩, h.2.1⟩
      refine (Finset.sum_le_sum fun q₁ _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ ↦ Nat.cast_nonneg _))
      dsimp [f_pair]
      exact_mod_cast Finset.card_le_card (fun q₂ hq₂ ↦ by
        have h := Finset.mem_filter.mp hq₂
        exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩)
    linarith only [h1, h2, h3, h4]
  have hslices_bd :
      (∑ j : Fin 12, ∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j))
          (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
        (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) ≤
      (749 / 1000 : ℝ) * (H : ℝ) / Real.log (p : ℝ) := by
    have hper : ∀ j ∈ (Finset.univ : Finset (Fin 12)),
        (∑ q₁ ∈ (Finset.Ioc (Nat.floor ((p : ℝ) ^ u j))
            (Nat.floor ((p : ℝ) ^ u (j + 1)))).filter (fun q ↦ q.Prime ∧ q % 4 = 1),
          (((Finset.Ioc (p / q₁) (U / q₁)).filter (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1)).card : ℝ)) ≤
        ((129 / 512 : ℝ) * ((u (j + 1) - u j) / (u j * r j)) + (1 / 2000 : ℝ)) *
          (H : ℝ) / Real.log (p : ℝ) := fun j _ ↦
      hN_j j n ((Finset.le_sup (Finset.mem_univ j)).trans hn_slices)
    have hsum_j := Finset.sum_le_sum hper
    have hfactor :
        (∑ j : Fin 12, ((129 / 512 : ℝ) * ((u (j + 1) - u j) / (u j * r j)) + (1 / 2000 : ℝ)) *
          (H : ℝ) / Real.log (p : ℝ)) =
        ((∑ j : Fin 12, (129 / 512 : ℝ) * ((u (j + 1) - u j) / (u j * r j))) + 6 / 1000) *
          (H : ℝ) / Real.log (p : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib]
      congr 2; simp; norm_num
    have hnum_12 : ∑ j : Fin 12, (129 / 512 : ℝ) * ((u (j + 1) - u j) / (u j * r j)) ≤
        743 / 1000 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, u, r]
      norm_num
    rw [hfactor] at hsum_j
    have hle_749 : ((∑ j : Fin 12, (129 / 512 : ℝ) * ((u (j + 1) - u j) / (u j * r j))) + 6 / 1000) *
          (H : ℝ) / Real.log (p : ℝ) ≤
        (749 / 1000 : ℝ) * (H : ℝ) / Real.log (p : ℝ) := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hnum_12]) (Nat.cast_nonneg _)) hlogp_pos.le
    exact hsum_j.trans hle_749
  have hcol_bd :
      ((((Finset.Ioc (polylogBalancedCutoff 2 n) (Nat.sqrt U)).filter Nat.Prime).sigma
        (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter Nat.Prime)).card : ℝ) ≤
      (1 / 1000 : ℝ) * (H : ℝ) / Real.log (p : ℝ) := by
    have h1 := hT141 n hn_col
    have hloglog : Real.log (Real.log (p : ℝ)) ≤ 2 * Real.sqrt (Real.log (p : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (Real.log (p : ℝ)) := Real.sqrt_pos.mpr hlogp_pos
      have h1' : Real.log (Real.sqrt (Real.log (p : ℝ))) ≤ Real.sqrt (Real.log (p : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      have h2' : Real.log (Real.log (p : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (p : ℝ))) := by
        rw [← Real.log_pow, Real.sq_sqrt hlogp_pos.le]
      linarith only [h1', h2']
    have hsqrt_ge : 2000 * C_col ≤ Real.sqrt (Real.log (p : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith only [hlogp_ge10]
    have hratio : C_col * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) ≤ 1 / 1000 := by
      rw [div_le_iff₀ hlogp_pos]
      have h1' : C_col * Real.log (Real.log (p : ℝ)) ≤
          C_col * (2 * Real.sqrt (Real.log (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hloglog hC_col_pos.le
      have h2' : 2000 * C_col * Real.sqrt (Real.log (p : ℝ)) ≤ (Real.sqrt (Real.log (p : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hlogp_pos.le] at h2'
      linarith only [h1', h2']
    have hmul := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg H)
    have hdiv := div_le_div_of_nonneg_right hmul hlogp_pos.le
    have hre1 : C_col * (H : ℝ) * Real.log (Real.log (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 =
        (C_col * Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ)) * (H : ℝ) / Real.log (p : ℝ) := by
      field_simp [hlogp_pos.ne']; ring
    rw [← hre1] at hdiv
    exact h1.trans hdiv
  rw [hcard_eq]
  linarith only [hsum_split, hslices_bd, hcol_bd]

/-- **T185.5 (Parameter-Free `3 / 4` Semiprime Endgame Gateway `3Y''`)**:
Any unconditional lower bound exceeding `(3 / 4) * andricaSpan n / Real.log p_n` on the `1 (mod 4)`
interval sifted only by `3 (mod 4)` primes up to `⌊√U_n⌋` after `⌊p_n^{7/16}⌋`-roughness
unconditionally implies `∀ᶠ n in Filter.atTop, AndricaAt n`. -/
theorem exists_one_mod_four_sifted_three_quarters_gateway
    (hlower : ∀ᶠ n in Filter.atTop,
      (3 / 4 : ℝ) * (andricaSpan n : ℝ) / Real.log (nthPrime n : ℝ) <
        ((((counterexampleInterval n).erase ((Nat.sqrt (nthPrime n) + 1) ^ 2)).filter
          (fun m ↦ m % 4 = 1 ∧
            Nat.floor ((nthPrime n : ℝ) ^ (7 / 16 : ℝ)) + 1 ≤ m.minFac ∧
            ∀ q ∈ (Finset.Icc (Nat.floor ((nthPrime n : ℝ) ^ (7 / 16 : ℝ)) + 1)
                (Nat.sqrt (counterexampleUpper n))).filter Nat.Prime,
              q % 4 = 3 → ¬ q ∣ m)).card : ℝ)) :
    ∀ᶠ n in Filter.atTop, AndricaAt n := by
  obtain ⟨N₀, hsemi⟩ := exists_one_mod_four_balanced_semiprime_card_le_three_quarters
  have hlarge : ∀ᶠ n in Filter.atTop,
      N₀ ≤ n ∧ (4 : ℝ) ^ (16 : ℝ) ≤ (nthPrime n : ℝ) := by
    refine Filter.Eventually.and (Filter.eventually_ge_atTop N₀) ?_
    refine (Filter.eventually_ge_atTop (4 ^ 16)).mono fun n hn ↦ ?_
    have hp_ge_n : n ≤ nthPrime n := by have : n + 2 ≤ nthPrime n := Nat.add_two_le_nth_prime n; omega
    exact_mod_cast hn.trans hp_ge_n
  filter_upwards [hlower, hlarge] with n hn_low ⟨hn_N₀, hp_ge_4_16⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set d : ℕ := Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ)) + 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp_ge_4_16, show (0 : ℝ) < 4 ^ 16 by norm_num]
  have hd3 : 3 ≤ d := by
    have h1 : (4 : ℝ) ^ (7 : ℝ) ≤ (p : ℝ) ^ (7 / 16 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hp_ge_4_16 (by norm_num : 0 ≤ (7 / 16 : ℝ))
      rw [← Real.rpow_mul (by norm_num)] at this
      simpa using this
    have h2 : (4 : ℝ) ≤ (p : ℝ) ^ (7 / 16 : ℝ) :=
      (by norm_num : (4 : ℝ) ≤ (4 : ℝ) ^ (7 : ℝ)).trans h1
    have h3 : (2 : ℝ) ≤ (Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ)) : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (7 / 16 : ℝ))
      linarith only [h2, this]
    have h4 : 2 ≤ Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ)) := by exact_mod_cast h3
    omega
  have hcube : U < d ^ 3 := by
    have hp16 : 16 ≤ p := by
      have : (16 : ℝ) ≤ (4 : ℝ) ^ (16 : ℝ) := by norm_num
      exact_mod_cast this.trans hp_ge_4_16
    have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
      have hU_eq : U = p + andricaSpan n := by
        dsimp [U]; rw [counterexampleUpper_eq]; unfold andricaSpan; omega
      have hsp := andricaSpan_le_nthPrime (by omega)
      exact_mod_cast (by omega : U ≤ 2 * p)
    have hp_rpow : (p : ℝ) ^ (7 / 16 : ℝ) < (d : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (7 / 16 : ℝ))
      dsimp [d]; push_cast; linarith only [this]
    have hpow3 : (p : ℝ) ^ (21 / 16 : ℝ) < (d : ℝ) ^ 3 := by
      have h1 := pow_lt_pow_left₀ hp_rpow (Real.rpow_nonneg hp_pos.le _) (by norm_num : 3 ≠ 0)
      have h2 : ((p : ℝ) ^ (7 / 16 : ℝ)) ^ 3 = (p : ℝ) ^ (21 / 16 : ℝ) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (7 / 16 : ℝ)), ← Real.rpow_mul hp_pos.le]; norm_num
      rwa [h2] at h1
    have h2_lt : 2 * (p : ℝ) ≤ (p : ℝ) ^ (21 / 16 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (p : ℝ) ^ (5 / 16 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hp_ge_4_16 (by norm_num : 0 ≤ (5 / 16 : ℝ))
        rw [← Real.rpow_mul (by norm_num)] at this
        have h32 : (2 : ℝ) ≤ (4 : ℝ) ^ (5 : ℝ) := by norm_num
        exact h32.trans (by simpa using this)
      have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le
      have h3 : (p : ℝ) ^ (5 / 16 : ℝ) * (p : ℝ) = (p : ℝ) ^ (21 / 16 : ℝ) := by
        rw [← Real.rpow_add_one hp_pos.ne']; norm_num
      exact h2.trans_eq h3
    exact_mod_cast (hU_le_2p.trans (h2_lt.trans_lt hpow3))
  have hsemi_n := hsemi n hn_N₀
  have hcard_lt :
      (((Finset.Icc d (Nat.sqrt U)).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
        (fun q₁ ↦ (Finset.Ioc (max q₁ (p / q₁)) (U / q₁)).filter
          (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card <
      ((counterexampleInterval n).filter (fun m ↦
        m % 4 = 1 ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt p + 1) ^ 2 ∧
          ∀ q ∈ Finset.Icc d (Nat.sqrt U), q.Prime → q % 4 = 3 → ¬(q ∣ m))).card := by
    have hsub_pairs :
        (((Finset.Icc d (Nat.sqrt U)).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max q₁ (p / q₁)) (U / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card ≤
        (((Finset.Ioc (Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))) (Nat.sqrt U)).filter
            (fun q ↦ q.Prime ∧ q % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max (q₁ - 1) (p / q₁)) (U / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card := by
      rw [Finset.card_sigma, Finset.card_sigma]
      have hIcc_eq : Finset.Icc d (Nat.sqrt U) =
          Finset.Ioc (Nat.floor ((p : ℝ) ^ (7 / 16 : ℝ))) (Nat.sqrt U) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc, d]; omega
      rw [hIcc_eq]
      refine Finset.sum_le_sum fun q₁ _ ↦ Finset.card_le_card fun q₂ hq₂ ↦ ?_
      have h := Finset.mem_filter.mp hq₂
      have hI := Finset.mem_Ioc.mp h.1
      have hmax : max (q₁ - 1) (p / q₁) ≤ max q₁ (p / q₁) :=
        max_le_max_right _ (Nat.sub_le q₁ 1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hmax hI.1, hI.2⟩, h.2⟩
    have hsift_eq :
        ((counterexampleInterval n).filter (fun m ↦
          m % 4 = 1 ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt p + 1) ^ 2 ∧
            ∀ q ∈ Finset.Icc d (Nat.sqrt U), q.Prime → q % 4 = 3 → ¬(q ∣ m))) =
        (((counterexampleInterval n).erase ((Nat.sqrt p + 1) ^ 2)).filter
          (fun m ↦ m % 4 = 1 ∧ d ≤ m.minFac ∧
            ∀ q ∈ (Finset.Icc d (Nat.sqrt U)).filter Nat.Prime, q % 4 = 3 → ¬ q ∣ m)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hsift_eq]
    have hlt_R :
        ((((Finset.Icc d (Nat.sqrt U)).filter (fun q₁ ↦ q₁.Prime ∧ q₁ % 4 = 1)).sigma
          (fun q₁ ↦ (Finset.Ioc (max q₁ (p / q₁)) (U / q₁)).filter
            (fun q₂ ↦ q₂.Prime ∧ q₂ % 4 = 1))).card : ℝ) <
        ((((counterexampleInterval n).erase ((Nat.sqrt p + 1) ^ 2)).filter
          (fun m ↦ m % 4 = 1 ∧ d ≤ m.minFac ∧
            ∀ q ∈ (Finset.Icc d (Nat.sqrt U)).filter Nat.Prime, q % 4 = 3 → ¬ q ∣ m)).card : ℝ) :=
      lt_of_le_of_lt ((by exact_mod_cast hsub_pairs).trans hsemi_n) hn_low
    exact_mod_cast hlt_R
  exact andricaAt_of_one_mod_four_sifted_card_gt_semiprimes hd3 hcube hcard_lt

end Andrica




