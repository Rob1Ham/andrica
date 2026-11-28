import Andrica.BilinearSawtoothAndDispersedWrapper
import Andrica.SmoothTypeISubThreeQuarters
import Andrica.OptimalSeventeenThirtiethsWeylGateway

/-!
# Task `A2_04b2` — Unconditional Level `D = X^{0.585}` Bilinear, Smooth Type-I & Cross-Interval Remainder Engine

Isolated Neon proof task (`Andrica/Tasks/A2_04b2_LevelPointFiveEightFiveEngine.lean`).
Analytic engine for Track A2 `P₂` (`A2_04` at Gate 0 verified Option A parameters `α = 117/200 = 0.585`,
`M_cut = 0.375`, `R_max = 0.214`, `D_max = 0.586`, `Q* = X^{0.1813}`, `J = X^{0.092}`).

Establishes three clean, self-contained remainder bounds on `Finset.Ioc X (X + ⌊2 * Real.sqrt X⌋₊ + 1)`:
1. `exists_bilinear_discrepancy_level_point585` (`A2_04b2.1` — General Bilinear Engine):
   For any dyadic box `M₁ ≤ M₂ ≤ 2 * M₁`, `1 ≤ R`, `M₂ ≤ X^{375/1000}`, `R ≤ X^{214/1000}`,
   `M₁ * R ≤ X^{586/1000}`, arbitrary `K₁ K₂ : ℕ`, and weights `|α m| ≤ C_a * X^{1/1000}`,
   `|β r| ≤ C_b * X^{1/1000}`:
   `|∑_{m ∈ [M₁, M₂)} ∑_{r ∈ [R, 2R), K₁ < m*r ≤ K₂} α m * β r * (|Ioc X (X+H) ∩ (mr)ℕ| - H / (mr))| ≤ C * C_a * C_b * X^{498/1000}`.
   *(Proof: trivial `|card - H/(mr)| ≤ 1` when `M₁ * R < X^{48/100}`; otherwise `M₁ ≥ X^{0.266} ≥ 5`,
   apply `abs_bilinear_interval_discrepancy_le_trig_sum` (`A2_04b1.1`) at `J = ⌊X^{92/1000}⌋₊` and
   `sum_inv_h_norm_dispersed_typeII_le` (`A2_04b1.3`) at `Q_star = ⌊X^{1813/10000}⌋₊` — every term
   has exponent `≤ 0.49534 + 0.002 = 0.49734 < 0.498`!)*
2. `exists_smooth_high_typeI_discrepancy_level_point585` (`A2_04b2.2` — Smooth High-`b` Type-I Engine):
   For Vaughan Type `I₁`/`I₂` terms with `b > X^{372/1000}` (`n = a * d ≤ X^{215/1000}`,
   `B₁ ≤ B₂ ≤ 2 * B₁`, `X^{372/1000} ≤ B₁`, `B₂ ≤ X^{430/1000}`, `n * B₁ ≤ X^{586/1000}`):
   for both `w(b) = 1` (Type `I₂`) and `w(b) = Real.log b` (Type `I₁`, via 1-step Abel summation!),
   `|∑_{b ∈ [B₁, B₂)} w b * (|Ioc X (X+H) ∩ (n b)ℕ| - H / (n b))| ≤ C * (Real.log X) * (B₁ / X^{92/1000} + X^{47/100} / (n : ℝ))` —
   actually even simpler: summed directly over `n ∈ S_n` (`∀ n ∈ S_n, 1 ≤ n ∧ n ≤ X^{215/1000} ∧ n * B₁ ≤ X^{586/1000}`)
   with `|c n| ≤ C_c * X^{1/1000}`, the total discrepancy is `≤ C * C_c * X^{498/1000}`!
   *(Proof: `T92.2` at `J = ⌊X^{92/1000}⌋₊` + `T102.2` `norm_sum_e_div_dyadic_all_pos_le` on `[B₁, B₂)`
   at `y = h * (X + H) / n` and `y = h * X / n`, plus summation by parts for `Real.log b`!)*
3. `exists_cross_interval_bilinear_discrepancy_level_point585` (`A2_04b2.3` — 4-Variable Cross-Coupled Engine):
   Decouples `P < a * b ≤ P'` (`1 ≤ P < P' ≤ 2 * P`, `P / 2 ≤ A₁ * B₁`, `A₂ * B₂ ≤ 2 * P'`) inside
   `∑_{a ∈ [A₁, A₂)} ∑_{b ∈ [B₁, B₂), P < a*b ≤ P'} ∑_{d₁ ∈ [D₁, 2D₁)} ∑_{d₂ ∈ [D₂, 2D₂)}`
   (whenever `B₂ * (2 * D₁) ≤ X^{375/1000}`, `A₂ * (2 * D₂) ≤ X^{214/1000}`,
   `A₁ * B₁ * D₁ * D₂ ≤ X^{586/1000}`, and all 4 factor weights are bounded by `C_w * X^{1/4000}`):
   replaces `1_{(P, P']}(a * b)` by `sepLogIntervalApprox N P P' a b` (`N = ⌊X^{12/100}⌋₊`) via
   `truncSawtooth_and_sepLogIntervalApprox_bounds` (`A2_04b1.2`), bounds the `O(D log X / N) = O(X^{0.466} log X)`
   boundary error, groups `m = b * d₁` and `r = a * d₂` using `card_divisors_le_const_mul_rpow_of_pos`
   (`T180.1` at `ε = 1/4000`), and calls `A2_04b2.1` for each harmonic `k ∈ Icc 1 N` to get
   total discrepancy `≤ C * C_w ^ 4 * X^{4985/10000}`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset

private lemma sqrt_add_le_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : Real.sqrt a * Real.sqrt b ≥ 0 := by positivity
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma div_le_div_nonneg {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    a / d ≤ b / c :=
  (div_le_div_iff₀ (lt_of_lt_of_le hc hcd) hc).mpr (mul_le_mul hab hcd hc.le (ha.trans hab))

private lemma log_le_inv_mul_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ (1 / ε) * x ^ ε := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)
  rw [Real.log_rpow hx0] at h1
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hε).mpr (by linarith)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  linarith

private lemma abs_card_Ioc_dvd_sub_le (X H d : ℕ) (hd : 1 ≤ d) :
    |(((Finset.Ioc X (X + H)).filter (fun n ↦ d ∣ n)).card : ℝ) -
        (H : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hbij :
      ((Finset.Ioc X (X + H)).filter (fun n ↦ d ∣ n)).card =
        (Finset.Ioc (X / d) ((X + H) / d)).card := by
    refine Finset.card_bij (fun n _ ↦ n / d) ?_ ?_ ?_
    · intro n hn
      have hn_f := Finset.mem_filter.mp hn
      have hn_i := Finset.mem_Ioc.mp hn_f.1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn_f.2
      have hlt : X / d < n / d := by
        by_contra hle
        have h1 : n ≤ d * (X / d) := by
          calc
            n = d * (n / d) := hmul.symm
            _ ≤ d * (X / d) := Nat.mul_le_mul_left d (Nat.le_of_not_lt hle)
        have h2 := h1.trans (Nat.mul_div_le X d)
        omega
      exact Finset.mem_Ioc.mpr ⟨hlt, Nat.div_le_div_right hn_i.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : d ∣ n₁ := (Finset.mem_filter.mp hn₁).2
      have h2 : d ∣ n₂ := (Finset.mem_filter.mp hn₂).2
      calc
        n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' h1).symm
        _ = d * (n₂ / d) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' h2
    · intro k hk
      have hk_i := Finset.mem_Ioc.mp hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k hd_pos⟩
      · by_contra hle
        have hk_le : k ≤ X / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
        omega
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hk_i.2
  rw [hbij, Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right X H))]
  have hbound : ∀ M : ℕ, (M : ℝ) / (d : ℝ) - 1 < ((M / d : ℕ) : ℝ) ∧
      ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    intro M
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_real]
      have hlt : M < d * (M / d + 1) := by
        have := Nat.lt_div_mul_add (a := M) hd_pos
        linarith [mul_comm d (M / d + 1)]
      have hlt' : (M : ℝ) < (d : ℝ) * (((M / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      linarith
    · rw [le_div_iff₀ hd_real]
      have hle : (M / d) * d ≤ M := Nat.div_mul_le_self M d
      exact_mod_cast hle
  have h1 := hbound X
  have h2 := hbound (X + H)
  have hadd : ((X + H : ℕ) : ℝ) / (d : ℝ) = (X : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) := by
    push_cast
    ring
  rw [hadd] at h2
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hdiv : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hdiv
      have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

private lemma sum_inv_sq_Icc_le (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ∑ h ∈ Finset.Icc 1 n, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hk_pos.ne']
          ring
        rw [hdiff]
        refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hk_pos hk1_pos) ?_
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle hk1_pos.le
      linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith [hbound N hN, show (0 : ℝ) < 1 / (N : ℝ) by positivity]

private lemma sum_inv_sqrt_Icc_le (K : ℕ) :
    ∑ h ∈ Finset.Icc 1 K, (1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
    set a : ℝ := Real.sqrt (K : ℝ)
    set b : ℝ := Real.sqrt ((K + 1 : ℕ) : ℝ)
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

private lemma rpow_one_eleventh_ge_two {X : ℕ} (hX : 10000 ≤ X) :
    (2 : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ) := by
  have hX_ge : (2048 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2048 ≤ X)
  have h2_eq : (2 : ℝ) = (2048 : ℝ) ^ (1 / 11 : ℝ) := by
    rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h1 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 11 : ℝ) := by
    rw [h2_eq]
    exact Real.rpow_le_rpow (by norm_num) hX_ge (by norm_num)
  have h2 : (X : ℝ) ^ (1 / 11 : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  exact h1.trans h2

private lemma two_mul_sqrt_add_one_le {X : ℕ} (hX : 10000 ≤ X) :
    ((⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hsqrt_ge : (100 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 10000 ≤ X))
  have hfl : (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) :=
    Nat.floor_le (by positivity)
  have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_nn
  push_cast
  nlinarith

private lemma rpow_266_ge_five {X : ℕ} (hX : 10000 ≤ X) :
    (5 : ℝ) ≤ (X : ℝ) ^ (266 / 1000 : ℝ) := by
  have hX_ge : (625 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 625 ≤ X)
  have h5_eq : (5 : ℝ) = (625 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h1 : (5 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    rw [h5_eq]
    exact Real.rpow_le_rpow (by norm_num) hX_ge (by norm_num)
  have h2 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (266 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  exact h1.trans h2

private lemma nat_log_two_J_bound {X J : ℕ} (hX : 10000 ≤ X) (hJ1 : 1 ≤ J)
    (hJ_le : (J : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ)) :
    ((Nat.log 2 (2 * J) + 1 : ℕ) : ℝ) ≤ 60000 * (X : ℝ) ^ (1 / 10000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_ge10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have h2_pow : (2 : ℝ) ^ Nat.log 2 (2 * J) ≤ (2 * J : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * J ≠ 0)
  have hlog_pow : (Nat.log 2 (2 * J) : ℝ) * Real.log 2 ≤ Real.log (2 * (X : ℝ)) := by
    rw [← Real.log_pow]
    refine (Real.log_le_log (by positivity) h2_pow).trans (Real.log_le_log (by positivity) ?_)
    have : (J : ℝ) ≤ (X : ℝ) := hJ_le.trans (by
      calc (X : ℝ) ^ (92 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    linarith
  have hlog2X_ge1 : 1 ≤ Real.log (2 * (X : ℝ)) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 2 * (X : ℝ) := by linarith
    have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [half_le_log_two]
  have hnat_log : (Nat.log 2 (2 * J) : ℝ) ≤ 2 * Real.log (2 * (X : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (Nat.log 2 (2 * J)))]
  have hrpow_log := log_le_inv_mul_rpow (x := 2 * (X : ℝ)) (ε := 1 / 10000)
    (by linarith) (by norm_num)
  have h2X_rpow : (2 * (X : ℝ)) ^ (1 / 10000 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 10000 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hX_pos.le]
    have h21 : (2 : ℝ) ^ (1 / 10000 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h21 (by positivity)
  push_cast
  linarith

private lemma one_add_log_2R_bound {X R : ℕ} (hX : 10000 ≤ X) (hR : 1 ≤ R)
    (hR_X : (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ)) :
    1 + Real.log (2 * (R : ℝ)) ≤ 40000 * (X : ℝ) ^ (1 / 10000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_ge10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have h2R_le : 2 * (R : ℝ) ≤ 2 * (X : ℝ) := by
    have hR1 : (R : ℝ) ≤ (X : ℝ) := hR_X.trans (by
      calc (X : ℝ) ^ (214 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    linarith
  have hlog1 : Real.log (2 * (R : ℝ)) ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_le_log (by positivity) h2R_le
  have hlog2X_ge1 : 1 ≤ Real.log (2 * (X : ℝ)) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 2 * (X : ℝ) := by linarith
    have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [half_le_log_two]
  have hrpow_log := log_le_inv_mul_rpow (x := 2 * (X : ℝ)) (ε := 1 / 10000)
    (by linarith) (by norm_num)
  have h2X_rpow : (2 * (X : ℝ)) ^ (1 / 10000 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 10000 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hX_pos.le]
    have h21 : (2 : ℝ) ^ (1 / 10000 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 10000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h21 (by positivity)
  linarith

private lemma dispersed_MT5_bound
    {X M₁ R Q_star : ℕ} {Y : ℝ}
    (hX : 10000 ≤ X) (hM1_pos : (0 : ℝ) < (M₁ : ℝ)) (hR_pos : (0 : ℝ) < (R : ℝ))
    (hR_X : (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hMR_X : (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ))
    (hQs_le : (Q_star : ℝ) ≤ (X : ℝ) ^ (1813 / 10000 : ℝ))
    (hY_hi : Y ≤ 2 * (X : ℝ)) (hY_nn : 0 ≤ Y) :
    Real.sqrt (M₁ : ℝ) *
        Real.sqrt (4 * (R : ℝ) * (128 * (R : ℝ) *
          (800 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))) ≤
      2000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  rw [← Real.sqrt_mul hM1_pos.le]
  have hinner :
      (M₁ : ℝ) * (4 * (R : ℝ) * (128 * (R : ℝ) *
          (800 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))) ≤
        2000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := by
    have h1 :
        (M₁ : ℝ) * (4 * (R : ℝ) * (128 * (R : ℝ) *
            (800 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))) =
          409600 * Real.sqrt (((M₁ : ℝ) * (R : ℝ)) * (R : ℝ) * Y * (Q_star : ℝ)) := by
      rw [show 4 * (R : ℝ) * (128 * (R : ℝ) * (800 *
            Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) =
            409600 * (R : ℝ) ^ 2 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) by ring]
      rw [show (M₁ : ℝ) * (409600 * (R : ℝ) ^ 2 *
            Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) =
            409600 * (((M₁ : ℝ) * (R : ℝ) ^ 2) *
              Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) by ring]
      have hpos_m : 0 ≤ (M₁ : ℝ) * (R : ℝ) ^ 2 := by positivity
      have heq_sq :
          Real.sqrt (((M₁ : ℝ) * (R : ℝ) ^ 2) ^ 2 *
              (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))) =
            ((M₁ : ℝ) * (R : ℝ) ^ 2) *
              Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hpos_m]
      rw [← heq_sq]
      congr 2
      field_simp [hM1_pos.ne', hR_pos.ne']
    have hins_bd :
        ((M₁ : ℝ) * (R : ℝ)) * (R : ℝ) * Y * (Q_star : ℝ) ≤ 8 * (X : ℝ) ^ (19813 / 10000 : ℝ) := by
      have hm :
          ((M₁ : ℝ) * (R : ℝ)) * (R : ℝ) * Y * (Q_star : ℝ) ≤
            (4 * (X : ℝ) ^ (586 / 1000 : ℝ)) * (X : ℝ) ^ (214 / 1000 : ℝ) *
              (2 * (X : ℝ)) * (X : ℝ) ^ (1813 / 10000 : ℝ) :=
        mul_le_mul (mul_le_mul (mul_le_mul hMR_X hR_X (by positivity) (by positivity))
          hY_hi hY_nn (by positivity)) hQs_le (by positivity) (by positivity)
      have hrpow :
          (X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (214 / 1000 : ℝ) *
              (X : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ) =
            (X : ℝ) ^ (19813 / 10000 : ℝ) := by
        nth_rw 3 [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        congr 1; norm_num
      calc
        _ ≤ _ := hm
        _ = 8 * ((X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (214 / 1000 : ℝ) *
              (X : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ)) := by ring
        _ = 8 * (X : ℝ) ^ (19813 / 10000 : ℝ) := by rw [hrpow]
    have hsqrt_bd :
        Real.sqrt (((M₁ : ℝ) * (R : ℝ)) * (R : ℝ) * Y * (Q_star : ℝ)) ≤
          4 * (X : ℝ) ^ (9908 / 10000 : ℝ) := by
      calc
        Real.sqrt _ ≤ Real.sqrt (16 * (X : ℝ) ^ (19813 / 10000 : ℝ)) :=
              Real.sqrt_le_sqrt (hins_bd.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
        _ = 4 * (X : ℝ) ^ (99065 / 100000 : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
              congr 2; norm_num
        _ ≤ 4 * (X : ℝ) ^ (9908 / 10000 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
    calc
      (M₁ : ℝ) * _ = _ := h1
      _ ≤ 409600 * (4 * (X : ℝ) ^ (9908 / 10000 : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_bd (by norm_num)
      _ = 1638400 * (X : ℝ) ^ (9908 / 10000 : ℝ) := by ring
      _ ≤ 2000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc
    Real.sqrt ((M₁ : ℝ) * _)
      ≤ Real.sqrt (2000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ)) := Real.sqrt_le_sqrt hinner
    _ = 2000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
            Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
          congr 2; norm_num

private lemma dispersed_MT14_bound
    {X M₁ M₂ R Q_star : ℕ} {Y : ℝ}
    (hX : 10000 ≤ X) (hM1_pos : (0 : ℝ) < (M₁ : ℝ)) (hR : 1 ≤ R) (hM₂ : M₂ ≤ 2 * M₁)
    (hQs_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ) ≤ (Q_star : ℝ))
    (hQs_le : (Q_star : ℝ) ≤ (X : ℝ) ^ (1813 / 10000 : ℝ))
    (hM₂_X : (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hR_X : (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hMR_X : (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ))
    (hM1_rpow : (X : ℝ) ^ (266 / 1000 : ℝ) ≤ (M₁ : ℝ))
    (hY_lo : (X : ℝ) ≤ Y) (hY_hi : Y ≤ 2 * (X : ℝ)) :
    let L : ℝ := 1 + Real.log (2 * (R : ℝ))
    let T₁ : ℝ := 4 * (R : ℝ) * (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L / (Q_star : ℝ))
    let T₂ : ℝ := 4 * (R : ℝ) * (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L / (2 * (R : ℝ)))
    let T₃ : ℝ := 4 * (R : ℝ) * (128 * (R : ℝ) * (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / Y)))
    let T₄ : ℝ := 4 * (R : ℝ) * (128 * (R : ℝ) * (64 * (Y * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2))))
    Real.sqrt (M₁ : ℝ) * Real.sqrt T₁ + Real.sqrt (M₁ : ℝ) * Real.sqrt T₂ +
        Real.sqrt (M₁ : ℝ) * Real.sqrt T₃ + Real.sqrt (M₁ : ℝ) * Real.sqrt T₄ ≤
      13000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
  intro L T₁ T₂ T₃ T₄
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hlog2R_bd : L ≤ 40000 * (X : ℝ) ^ (1 / 10000 : ℝ) := one_add_log_2R_bound hX hR hR_X
  have hL_nn : 0 ≤ L := by
    dsimp [L]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have : (1 : ℝ) ≤ 2 * (R : ℝ) := by linarith
    linarith [Real.log_nonneg this]
  have hM_diff_le : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
    exact_mod_cast (by omega : M₂ - M₁ ≤ M₁)
  have hM2_le : (M₂ : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hM₂
  have hMT1 : Real.sqrt (M₁ : ℝ) * Real.sqrt T₁ ≤ 7000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hinner : (M₁ : ℝ) * T₁ ≤ 7000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := by
      have hnum :
          (M₁ : ℝ) * (4 * (R : ℝ) * (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L)) ≤
            32 * ((M₁ : ℝ) * (R : ℝ)) ^ 2 * (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) := by
        have hp1 : ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) ≤ (M₁ : ℝ) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right hM_diff_le (by positivity)
        have hp2 :
            (M₁ : ℝ) * (R : ℝ) * (((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ)) * L ≤
              ((M₁ : ℝ) * (R : ℝ)) ^ 2 * (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) := by
          rw [sq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hlog2R_bd hL_nn (by positivity)
        linarith
      have hden := div_le_div_nonneg (by positivity) hnum (by positivity) hQs_ge
      have hstep1 :
          (M₁ : ℝ) * T₁ ≤
            32 * ((M₁ : ℝ) * (R : ℝ)) ^ 2 * (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) /
              ((1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ)) := by
        dsimp [T₁]
        calc
          (M₁ : ℝ) * (4 * (R : ℝ) * (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L / (Q_star : ℝ)))
            = (M₁ : ℝ) * (4 * (R : ℝ) * (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L)) / (Q_star : ℝ) := by ring
          _ ≤ _ := hden
      have hstep2 :
          32 * ((M₁ : ℝ) * (R : ℝ)) ^ 2 * (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) /
              ((1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ)) ≤
            40960000 * (((X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 *
              (X : ℝ) ^ (1 / 10000 : ℝ) / (X : ℝ) ^ (1813 / 10000 : ℝ)) := by
        have hp : ((M₁ : ℝ) * (R : ℝ)) ^ 2 ≤ (4 * (X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hMR_X 2
        have hdiv :
            32 * ((M₁ : ℝ) * (R : ℝ)) ^ 2 * (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) /
                ((1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ)) ≤
              32 * (4 * (X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 * (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) /
                ((1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity))
            (by positivity)
        have heq :
            32 * (4 * (X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 * (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) /
                ((1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ)) =
              40960000 * (((X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 *
                (X : ℝ) ^ (1 / 10000 : ℝ) / (X : ℝ) ^ (1813 / 10000 : ℝ)) := by ring
        linarith
      have hrpow :
          ((X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 * (X : ℝ) ^ (1 / 10000 : ℝ) /
              (X : ℝ) ^ (1813 / 10000 : ℝ) =
            (X : ℝ) ^ (9908 / 10000 : ℝ) := by
        rw [sq, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]
        congr 1; norm_num
      rw [hrpow] at hstep2
      have h3 : 40960000 * (X : ℝ) ^ (9908 / 10000 : ℝ) ≤ 7000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact (hstep1.trans hstep2).trans h3
    calc
      Real.sqrt ((M₁ : ℝ) * T₁)
        ≤ Real.sqrt (7000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ)) := Real.sqrt_le_sqrt hinner
      _ = 7000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
            congr 2; norm_num
  have hMT2 : Real.sqrt (M₁ : ℝ) * Real.sqrt T₂ ≤ 2000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hinner : (M₁ : ℝ) * T₂ ≤ 2000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := by
      have h1 : (M₁ : ℝ) * T₂ = 16 * ((M₁ : ℝ) * (R : ℝ)) * ((M₂ - M₁ : ℕ) : ℝ) * L := by
        dsimp [T₂]; field_simp [hR_pos.ne']; ring
      have hM2_le_X : ((M₂ - M₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) :=
        (by exact_mod_cast (by omega : M₂ - M₁ ≤ M₂) : ((M₂ - M₁ : ℕ) : ℝ) ≤ (M₂ : ℝ)).trans hM₂_X
      have h2 :
          16 * ((M₁ : ℝ) * (R : ℝ)) * ((M₂ - M₁ : ℕ) : ℝ) * L ≤
            16 * (4 * (X : ℝ) ^ (586 / 1000 : ℝ)) * (X : ℝ) ^ (375 / 1000 : ℝ) *
              (40000 * (X : ℝ) ^ (1 / 10000 : ℝ)) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hMR_X (by norm_num)) hM2_le_X (by positivity) (by positivity))
          hlog2R_bd hL_nn (by positivity)
      have hrpow :
          (X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (375 / 1000 : ℝ) * (X : ℝ) ^ (1 / 10000 : ℝ) ≤
            (X : ℝ) ^ (9908 / 10000 : ℝ) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      calc
        (M₁ : ℝ) * T₂ = _ := h1
        _ ≤ 2560000 * ((X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (375 / 1000 : ℝ) *
              (X : ℝ) ^ (1 / 10000 : ℝ)) := by linarith
        _ ≤ 2560000 * (X : ℝ) ^ (9908 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ ≤ 2000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      Real.sqrt ((M₁ : ℝ) * T₂)
        ≤ Real.sqrt (2000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ)) := Real.sqrt_le_sqrt hinner
      _ = 2000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
            congr 2; norm_num
  have hMT3 : Real.sqrt (M₁ : ℝ) * Real.sqrt T₃ ≤ 3000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hinner : (M₁ : ℝ) * T₃ ≤ 3000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := by
      have h1 : (M₁ : ℝ) * T₃ =
          16384 * ((M₁ : ℝ) * (R : ℝ)) * ((M₂ : ℝ) * (R : ℝ)) ^ 2 * (R : ℝ) / Y := by
        dsimp [T₃]; ring
      have hM2R : (M₂ : ℝ) * (R : ℝ) ≤ 8 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
        calc
          (M₂ : ℝ) * (R : ℝ) ≤ (2 * (M₁ : ℝ)) * (R : ℝ) := mul_le_mul_of_nonneg_right hM2_le (by positivity)
          _ = 2 * ((M₁ : ℝ) * (R : ℝ)) := by ring
          _ ≤ 2 * (4 * (X : ℝ) ^ (586 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left hMR_X (by norm_num)
          _ = 8 * (X : ℝ) ^ (586 / 1000 : ℝ) := by ring
      have hnum :
          16384 * ((M₁ : ℝ) * (R : ℝ)) * ((M₂ : ℝ) * (R : ℝ)) ^ 2 * (R : ℝ) ≤
            4194304 * (((X : ℝ) ^ (586 / 1000 : ℝ)) ^ 3 * (X : ℝ) ^ (214 / 1000 : ℝ)) := by
        have hM2R_sq : ((M₂ : ℝ) * (R : ℝ)) ^ 2 ≤ (8 * (X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hM2R 2
        have hm1 :
            16384 * ((M₁ : ℝ) * (R : ℝ)) * ((M₂ : ℝ) * (R : ℝ)) ^ 2 * (R : ℝ) ≤
              16384 * (4 * (X : ℝ) ^ (586 / 1000 : ℝ)) *
                (8 * (X : ℝ) ^ (586 / 1000 : ℝ)) ^ 2 * (X : ℝ) ^ (214 / 1000 : ℝ) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMR_X (by norm_num)) hM2R_sq
            (by positivity) (by positivity)) hR_X (by positivity) (by positivity)
        linarith
      have hdiv := div_le_div_nonneg (by positivity) hnum hX_pos hY_lo
      have hrpow :
          ((X : ℝ) ^ (586 / 1000 : ℝ)) ^ 3 * (X : ℝ) ^ (214 / 1000 : ℝ) / (X : ℝ) ≤
            (X : ℝ) ^ (9908 / 10000 : ℝ) := by
        rw [show ((X : ℝ) ^ (586 / 1000 : ℝ)) ^ 3 =
            (X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (586 / 1000 : ℝ) by ring,
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_sub hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      calc
        (M₁ : ℝ) * T₃ = _ := h1
        _ ≤ 4194304 * (((X : ℝ) ^ (586 / 1000 : ℝ)) ^ 3 * (X : ℝ) ^ (214 / 1000 : ℝ) / (X : ℝ)) := by
              simpa [mul_div_assoc] using hdiv
        _ ≤ 4194304 * (X : ℝ) ^ (9908 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ ≤ 3000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      Real.sqrt ((M₁ : ℝ) * T₃)
        ≤ Real.sqrt (3000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ)) := Real.sqrt_le_sqrt hinner
      _ = 3000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
            congr 2; norm_num
  have hMT4 : Real.sqrt (M₁ : ℝ) * Real.sqrt T₄ ≤ 1000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hinner : (M₁ : ℝ) * T₄ ≤ 1000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := by
      have h1 : (M₁ : ℝ) * T₄ = 32768 * (Y * (Q_star : ℝ)) / (M₁ : ℝ) := by
        dsimp [T₄]; field_simp [hM1_pos.ne', hR_pos.ne']; ring
      have hnum : 32768 * (Y * (Q_star : ℝ)) ≤ 65536 * ((X : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ)) := by
        have hYQ := mul_le_mul hY_hi hQs_le (by positivity) (by positivity)
        linarith
      have hdiv := div_le_div_nonneg
        (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
        hnum (by positivity) hM1_rpow
      have hrpow :
          (X : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ) / (X : ℝ) ^ (266 / 1000 : ℝ) ≤
            (X : ℝ) ^ (9908 / 10000 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      calc
        (M₁ : ℝ) * T₄ = _ := h1
        _ ≤ 65536 * ((X : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ) / (X : ℝ) ^ (266 / 1000 : ℝ)) := by
              simpa [mul_div_assoc] using hdiv
        _ ≤ 65536 * (X : ℝ) ^ (9908 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hrpow (by norm_num)
        _ ≤ 1000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      Real.sqrt ((M₁ : ℝ) * T₄)
        ≤ Real.sqrt (1000 ^ 2 * (X : ℝ) ^ (9908 / 10000 : ℝ)) := Real.sqrt_le_sqrt hinner
      _ = 1000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
            congr 2; norm_num
  linarith

private lemma dispersed_typeII_endpoint_bound
    {X M₁ M₂ R K₁ K₂ J Q_star : ℕ} {α β : ℕ → ℝ} {C_a C_b Y : ℝ}
    (hX : 10000 ≤ X)
    (hM1_ge5 : 5 ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * M₁) (hR : 1 ≤ R)
    (hJ1 : 1 ≤ J) (hJ_le : (J : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ))
    (hQs_ge1 : 1 ≤ Q_star)
    (hQs_le : (Q_star : ℝ) ≤ (X : ℝ) ^ (1813 / 10000 : ℝ))
    (hQs_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ) ≤ (Q_star : ℝ))
    (hM₂_X : (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hR_X : (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hMR_X : (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ))
    (hM1_rpow : (X : ℝ) ^ (266 / 1000 : ℝ) ≤ (M₁ : ℝ))
    (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (hα : ∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X : ℝ) ^ (1 / 1000 : ℝ))
    (hβ : ∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X : ℝ) ^ (1 / 1000 : ℝ))
    (hY_lo : (X : ℝ) ≤ Y) (hY_hi : Y ≤ 2 * (X : ℝ)) (s t : Bool) :
    ∑ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) *
        ‖∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * (Y / ((m * r : ℕ) : ℝ)))‖ ≤
      3 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hY_pos : 0 < Y := by linarith
  have hlogJ_bd := nat_log_two_J_bound hX hJ1 hJ_le
  have hlog2R_bd := one_add_log_2R_bound hX hR hR_X
  have he_pt : ∀ (h m r : ℕ),
      Y * (h : ℝ) / ((m * r : ℕ) : ℝ) = (h : ℝ) * (Y / ((m * r : ℕ) : ℝ)) := by
    intro h m r; ring
  have hT116 := sum_inv_h_norm_dispersed_typeII_le (K₁ := K₁) (K₂ := K₂)
    (fun m ↦ signPart s (α m)) (fun r ↦ signPart t (β r))
    hM1_ge5 hM₁M₂ hM₂ hR hJ1 hQs_ge1 hY_pos (by positivity) (B_max := C_b * (X : ℝ) ^ (1 / 1000 : ℝ))
    (fun r hr ↦ by
      have hsp_nn : 0 ≤ signPart t (β r) := by cases t <;> simp [signPart]
      rw [abs_of_nonneg hsp_nn]
      have hsp_le : signPart t (β r) ≤ |β r| := by
        cases t <;> simp [signPart, le_abs_self, neg_le_abs]
      exact hsp_le.trans (hβ r hr))
  simp_rw [he_pt] at hT116
  refine hT116.trans ?_
  have hAsq_le :
      Real.sqrt (∑ m ∈ Finset.Ico M₁ M₂, (signPart s (α m)) ^ 2) ≤
        Real.sqrt (M₁ : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
    have hsum_sq :
        ∑ m ∈ Finset.Ico M₁ M₂, (signPart s (α m)) ^ 2 ≤
          (M₁ : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := by
      calc
        ∑ m ∈ Finset.Ico M₁ M₂, (signPart s (α m)) ^ 2
          ≤ ∑ m ∈ Finset.Ico M₁ M₂, (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hsp_nn : 0 ≤ signPart s (α m) := by cases s <;> simp [signPart]
              have hsp_le : signPart s (α m) ≤ |α m| := by
                cases s <;> simp [signPart, le_abs_self, neg_le_abs]
              exact pow_le_pow_left₀ hsp_nn (hsp_le.trans (hα m hm)) 2
        _ = ((Finset.Ico M₁ M₂).card : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M₁ : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 := by
              have hc1 : ((Finset.Ico M₁ M₂).card : ℝ) ≤ (M₁ : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast (by omega : M₂ - M₁ ≤ M₁)
              exact mul_le_mul_of_nonneg_right hc1 (by positivity)
    calc
      Real.sqrt (∑ m ∈ Finset.Ico M₁ M₂, (signPart s (α m)) ^ 2)
        ≤ Real.sqrt ((M₁ : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt (M₁ : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  set L : ℝ := 1 + Real.log (2 * (R : ℝ))
  have hL_nn : 0 ≤ L := by
    dsimp [L]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have : (1 : ℝ) ≤ 2 * (R : ℝ) := by linarith
    linarith [Real.log_nonneg this]
  set T₁ : ℝ := 4 * (R : ℝ) * (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L / (Q_star : ℝ))
  set T₂ : ℝ := 4 * (R : ℝ) * (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L / (2 * (R : ℝ)))
  set T₃ : ℝ := 4 * (R : ℝ) * (128 * (R : ℝ) * (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / Y)))
  set T₄ : ℝ := 4 * (R : ℝ) * (128 * (R : ℝ) * (64 * (Y * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2))))
  set T₅ : ℝ := 4 * (R : ℝ) * (128 * (R : ℝ) * (800 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))
  have hT_eq :
      4 * (R : ℝ) *
        (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) *
            (1 / (Q_star : ℝ) + 1 / (2 * (R : ℝ))) +
          128 * (R : ℝ) *
            (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / Y) +
              64 * (Y * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
              800 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))) =
        (((T₁ + T₂) + T₃) + T₄) + T₅ := by
    dsimp [T₁, T₂, T₃, T₄, T₅, L]
    ring
  have hT1_nn : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT2_nn : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hT3_nn : 0 ≤ T₃ := by dsimp [T₃]; positivity
  have hT4_nn : 0 ≤ T₄ := by dsimp [T₄]; positivity
  have hT5_nn : 0 ≤ T₅ := by dsimp [T₅]; positivity
  have hsqrt_split :
      Real.sqrt ((((T₁ + T₂) + T₃) + T₄) + T₅) ≤
        Real.sqrt T₁ + Real.sqrt T₂ + Real.sqrt T₃ + Real.sqrt T₄ + Real.sqrt T₅ := by
    have s1 := sqrt_add_le_local (by linarith : 0 ≤ ((T₁ + T₂) + T₃) + T₄) hT5_nn
    have s2 := sqrt_add_le_local (by linarith : 0 ≤ (T₁ + T₂) + T₃) hT4_nn
    have s3 := sqrt_add_le_local (by linarith : 0 ≤ T₁ + T₂) hT3_nn
    have s4 := sqrt_add_le_local hT1_nn hT2_nn
    linarith
  have hMT14 :
      Real.sqrt (M₁ : ℝ) * Real.sqrt T₁ + Real.sqrt (M₁ : ℝ) * Real.sqrt T₂ +
          Real.sqrt (M₁ : ℝ) * Real.sqrt T₃ + Real.sqrt (M₁ : ℝ) * Real.sqrt T₄ ≤
        13000 * (X : ℝ) ^ (4954 / 10000 : ℝ) :=
    dispersed_MT14_bound hX hM1_pos hR hM₂ hQs_ge hQs_le hM₂_X hR_X hMR_X hM1_rpow hY_lo hY_hi
  have hMT5 : Real.sqrt (M₁ : ℝ) * Real.sqrt T₅ ≤ 2000 * (X : ℝ) ^ (4954 / 10000 : ℝ) :=
    dispersed_MT5_bound hX hM1_pos hR_pos hR_X hMR_X hQs_le hY_hi hY_pos.le
  have hprod_bd :
      Real.sqrt (M₁ : ℝ) *
        Real.sqrt (4 * (R : ℝ) *
          (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * (1 + Real.log (2 * (R : ℝ))) *
              (1 / (Q_star : ℝ) + 1 / (2 * (R : ℝ))) +
            128 * (R : ℝ) *
              (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / Y) +
                64 * (Y * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
                800 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2))))) ≤
        15000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by
    rw [hT_eq]
    calc
      Real.sqrt (M₁ : ℝ) * Real.sqrt ((((T₁ + T₂) + T₃) + T₄) + T₅)
        ≤ Real.sqrt (M₁ : ℝ) *
            (Real.sqrt T₁ + Real.sqrt T₂ + Real.sqrt T₃ + Real.sqrt T₄ + Real.sqrt T₅) :=
            mul_le_mul_of_nonneg_left hsqrt_split (Real.sqrt_nonneg _)
      _ = Real.sqrt (M₁ : ℝ) * Real.sqrt T₁ + Real.sqrt (M₁ : ℝ) * Real.sqrt T₂ +
            Real.sqrt (M₁ : ℝ) * Real.sqrt T₃ + Real.sqrt (M₁ : ℝ) * Real.sqrt T₄ +
            Real.sqrt (M₁ : ℝ) * Real.sqrt T₅ := by ring
      _ ≤ 15000 * (X : ℝ) ^ (4954 / 10000 : ℝ) := by linarith
  set S_in : ℝ := Real.sqrt (4 * (R : ℝ) *
    (8 * ((M₂ - M₁ : ℕ) : ℝ) * (R : ℝ) * L * (1 / (Q_star : ℝ) + 1 / (2 * (R : ℝ))) +
      128 * (R : ℝ) *
        (32 * (((M₂ : ℝ) ^ 2 * (R : ℝ) ^ 2) / Y) +
          64 * (Y * (Q_star : ℝ) / ((M₁ : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
          800 * Real.sqrt (Y * (Q_star : ℝ) / ((M₁ : ℝ) * (R : ℝ) ^ 2)))))
  have hS_in_nn : 0 ≤ S_in := Real.sqrt_nonneg _
  change Real.sqrt (M₁ : ℝ) * S_in ≤ 15000 * (X : ℝ) ^ (4954 / 10000 : ℝ) at hprod_bd
  have hfin :
      ((Nat.log 2 (2 * J) + 1 : ℕ) : ℝ) *
        Real.sqrt (∑ m ∈ Finset.Ico M₁ M₂, (signPart s (α m)) ^ 2) *
          (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) * S_in ≤
        (60000 * (X : ℝ) ^ (1 / 10000 : ℝ)) *
          (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) * (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) *
            (15000 * (X : ℝ) ^ (4954 / 10000 : ℝ)) := by
    have h1 :
        ((Nat.log 2 (2 * J) + 1 : ℕ) : ℝ) * Real.sqrt (∑ m ∈ Finset.Ico M₁ M₂, (signPart s (α m)) ^ 2) ≤
          (60000 * (X : ℝ) ^ (1 / 10000 : ℝ)) * (Real.sqrt (M₁ : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ))) :=
      mul_le_mul hlogJ_bd hAsq_le (Real.sqrt_nonneg _) (by positivity)
    have h2 :
        ((Nat.log 2 (2 * J) + 1 : ℕ) : ℝ) * Real.sqrt (∑ m ∈ Finset.Ico M₁ M₂, (signPart s (α m)) ^ 2) *
              (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) * S_in ≤
          (60000 * (X : ℝ) ^ (1 / 10000 : ℝ)) *
            (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) * (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) *
              (Real.sqrt (M₁ : ℝ) * S_in) := by
      have h1' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C_b * (X : ℝ) ^ (1 / 1000 : ℝ)))
        hS_in_nn
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hprod_bd (by positivity))
  refine hfin.trans ?_
  have hrpow_fin :
      (X : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) *
          (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (4954 / 10000 : ℝ) ≤
        (X : ℝ) ^ (498 / 1000 : ℝ) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  calc
    (60000 * (X : ℝ) ^ (1 / 10000 : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
        (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) * (15000 * (X : ℝ) ^ (4954 / 10000 : ℝ))
      = 900000000 * C_a * C_b * ((X : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) *
          (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (4954 / 10000 : ℝ)) := by ring
    _ ≤ 900000000 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_fin (by positivity)
    _ ≤ 3 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
          have hnn : 0 ≤ C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by positivity
          nlinarith

/-- **A2_04b2.1 (General Level `D = X^{0.585}` Bilinear Discrepancy Bound)**:
For sufficiently large `X`, every dyadic bilinear sum with `M₂ ≤ X^{0.375}`, `R ≤ X^{0.214}`,
`M₁ * R ≤ X^{0.586}`, and weights `≤ C_a X^{0.001}`, `≤ C_b X^{0.001}` has interval-divisibility
discrepancy `≤ C * C_a * C_b * X^{0.498}` on `Finset.Ioc X (X + ⌊2√X⌋₊ + 1)`. -/
theorem exists_bilinear_discrepancy_level_point585 :
    ∃ (X₀ : ℕ) (C : ℝ), 100 ≤ X₀ ∧ 0 < C ∧
      ∀ (X : ℕ), X₀ ≤ X →
        ∀ (M₁ M₂ R K₁ K₂ : ℕ) (α β : ℕ → ℝ) (C_a C_b : ℝ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ → 1 ≤ R →
          (M₂ : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
          (R : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
          (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) →
          0 ≤ C_a → 0 ≤ C_b →
          (∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) →
          (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) →
          let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
          |∑ m ∈ Finset.Ico M₁ M₂,
              ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                α m * β r *
                  ((((Finset.Ioc X (X + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                    (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
            C * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
  refine ⟨10000, 10 ^ 16, by omega, by positivity, ?_⟩
  intro X hX M₁ M₂ R K₁ K₂ α β C_a C_b hM₁ hM₁M₂ hM₂ hR hM₂_X hR_X hMR_X hCa hCb hα hβ H
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hCaCb_nn : 0 ≤ C_a * C_b := mul_nonneg hCa hCb
  by_cases hsmall : (M₁ : ℝ) * (R : ℝ) < (X : ℝ) ^ (48 / 100 : ℝ)
  · have htri :
        |∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              α m * β r *
                ((((Finset.Ioc X (X + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                  (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
          ∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              |α m| * |β r| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      have hm_ge : 1 ≤ m := hM₁.trans (Finset.mem_Ico.mp hm).1
      have hr_ge : 1 ≤ r := hR.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      have hdisc := abs_card_Ioc_dvd_sub_le X H (m * r) (Nat.mul_pos hm_ge hr_ge)
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) hdisc
    have hsum_bd :
        ∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              |α m| * |β r| ≤
          ((M₁ : ℝ) * (R : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
            (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
      calc
        ∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              |α m| * |β r|
          ≤ ∑ m ∈ Finset.Ico M₁ M₂,
              ∑ r ∈ Finset.Ico R (2 * R),
                (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) * (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun r _ _ ↦ by positivity)).trans (Finset.sum_le_sum fun r hr ↦ ?_)
              exact mul_le_mul (hα m hm) (hβ r hr) (abs_nonneg _) (by positivity)
        _ = (((Finset.Ico M₁ M₂).card : ℝ) * ((Finset.Ico R (2 * R)).card : ℝ)) *
              (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) * (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((M₁ : ℝ) * (R : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
              (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
              have hc1 : ((Finset.Ico M₁ M₂).card : ℝ) ≤ (M₁ : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast (by omega : M₂ - M₁ ≤ M₁)
              have hc2 : ((Finset.Ico R (2 * R)).card : ℝ) ≤ (R : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast (by omega : 2 * R - R ≤ R)
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hc1 hc2 (by positivity) (by positivity)) (by positivity)) (by positivity)
    have hrpow_small :
        (X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) ≤
          (X : ℝ) ^ (498 / 1000 : ℝ) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    calc
      |∑ m ∈ Finset.Ico M₁ M₂, _|
        ≤ ((M₁ : ℝ) * (R : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
            (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := htri.trans hsum_bd
      _ ≤ (X : ℝ) ^ (48 / 100 : ℝ) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
            (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall.le (by positivity)) (by positivity)
      _ = C_a * C_b * ((X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) *
            (X : ℝ) ^ (1 / 1000 : ℝ)) := by ring
      _ ≤ C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_small hCaCb_nn
      _ ≤ 10 ^ 16 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
          have hnn : 0 ≤ C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by positivity
          nlinarith
  · have hMR_ge : (X : ℝ) ^ (48 / 100 : ℝ) ≤ (M₁ : ℝ) * (R : ℝ) := le_of_not_gt hsmall
    have hM1_rpow : (X : ℝ) ^ (266 / 1000 : ℝ) ≤ (M₁ : ℝ) := by
      have hdiv : (X : ℝ) ^ (266 / 1000 : ℝ) ≤ (X : ℝ) ^ (48 / 100 : ℝ) / (R : ℝ) := by
        rw [le_div_iff₀ hR_pos]
        calc
          (X : ℝ) ^ (266 / 1000 : ℝ) * (R : ℝ)
            ≤ (X : ℝ) ^ (266 / 1000 : ℝ) * (X : ℝ) ^ (214 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left hR_X (by positivity)
          _ = (X : ℝ) ^ (48 / 100 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      exact hdiv.trans ((div_le_iff₀ hR_pos).mpr hMR_ge)
    have hM1_ge5 : 5 ≤ M₁ := by
      have : (5 : ℝ) ≤ (M₁ : ℝ) := (rpow_266_ge_five hX).trans hM1_rpow
      exact_mod_cast this
    set J : ℕ := ⌊(X : ℝ) ^ (92 / 1000 : ℝ)⌋₊
    set Q_star : ℕ := ⌊(X : ℝ) ^ (1813 / 10000 : ℝ)⌋₊
    have hJ2 : 2 ≤ J := Nat.le_floor (rpow_one_eleventh_ge_two hX)
    have hJ1 : 1 ≤ J := by omega
    have hJ_le : (J : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have hJ_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ) ≤ (J : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (92 / 1000 : ℝ))
      change (X : ℝ) ^ (92 / 1000 : ℝ) < (J : ℝ) + 1 at hlt
      have h1J : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      linarith
    have hQs_ge1 : 1 ≤ Q_star := Nat.le_floor (Real.one_le_rpow hX_ge1 (by norm_num))
    have hQs_le : (Q_star : ℝ) ≤ (X : ℝ) ^ (1813 / 10000 : ℝ) := Nat.floor_le (by positivity)
    have hQs_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (1813 / 10000 : ℝ) ≤ (Q_star : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1813 / 10000 : ℝ))
      change (X : ℝ) ^ (1813 / 10000 : ℝ) < (Q_star : ℝ) + 1 at hlt
      have h1Q : (1 : ℝ) ≤ (Q_star : ℝ) := by exact_mod_cast hQs_ge1
      linarith
    have hH_le : (H : ℝ) ≤ (X : ℝ) := two_mul_sqrt_add_one_le hX
    have hIoc_eq : Finset.Ioc ⌊(X : ℝ)⌋₊ ⌊(X : ℝ) + (H : ℝ)⌋₊ = Finset.Ioc X (X + H) := by
      rw [Nat.floor_natCast, show (X : ℝ) + (H : ℝ) = ((X + H : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast]
    have hT92 := abs_bilinear_interval_discrepancy_le_trig_sum
      (Finset.Ico M₁ M₂) (Finset.Ico R (2 * R)) (fun m r ↦ K₁ < m * r ∧ m * r ≤ K₂) α β
      (X := (X : ℝ)) (H := (H : ℝ)) (J := J)
      (fun m hm ↦ hM₁.trans (Finset.mem_Ico.mp hm).1)
      (fun r hr ↦ hR.trans (Finset.mem_Ico.mp hr).1)
      (by positivity) (by positivity) hJ2
    rw [hIoc_eq] at hT92
    have hlin_bd :
        400 * ((∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              |α m * β r|) / (J : ℝ)) ≤
          3200 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      have hsum_ab :
          ∑ m ∈ Finset.Ico M₁ M₂,
              ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                |α m * β r| ≤
            ((M₁ : ℝ) * (R : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
              (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
        calc
          ∑ m ∈ Finset.Ico M₁ M₂,
              ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                |α m * β r|
            ≤ ∑ m ∈ Finset.Ico M₁ M₂, ∑ r ∈ Finset.Ico R (2 * R),
                (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) * (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun r _ _ ↦ abs_nonneg _)).trans (Finset.sum_le_sum fun r hr ↦ ?_)
                rw [abs_mul]
                exact mul_le_mul (hα m hm) (hβ r hr) (abs_nonneg _) (by positivity)
          _ = (((Finset.Ico M₁ M₂).card : ℝ) * ((Finset.Ico R (2 * R)).card : ℝ)) *
                (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) * (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((M₁ : ℝ) * (R : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
                (C_b * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
                have hc1 : ((Finset.Ico M₁ M₂).card : ℝ) ≤ (M₁ : ℝ) := by
                  rw [Nat.card_Ico]; exact_mod_cast (by omega : M₂ - M₁ ≤ M₁)
                have hc2 : ((Finset.Ico R (2 * R)).card : ℝ) ≤ (R : ℝ) := by
                  rw [Nat.card_Ico]; exact_mod_cast (by omega : 2 * R - R ≤ R)
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul hc1 hc2 (by positivity) (by positivity)) (by positivity)) (by positivity)
      calc
        400 * ((∑ m ∈ Finset.Ico M₁ M₂, _) / (J : ℝ))
          ≤ 400 * ((((M₁ : ℝ) * (R : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
              (C_b * (X : ℝ) ^ (1 / 1000 : ℝ))) / ((1 / 2 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_nonneg (Finset.sum_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_ab (by positivity) hJ_ge) (by norm_num)
        _ ≤ 400 * (((4 * (X : ℝ) ^ (586 / 1000 : ℝ)) * (C_a * (X : ℝ) ^ (1 / 1000 : ℝ)) *
              (C_b * (X : ℝ) ^ (1 / 1000 : ℝ))) / ((1 / 2 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMR_X (by positivity))
                  (by positivity)) (by positivity)) (by norm_num)
        _ = 3200 * C_a * C_b * ((X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) *
              (X : ℝ) ^ (1 / 1000 : ℝ) / (X : ℝ) ^ (92 / 1000 : ℝ)) := by ring
        _ ≤ 3200 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]
              exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hendpoint_bd : ∀ s t : Bool, ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ 2 * (X : ℝ) →
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) *
            ‖∑ m ∈ Finset.Ico M₁ M₂,
                ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                  ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * (Y / ((m * r : ℕ) : ℝ)))‖ ≤
          3 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) :=
      fun s t Y hY_lo hY_hi ↦
        dispersed_typeII_endpoint_bound hX hM1_ge5 hM₁M₂ hM₂ hR hJ1 hJ_le hQs_ge1 hQs_le
          hQs_ge hM₂_X hR_X hMR_X hM1_rpow hCa hCb hα hβ hY_lo hY_hi s t
    have htrig_bd :
        1200 * ∑ s ∈ ({true, false} : Finset Bool), ∑ t ∈ ({true, false} : Finset Bool),
          ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              (‖∑ m ∈ Finset.Ico M₁ M₂,
                  ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                    ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                      Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * r : ℕ) : ℝ)))‖ +
               ‖∑ m ∈ Finset.Ico M₁ M₂,
                  ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                    ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                      Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * r : ℕ) : ℝ)))‖) ≤
          1200 * 4 * (6 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ)) := by
      rw [mul_assoc (1200 : ℝ) 4]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hterm : ∀ s t : Bool,
          ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              (‖∑ m ∈ Finset.Ico M₁ M₂,
                  ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                    ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                      Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * r : ℕ) : ℝ)))‖ +
               ‖∑ m ∈ Finset.Ico M₁ M₂,
                  ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                    ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                      Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * r : ℕ) : ℝ)))‖) ≤
            6 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
        intro s t
        have hsum_split :
            (∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) *
                (‖∑ m ∈ Finset.Ico M₁ M₂,
                    ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                      ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                        Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * r : ℕ) : ℝ)))‖ +
                 ‖∑ m ∈ Finset.Ico M₁ M₂,
                    ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                      ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                        Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * r : ℕ) : ℝ)))‖)) =
            (∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) *
                ‖∑ m ∈ Finset.Ico M₁ M₂,
                    ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                      ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                        Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * r : ℕ) : ℝ)))‖) +
            (∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) *
                ‖∑ m ∈ Finset.Ico M₁ M₂,
                    ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
                      ((signPart s (α m) * signPart t (β r) : ℝ) : ℂ) *
                        Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * r : ℕ) : ℝ)))‖) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ ↦ by ring
        rw [hsum_split]
        have hb1 := hendpoint_bd s t ((X : ℝ) + (H : ℝ)) (by linarith) (by linarith)
        have hb2 := hendpoint_bd s t (X : ℝ) le_rfl (by linarith)
        linarith
      calc
        ∑ s ∈ ({true, false} : Finset Bool), ∑ t ∈ ({true, false} : Finset Bool), _
          ≤ ∑ _s ∈ ({true, false} : Finset Bool), ∑ _t ∈ ({true, false} : Finset Bool),
              (6 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ)) :=
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hterm s t
        _ = 4 * (6 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ)) := by
              simp [Finset.sum_pair (by decide : true ≠ false)]; ring
    calc
      |∑ m ∈ Finset.Ico M₁ M₂, _| ≤ _ := hT92
      _ ≤ 3200 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) +
            1200 * 4 * (6 * 10 ^ 11 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ)) :=
            add_le_add hlin_bd htrig_bd
      _ ≤ 10 ^ 16 * C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by
            have hnn : 0 ≤ C_a * C_b * (X : ℝ) ^ (498 / 1000 : ℝ) := by positivity
            nlinarith

/-- **A2_04b2.2 (Smooth High-`b` Type-`I₁` / `I₂` Discrepancy Bound via `T102.2`)**:
For sufficiently large `X`, any outer modulus set `S_n` with `n ≤ X^{0.215}`, weights
`|c n| ≤ C_c * X^{0.001}`, and smooth inner range `[B₁(n), B₂(n))` with `X^{0.372} ≤ B₁(n) ≤ B₂(n) ≤ 2 * B₁(n)`,
`B₂(n) ≤ X^{0.430}`, and `n * B₁(n) ≤ X^{0.586}` has discrepancy `≤ C * C_c * X^{0.498}` for both
constant weight `1` (`useLog = false`) and logarithmic weight `Real.log b` (`useLog = true`). -/
private lemma norm_sum_Ico_mono_mul_le {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (g : ℕ → ℝ) (f : ℕ → ℂ)
    (hg_nn : ∀ b ∈ Finset.Ico B₁ B₂, 0 ≤ g b)
    (hg_mono : ∀ b ∈ Finset.Ico B₁ B₂, b + 1 < B₂ → g b ≤ g (b + 1))
    {S_max : ℝ} (hS : ∀ k ∈ Finset.Icc B₁ B₂, ‖∑ b ∈ Finset.Ico B₁ k, f b‖ ≤ S_max) :
    ‖∑ b ∈ Finset.Ico B₁ B₂, (g b : ℂ) * f b‖ ≤
      (if B₁ < B₂ then 2 * g (B₂ - 1) else 0) * S_max := by
  by_cases hlt : B₁ < B₂
  · simp only [hlt, ite_true]
    set S : ℕ → ℂ := fun k ↦ ∑ b ∈ Finset.Ico B₁ k, f b
    have hS_nn : 0 ≤ S_max := by
      have h0 := hS B₁ (Finset.mem_Icc.mpr ⟨le_rfl, hB⟩)
      simpa using (norm_nonneg _).trans h0
    have habel : ∀ k, B₁ + 1 ≤ k → k ≤ B₂ →
        ∑ b ∈ Finset.Ico B₁ k, (g b : ℂ) * f b =
          (g (k - 1) : ℂ) * S k -
            ∑ j ∈ Finset.Ico B₁ (k - 1), ((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1) := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base =>
        have hsub : B₁ + 1 - 1 = B₁ := by omega
        rw [hsub, Finset.Ico_self, Finset.sum_empty, sub_zero]
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
        dsimp [S]
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      | succ k hk ih =>
        have ih' := ih (by omega : k ≤ B₂)
        have hk_sub : k + 1 - 1 = k := by omega
        have hk_B1 : B₁ ≤ k := by omega
        have hk1_B1 : B₁ ≤ k - 1 := by omega
        rw [Finset.sum_Ico_succ_top hk_B1 (fun b ↦ (g b : ℂ) * f b), ih', hk_sub]
        have hSk1 : S (k + 1) = S k + f k := by
          dsimp [S]; exact Finset.sum_Ico_succ_top hk_B1 f
        have hIco_step :
            ∑ j ∈ Finset.Ico B₁ k, ((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1) =
              (∑ j ∈ Finset.Ico B₁ (k - 1), ((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1)) +
                ((g k - g (k - 1) : ℝ) : ℂ) * S k := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [Finset.sum_Ico_succ_top hk1_B1, show k - 1 + 1 = k by omega]
        rw [hSk1, hIco_step]
        push_cast
        ring
    have htele : ∀ m, B₁ ≤ m → m ≤ B₂ →
        ∑ j ∈ Finset.Ico B₁ m, (g (j + 1) - g j) = g m - g B₁ := by
      intro m hm1 hm2
      induction m, hm1 using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih (by omega)]
        ring
    rw [habel B₂ hlt le_rfl]
    have hnorm1 : ‖(g (B₂ - 1) : ℂ) * S B₂‖ ≤ g (B₂ - 1) * S_max := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hg_nn (B₂ - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))]
      exact mul_le_mul_of_nonneg_left (hS B₂ (Finset.mem_Icc.mpr ⟨hB, le_rfl⟩))
        (hg_nn (B₂ - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hnorm2 :
        ‖∑ j ∈ Finset.Ico B₁ (B₂ - 1), ((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1)‖ ≤
          (g (B₂ - 1) - g B₁) * S_max := by
      calc
        ‖∑ j ∈ Finset.Ico B₁ (B₂ - 1), ((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1)‖
          ≤ ∑ j ∈ Finset.Ico B₁ (B₂ - 1), ‖((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico B₁ (B₂ - 1), (g (j + 1) - g j) * S_max := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_i := Finset.mem_Ico.mp hj
              have hdiff_nn : 0 ≤ g (j + 1) - g j := sub_nonneg.mpr
                (hg_mono j (Finset.mem_Ico.mpr ⟨hj_i.1, by omega⟩) (by omega))
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
              exact mul_le_mul_of_nonneg_left
                (hS (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdiff_nn
        _ = (∑ j ∈ Finset.Ico B₁ (B₂ - 1), (g (j + 1) - g j)) * S_max := by
              rw [Finset.sum_mul]
        _ = (g (B₂ - 1) - g B₁) * S_max := by rw [htele (B₂ - 1) (by omega) (by omega)]
    have hgB1_nn : 0 ≤ g B₁ := hg_nn B₁ (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
    calc
      ‖(g (B₂ - 1) : ℂ) * S B₂ -
          ∑ j ∈ Finset.Ico B₁ (B₂ - 1), ((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1)‖
        ≤ ‖(g (B₂ - 1) : ℂ) * S B₂‖ +
            ‖∑ j ∈ Finset.Ico B₁ (B₂ - 1), ((g (j + 1) - g j : ℝ) : ℂ) * S (j + 1)‖ :=
            norm_sub_le _ _
      _ ≤ g (B₂ - 1) * S_max + (g (B₂ - 1) - g B₁) * S_max := add_le_add hnorm1 hnorm2
      _ ≤ 2 * g (B₂ - 1) * S_max := by
            have h1 : 0 ≤ g B₁ * S_max := mul_nonneg hgB1_nn hS_nn
            linarith
  · have hEq : B₁ = B₂ := by omega
    subst hEq
    simp

private lemma smooth_high_typeI_endpoint_sum
    {X J n B₁n B₂n : ℕ} {useLog : Bool} {Y : ℝ}
    (hX : 10000 ≤ X)
    (hJ_le : (J : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ))
    (hn1 : 1 ≤ n)
    (hB1_ge5 : 5 ≤ B₁n)
    (hB₁_lo : (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁n : ℝ))
    (hB₁B₂ : B₁n ≤ B₂n) (hB₂_2 : B₂n ≤ 2 * B₁n)
    (hB₂_hi : (B₂n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hnB₁_hi : (n : ℝ) * (B₁n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hY_lo : (X : ℝ) ≤ Y) (hY_hi : Y ≤ 2 * (X : ℝ)) :
    let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
    ∑ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) *
        ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
            ((signPart true 1 * signPart true (w b) : ℝ) : ℂ) *
              Andrica.Vendor.e ((h : ℝ) * (Y / ((m * b : ℕ) : ℝ)))‖ ≤
      10 ^ 4 * (1 + Real.log (X : ℝ)) *
        ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
          (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) := by
  intro w
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB1_pos : (0 : ℝ) < (B₁n : ℝ) := by exact_mod_cast (by omega : 0 < B₁n)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  have hY_pos : 0 < Y := by linarith
  have hB2_le_X : (B₂n : ℝ) ≤ (X : ℝ) := hB₂_hi.trans (by
    calc (X : ℝ) ^ (430 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _)
  have hw_nn : ∀ b ∈ Finset.Ico B₁n B₂n, 0 ≤ w b := by
    intro b hb
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.mp hb).1; omega)
    dsimp [w]; cases useLog
    · norm_num
    · exact Real.log_nonneg hb1
  have hpt_bd : ∀ h ∈ Finset.Icc 1 (2 * J),
      ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
          ((signPart true 1 * signPart true (w b) : ℝ) : ℂ) *
            Andrica.Vendor.e ((h : ℝ) * (Y / ((m * b : ℕ) : ℝ)))‖ ≤
        2 * (1 + Real.log (X : ℝ)) *
          (8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y)) +
            16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)) +
            400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ)))) := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hh).1; omega : 0 < h)
    have hy_pos : 0 < (h : ℝ) * Y / (n : ℝ) := by positivity
    have hrewrite :
        (∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
            ((signPart true 1 * signPart true (w b) : ℝ) : ℂ) *
              Andrica.Vendor.e ((h : ℝ) * (Y / ((m * b : ℕ) : ℝ)))) =
          ∑ b ∈ Finset.Ico B₁n B₂n,
            ((w b : ℝ) : ℂ) * Andrica.Vendor.e (((h : ℝ) * Y / (n : ℝ)) / (b : ℝ)) := by
      simp only [Finset.sum_singleton, Finset.filter_true, signPart, ite_true,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1), one_mul]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [max_eq_left (hw_nn b hb)]
      exact congrArg (fun t : ℝ ↦ ((w b : ℝ) : ℂ) * Andrica.Vendor.e t) (by push_cast; ring)
    rw [hrewrite]
    have hsub_bd : ∀ k ∈ Finset.Icc B₁n B₂n,
        ‖∑ b ∈ Finset.Ico B₁n k, Andrica.Vendor.e (((h : ℝ) * Y / (n : ℝ)) / (b : ℝ))‖ ≤
          8 * ((B₁n : ℝ) ^ 2 / ((h : ℝ) * Y / (n : ℝ))) +
            16 * (((h : ℝ) * Y / (n : ℝ)) / (B₁n : ℝ) ^ 2) +
            400 * Real.sqrt (((h : ℝ) * Y / (n : ℝ)) / (B₁n : ℝ)) := by
      intro k hk
      have hk_m := Finset.mem_Icc.mp hk
      exact norm_sum_e_div_dyadic_all_pos_le hB1_ge5 hk_m.1 (hk_m.2.trans hB₂_2) hy_pos
    have hdiv_eq :
        8 * ((B₁n : ℝ) ^ 2 / ((h : ℝ) * Y / (n : ℝ))) +
            16 * (((h : ℝ) * Y / (n : ℝ)) / (B₁n : ℝ) ^ 2) +
            400 * Real.sqrt (((h : ℝ) * Y / (n : ℝ)) / (B₁n : ℝ)) =
          8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y)) +
            16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)) +
            400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ))) := by
      rw [div_div_eq_mul_div, div_div, div_div]
    cases hlog_case : useLog
    · have hw1 : (∑ b ∈ Finset.Ico B₁n B₂n,
          ((w b : ℝ) : ℂ) * Andrica.Vendor.e (((h : ℝ) * Y / (n : ℝ)) / (b : ℝ))) =
          ∑ b ∈ Finset.Ico B₁n B₂n, Andrica.Vendor.e (((h : ℝ) * Y / (n : ℝ)) / (b : ℝ)) := by
        refine Finset.sum_congr rfl fun b _ ↦ by simp [w, hlog_case]
      rw [hw1]
      have hb0 := (hsub_bd B₂n (Finset.mem_Icc.mpr ⟨hB₁B₂, le_rfl⟩)).trans hdiv_eq.le
      have hS_nn : 0 ≤
          8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y)) +
            16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)) +
            400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ))) := by positivity
      have hfac : 1 ≤ 2 * (1 + Real.log (X : ℝ)) := by linarith
      exact hb0.trans (le_mul_of_one_le_left hS_nn hfac)
    · have hg_eq : (∑ b ∈ Finset.Ico B₁n B₂n,
          ((w b : ℝ) : ℂ) * Andrica.Vendor.e (((h : ℝ) * Y / (n : ℝ)) / (b : ℝ))) =
          ∑ b ∈ Finset.Ico B₁n B₂n,
            ((Real.log (b : ℝ) : ℝ) : ℂ) * Andrica.Vendor.e (((h : ℝ) * Y / (n : ℝ)) / (b : ℝ)) := by
        refine Finset.sum_congr rfl fun b _ ↦ by simp [w, hlog_case]
      rw [hg_eq]
      have habel := norm_sum_Ico_mono_mul_le hB₁B₂ (fun b ↦ Real.log (b : ℝ))
        (fun b ↦ Andrica.Vendor.e (((h : ℝ) * Y / (n : ℝ)) / (b : ℝ)))
        (fun b hb ↦ Real.log_nonneg (by
          exact_mod_cast (by have := (Finset.mem_Ico.mp hb).1; omega : 1 ≤ b)))
        (fun b hb _ ↦ Real.log_le_log (by
          exact_mod_cast (by have := (Finset.mem_Ico.mp hb).1; omega : 0 < b)) (by
          exact_mod_cast Nat.le_succ b))
        hsub_bd
      refine habel.trans ?_
      rw [hdiv_eq]
      have hS_nn : 0 ≤
          8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y)) +
            16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)) +
            400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ))) := by positivity
      have hfac_le : (if B₁n < B₂n then 2 * Real.log ((B₂n - 1 : ℕ) : ℝ) else 0) ≤
          2 * (1 + Real.log (X : ℝ)) := by
        split_ifs with hlt
        · have hB_pos : (0 : ℝ) < ((B₂n - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < B₂n - 1)
          have hB_le : ((B₂n - 1 : ℕ) : ℝ) ≤ (X : ℝ) :=
            (by exact_mod_cast (Nat.sub_le B₂n 1) : ((B₂n - 1 : ℕ) : ℝ) ≤ (B₂n : ℝ)).trans hB2_le_X
          linarith [Real.log_le_log hB_pos hB_le]
        · positivity
      exact mul_le_mul_of_nonneg_right hfac_le hS_nn
  have hE1_bd : ∀ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) * (8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y))) ≤
        8 * (X : ℝ) ^ (16 / 1000 : ℝ) * ((1 : ℝ) / (h : ℝ) ^ 2) := by
    intro h hh
    have hB1_le_X : (B₁n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) :=
      (by exact_mod_cast hB₁B₂ : (B₁n : ℝ) ≤ (B₂n : ℝ)).trans hB₂_hi
    have hnum : (B₁n : ℝ) ^ 2 * (n : ℝ) ≤ (X : ℝ) ^ (1016 / 1000 : ℝ) := by
      calc
        (B₁n : ℝ) ^ 2 * (n : ℝ) = ((n : ℝ) * (B₁n : ℝ)) * (B₁n : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (586 / 1000 : ℝ) * (X : ℝ) ^ (430 / 1000 : ℝ) :=
              mul_le_mul hnB₁_hi hB1_le_X (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1016 / 1000 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; congr 1; norm_num
    have hdiv := div_le_div_nonneg (by positivity) hnum hX_pos hY_lo
    have hrpow : (X : ℝ) ^ (1016 / 1000 : ℝ) / (X : ℝ) = (X : ℝ) ^ (16 / 1000 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
    rw [hrpow] at hdiv
    calc
      (1 / (h : ℝ)) * (8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y)))
        = 8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / Y) * ((1 : ℝ) / (h : ℝ) ^ 2) := by ring
      _ ≤ 8 * (X : ℝ) ^ (16 / 1000 : ℝ) * ((1 : ℝ) / (h : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) (by positivity)
  have hE2_bd : ∀ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) * (16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2))) ≤
        32 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hh).1; omega : 0 < h)
    have hB1_sq : (X : ℝ) ^ (744 / 1000 : ℝ) ≤ (B₁n : ℝ) ^ 2 := by
      calc
        (X : ℝ) ^ (744 / 1000 : ℝ) = ((X : ℝ) ^ (372 / 1000 : ℝ)) ^ 2 := by
              rw [sq, ← Real.rpow_add hX_pos]; congr 1; norm_num
        _ ≤ (B₁n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hB₁_lo 2
    have hdiv := div_le_div_nonneg (by positivity) hY_hi (by positivity)
      (mul_le_mul_of_nonneg_left hB1_sq hn_pos.le)
    have hrpow : 2 * (X : ℝ) / ((n : ℝ) * (X : ℝ) ^ (744 / 1000 : ℝ)) =
        2 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) := by
      have hx : (X : ℝ) / (X : ℝ) ^ (744 / 1000 : ℝ) = (X : ℝ) ^ (256 / 1000 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
      calc
        2 * (X : ℝ) / ((n : ℝ) * (X : ℝ) ^ (744 / 1000 : ℝ))
          = 2 * (((X : ℝ) / (X : ℝ) ^ (744 / 1000 : ℝ)) / (n : ℝ)) := by ring
        _ = 2 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) := by rw [hx]
    calc
      (1 / (h : ℝ)) * (16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)))
        = 16 * (Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)) := by field_simp [hh_pos.ne']
      _ ≤ 16 * (2 * (X : ℝ) / ((n : ℝ) * (X : ℝ) ^ (744 / 1000 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = 32 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) := by rw [hrpow]; ring
  have hE3_bd : ∀ h ∈ Finset.Icc 1 (2 * J),
      (1 / (h : ℝ)) * (400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ)))) ≤
        800 * ((X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hh).1; omega : 0 < h)
    have hdiv_y : Y / (B₁n : ℝ) ≤ 4 * (X : ℝ) ^ (628 / 1000 : ℝ) := by
      have h1 := div_le_div_nonneg (by positivity) hY_hi (by positivity) hB₁_lo
      have hrpow : (X : ℝ) / (X : ℝ) ^ (372 / 1000 : ℝ) = (X : ℝ) ^ (628 / 1000 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_sub hX_pos]; congr 1; norm_num
      calc
        Y / (B₁n : ℝ) ≤ 2 * (X : ℝ) / (X : ℝ) ^ (372 / 1000 : ℝ) := h1
        _ = 2 * ((X : ℝ) / (X : ℝ) ^ (372 / 1000 : ℝ)) := by ring
        _ = 2 * (X : ℝ) ^ (628 / 1000 : ℝ) := by rw [hrpow]
        _ ≤ 4 * (X : ℝ) ^ (628 / 1000 : ℝ) := by
              nlinarith [show (0 : ℝ) ≤ (X : ℝ) ^ (628 / 1000 : ℝ) by positivity]
    have hsqrt_yb : Real.sqrt (Y / (B₁n : ℝ)) ≤ 2 * (X : ℝ) ^ (314 / 1000 : ℝ) := by
      calc
        Real.sqrt (Y / (B₁n : ℝ))
          ≤ Real.sqrt (4 * (X : ℝ) ^ (628 / 1000 : ℝ)) := Real.sqrt_le_sqrt hdiv_y
        _ = 2 * (X : ℝ) ^ (314 / 1000 : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
              congr 2; norm_num
    have hsplit :
        Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ))) =
          Real.sqrt (h : ℝ) * (Real.sqrt (Y / (B₁n : ℝ)) / Real.sqrt (n : ℝ)) := by
      rw [show (h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ)) = (h : ℝ) * ((Y / (B₁n : ℝ)) / (n : ℝ)) by ring,
        Real.sqrt_mul hh_pos.le, Real.sqrt_div (by positivity)]
    have hh_sq : 1 / (h : ℝ) * Real.sqrt (h : ℝ) = 1 / Real.sqrt (h : ℝ) := by
      field_simp [hh_pos.ne', (Real.sqrt_pos.mpr hh_pos).ne']
      exact Real.sq_sqrt hh_pos.le
    calc
      (1 / (h : ℝ)) * (400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ))))
        = 400 * (Real.sqrt (Y / (B₁n : ℝ)) / Real.sqrt (n : ℝ)) *
            (1 / (h : ℝ) * Real.sqrt (h : ℝ)) := by rw [hsplit]; ring
      _ = 400 * (Real.sqrt (Y / (B₁n : ℝ)) / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by
            rw [hh_sq]
      _ ≤ 400 * (2 * (X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (h : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hsqrt_yb (Real.sqrt_nonneg _)) (by norm_num))
              (by positivity)
      _ = 800 * ((X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (h : ℝ)) := by ring
  calc
    ∑ h ∈ Finset.Icc 1 (2 * J), _
      ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
          2 * (1 + Real.log (X : ℝ)) *
            (8 * (X : ℝ) ^ (16 / 1000 : ℝ) * ((1 : ℝ) / (h : ℝ) ^ 2) +
              32 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) +
              800 * ((X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (h : ℝ))) := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          have hp := hpt_bd h hh
          have hsum_in :
              (1 / (h : ℝ)) *
                (8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y)) +
                  16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)) +
                  400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ)))) ≤
                8 * (X : ℝ) ^ (16 / 1000 : ℝ) * ((1 : ℝ) / (h : ℝ) ^ 2) +
                  32 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) +
                  800 * ((X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) *
                    (1 / Real.sqrt (h : ℝ)) := by
            have h_dist :
                (1 / (h : ℝ)) *
                  (8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y)) +
                    16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2)) +
                    400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ)))) =
                  (1 / (h : ℝ)) * (8 * (((B₁n : ℝ) ^ 2 * (n : ℝ)) / ((h : ℝ) * Y))) +
                    (1 / (h : ℝ)) * (16 * ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ) ^ 2))) +
                    (1 / (h : ℝ)) * (400 * Real.sqrt ((h : ℝ) * Y / ((n : ℝ) * (B₁n : ℝ)))) := by ring
            rw [h_dist]
            exact add_le_add (add_le_add (hE1_bd h hh) (hE2_bd h hh)) (hE3_bd h hh)
          calc
            (1 / (h : ℝ)) * ‖_‖
              ≤ (1 / (h : ℝ)) * (2 * (1 + Real.log (X : ℝ)) * _) :=
                  mul_le_mul_of_nonneg_left hp (by positivity)
            _ = 2 * (1 + Real.log (X : ℝ)) * ((1 / (h : ℝ)) * _) := by ring
            _ ≤ 2 * (1 + Real.log (X : ℝ)) * _ :=
                  mul_le_mul_of_nonneg_left hsum_in (by positivity)
    _ = 2 * (1 + Real.log (X : ℝ)) *
          (8 * (X : ℝ) ^ (16 / 1000 : ℝ) * (∑ h ∈ Finset.Icc 1 (2 * J), (1 : ℝ) / (h : ℝ) ^ 2) +
            32 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) * ((2 * J : ℕ) : ℝ) +
            800 * ((X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) *
              (∑ h ∈ Finset.Icc 1 (2 * J), 1 / Real.sqrt (h : ℝ))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
          have hc : 2 * J + 1 - 1 = 2 * J := by omega
          rw [hc, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
          ring
    _ ≤ 2 * (1 + Real.log (X : ℝ)) *
          (8 * (X : ℝ) ^ (16 / 1000 : ℝ) * 2 +
            32 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) * (2 * (X : ℝ) ^ (92 / 1000 : ℝ)) +
            800 * ((X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) *
              (4 * (X : ℝ) ^ (46 / 1000 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (2 * J)) (by positivity)
          · have h2J_le : ((2 * J : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (92 / 1000 : ℝ) := by
              push_cast; linarith
            exact mul_le_mul_of_nonneg_left h2J_le (by positivity)
          · have hsqrt_2J :
                ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ)) ≤
                  4 * (X : ℝ) ^ (46 / 1000 : ℝ) := by
              calc
                ∑ h ∈ Finset.Icc 1 (2 * J), (1 / Real.sqrt (h : ℝ))
                  ≤ 2 * Real.sqrt ((2 * J : ℕ) : ℝ) := sum_inv_sqrt_Icc_le (2 * J)
                _ ≤ 2 * Real.sqrt (4 * (X : ℝ) ^ (92 / 1000 : ℝ)) := by
                      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
                      push_cast; linarith
                _ = 4 * (X : ℝ) ^ (46 / 1000 : ℝ) := by
                      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                        Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le,
                        ← mul_assoc]
                      norm_num
            exact mul_le_mul_of_nonneg_left hsqrt_2J (by positivity)
    _ = 2 * (1 + Real.log (X : ℝ)) *
          (16 * (X : ℝ) ^ (16 / 1000 : ℝ) +
            64 * ((X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ)) +
            3200 * ((X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ))) := by
          have hr1 : (X : ℝ) ^ (256 / 1000 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ) =
              (X : ℝ) ^ (348 / 1000 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; congr 1; norm_num
          have hr2 : (X : ℝ) ^ (314 / 1000 : ℝ) * (X : ℝ) ^ (46 / 1000 : ℝ) =
              (X : ℝ) ^ (360 / 1000 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; congr 1; norm_num
          calc
            2 * (1 + Real.log (X : ℝ)) *
              (8 * (X : ℝ) ^ (16 / 1000 : ℝ) * 2 +
                32 * ((X : ℝ) ^ (256 / 1000 : ℝ) / (n : ℝ)) * (2 * (X : ℝ) ^ (92 / 1000 : ℝ)) +
                800 * ((X : ℝ) ^ (314 / 1000 : ℝ) / Real.sqrt (n : ℝ)) *
                  (4 * (X : ℝ) ^ (46 / 1000 : ℝ)))
              = 2 * (1 + Real.log (X : ℝ)) *
                  (16 * (X : ℝ) ^ (16 / 1000 : ℝ) +
                    64 * ((X : ℝ) ^ (256 / 1000 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ) / (n : ℝ)) +
                    3200 * ((X : ℝ) ^ (314 / 1000 : ℝ) * (X : ℝ) ^ (46 / 1000 : ℝ) /
                      Real.sqrt (n : ℝ))) := by ring
            _ = _ := by rw [hr1, hr2]
    _ ≤ 10 ^ 4 * (1 + Real.log (X : ℝ)) *
          ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
            (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) := by
          have h1 :
              16 * (X : ℝ) ^ (16 / 1000 : ℝ) +
                64 * ((X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ)) +
                3200 * ((X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) ≤
                5000 * ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
                  (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) := by
            have hnn1 : 0 ≤ (X : ℝ) ^ (16 / 1000 : ℝ) := by positivity
            have hnn2 : 0 ≤ (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) := by positivity
            have hnn3 : 0 ≤ (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ) := by positivity
            linarith
          calc
            2 * (1 + Real.log (X : ℝ)) * _
              ≤ 2 * (1 + Real.log (X : ℝ)) * (5000 * _) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring

private lemma smooth_high_typeI_n_bound
    {X J H n B₁n B₂n : ℕ} {useLog : Bool}
    (hX : 10000 ≤ X)
    (hJ2 : 2 ≤ J) (hJ_le : (J : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ))
    (hJ_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ) ≤ (J : ℝ))
    (hH_le : (H : ℝ) ≤ (X : ℝ))
    (hn1 : 1 ≤ n)
    (hB₁_lo : (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁n : ℝ))
    (hB₁B₂ : B₁n ≤ B₂n) (hB₂_2 : B₂n ≤ 2 * B₁n)
    (hB₂_hi : (B₂n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ))
    (hnB₁_hi : (n : ℝ) * (B₁n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) :
    let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
    |∑ b ∈ Finset.Ico B₁n B₂n,
        w b *
          ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
            (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
      2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 *
        ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (16 / 1000 : ℝ) +
          (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) := by
  intro w
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_ge10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB1_ge5 : 5 ≤ B₁n := by
    have h10 : (10 : ℝ) ≤ (X : ℝ) ^ (372 / 1000 : ℝ) := by
      have h1 : (10 : ℝ) = (10000 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      calc
        (10 : ℝ) = (10000 : ℝ) ^ (1 / 4 : ℝ) := h1
        _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hX_ge10000 (by norm_num)
        _ ≤ (X : ℝ) ^ (372 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact_mod_cast (show (5 : ℝ) ≤ (B₁n : ℝ) by linarith)
  have hB1_pos : (0 : ℝ) < (B₁n : ℝ) := by exact_mod_cast (by omega : 0 < B₁n)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  have hB2_le_X : (B₂n : ℝ) ≤ (X : ℝ) := hB₂_hi.trans (by
    calc (X : ℝ) ^ (430 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _)
  have hw_nn : ∀ b ∈ Finset.Ico B₁n B₂n, 0 ≤ w b := by
    intro b hb
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.mp hb).1; omega)
    dsimp [w]
    cases useLog
    · norm_num
    · exact Real.log_nonneg hb1
  have hw_le : ∀ b ∈ Finset.Ico B₁n B₂n, w b ≤ 1 + Real.log (X : ℝ) := by
    intro b hb
    have hb_lt : (b : ℝ) ≤ (X : ℝ) := (by exact_mod_cast (Finset.mem_Ico.mp hb).2.le : (b : ℝ) ≤ (B₂n : ℝ)).trans hB2_le_X
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.mp hb).1; omega)
    dsimp [w]
    cases useLog
    · simp; linarith
    · simp; linarith [Real.log_le_log hb_pos hb_lt]
  have hT92 := abs_bilinear_interval_discrepancy_le_trig_sum
    {n} (Finset.Ico B₁n B₂n) (fun _ _ ↦ True) (fun _ ↦ 1) w
    (X := (X : ℝ)) (H := (H : ℝ)) (J := J)
    (fun m hm ↦ by rw [Finset.mem_singleton.mp hm]; exact hn1)
    (fun b hb ↦ by have := (Finset.mem_Ico.mp hb).1; omega)
    (by positivity) (by positivity) hJ2
  have hIoc_eq : Finset.Ioc ⌊(X : ℝ)⌋₊ ⌊(X : ℝ) + (H : ℝ)⌋₊ = Finset.Ioc X (X + H) := by
    rw [Nat.floor_natCast, show (X : ℝ) + (H : ℝ) = ((X + H : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
  rw [hIoc_eq] at hT92
  have hLHS_eq :
      (∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
          (1 : ℝ) * w b *
            ((((Finset.Ioc X (X + H)).filter (fun k ↦ m * b ∣ k)).card : ℝ) -
              (H : ℝ) / ((m * b : ℕ) : ℝ))) =
        ∑ b ∈ Finset.Ico B₁n B₂n,
          w b *
            ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
              (H : ℝ) / ((n * b : ℕ) : ℝ)) := by
    simp [Finset.filter_true]
  rw [hLHS_eq] at hT92
  have hlin_term :
      400 * ((∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
          |(1 : ℝ) * w b|) / (J : ℝ)) ≤
        800 * (1 + Real.log (X : ℝ)) * ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ)) := by
    have hsum_w :
        (∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True), |(1 : ℝ) * w b|) ≤
          (B₁n : ℝ) * (1 + Real.log (X : ℝ)) := by
      simp only [Finset.sum_singleton, Finset.filter_true, one_mul]
      calc
        ∑ b ∈ Finset.Ico B₁n B₂n, |w b|
          ≤ ∑ _b ∈ Finset.Ico B₁n B₂n, (1 + Real.log (X : ℝ)) := by
              refine Finset.sum_le_sum fun b hb ↦ ?_
              rw [abs_of_nonneg (hw_nn b hb)]
              exact hw_le b hb
        _ = ((Finset.Ico B₁n B₂n).card : ℝ) * (1 + Real.log (X : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B₁n : ℝ) * (1 + Real.log (X : ℝ)) := by
              have hc : ((Finset.Ico B₁n B₂n).card : ℝ) ≤ (B₁n : ℝ) := by
                rw [Nat.card_Ico]; exact_mod_cast (by omega : B₂n - B₁n ≤ B₁n)
              exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hB1_le : (B₁n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith)
    calc
      400 * ((∑ m ∈ ({n} : Finset ℕ), _) / (J : ℝ))
        ≤ 400 * (((B₁n : ℝ) * (1 + Real.log (X : ℝ))) /
            ((1 / 2 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_nonneg (Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_w (by positivity) hJ_ge) (by norm_num)
      _ ≤ 400 * ((((X : ℝ) ^ (586 / 1000 : ℝ) / (n : ℝ)) * (1 + Real.log (X : ℝ))) /
            ((1 / 2 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB1_le (by positivity)) (by positivity)) (by norm_num)
      _ = 800 * (1 + Real.log (X : ℝ)) *
            (((X : ℝ) ^ (586 / 1000 : ℝ) / (X : ℝ) ^ (92 / 1000 : ℝ)) / (n : ℝ)) := by ring
      _ = 800 * (1 + Real.log (X : ℝ)) * ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ)) := by
            rw [← Real.rpow_sub hX_pos]
            congr 3; norm_num
  have hvanish : ∀ (s t : Bool) (h : ℕ) (Y : ℝ), (s ≠ true ∨ t ≠ true) →
      ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
          ((signPart s 1 * signPart t (w b) : ℝ) : ℂ) *
            Andrica.Vendor.e ((h : ℝ) * (Y / ((m * b : ℕ) : ℝ)))‖ = 0 := by
    intro s t h Y hst
    have hzero :
        (∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
            ((signPart s 1 * signPart t (w b) : ℝ) : ℂ) *
              Andrica.Vendor.e ((h : ℝ) * (Y / ((m * b : ℕ) : ℝ)))) = 0 := by
      simp only [Finset.sum_singleton, Finset.filter_true]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rcases hst with hs | ht
      · have : s = false := by cases s <;> simp_all
        subst this; simp [signPart]
      · have : t = false := by cases t <;> simp_all
        subst this
        simp [signPart, hw_nn b hb]
    rw [hzero, norm_zero]
  have hend_sum : ∀ Y : ℝ, (X : ℝ) ≤ Y → Y ≤ 2 * (X : ℝ) →
      ∑ h ∈ Finset.Icc 1 (2 * J),
        (1 / (h : ℝ)) *
          ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
              ((signPart true 1 * signPart true (w b) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * (Y / ((m * b : ℕ) : ℝ)))‖ ≤
        10 ^ 4 * (1 + Real.log (X : ℝ)) *
          ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
            (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) :=
    fun Y hY_lo hY_hi ↦
      smooth_high_typeI_endpoint_sum hX hJ_le hn1 hB1_ge5 hB₁_lo hB₁B₂ hB₂_2 hB₂_hi hnB₁_hi
        hY_lo hY_hi
  have htrig_bd :
      1200 * ∑ s ∈ ({true, false} : Finset Bool), ∑ t ∈ ({true, false} : Finset Bool),
        ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) *
            (‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
                ((signPart s 1 * signPart t (w b) : ℝ) : ℂ) *
                  Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * b : ℕ) : ℝ)))‖ +
             ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
                ((signPart s 1 * signPart t (w b) : ℝ) : ℂ) *
                  Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * b : ℕ) : ℝ)))‖) ≤
        2400 * (10 ^ 4 * (1 + Real.log (X : ℝ)) *
          ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
            (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ))) := by
    have hsplit :
        (∑ s ∈ ({true, false} : Finset Bool), ∑ t ∈ ({true, false} : Finset Bool),
          ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              (‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
                  ((signPart s 1 * signPart t (w b) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * b : ℕ) : ℝ)))‖ +
               ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
                  ((signPart s 1 * signPart t (w b) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * b : ℕ) : ℝ)))‖)) =
          (∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
                  ((signPart true 1 * signPart true (w b) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * b : ℕ) : ℝ)))‖) +
          (∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
                  ((signPart true 1 * signPart true (w b) : ℝ) : ℂ) *
                    Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * b : ℕ) : ℝ)))‖) := by
      simp only [Finset.sum_pair (by decide : true ≠ false)]
      have hz1 : ∀ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * (‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
              ((signPart true 1 * signPart false (w b) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * b : ℕ) : ℝ)))‖ +
            ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
              ((signPart true 1 * signPart false (w b) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * b : ℕ) : ℝ)))‖) = 0 := by
        intro h _; rw [hvanish true false h ((X : ℝ) + (H : ℝ)) (Or.inr Bool.false_ne_true),
          hvanish true false h (X : ℝ) (Or.inr Bool.false_ne_true)]; simp
      have hz2 : ∀ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * (‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
              ((signPart false 1 * signPart true (w b) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * b : ℕ) : ℝ)))‖ +
            ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
              ((signPart false 1 * signPart true (w b) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * b : ℕ) : ℝ)))‖) = 0 := by
        intro h _; rw [hvanish false true h ((X : ℝ) + (H : ℝ)) (Or.inl Bool.false_ne_true),
          hvanish false true h (X : ℝ) (Or.inl Bool.false_ne_true)]; simp
      have hz3 : ∀ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) * (‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
              ((signPart false 1 * signPart false (w b) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) + (H : ℝ)) / ((m * b : ℕ) : ℝ)))‖ +
            ‖∑ m ∈ ({n} : Finset ℕ), ∑ b ∈ (Finset.Ico B₁n B₂n).filter (fun _ ↦ True),
              ((signPart false 1 * signPart false (w b) : ℝ) : ℂ) *
                Andrica.Vendor.e ((h : ℝ) * ((X : ℝ) / ((m * b : ℕ) : ℝ)))‖) = 0 := by
        intro h _; rw [hvanish false false h ((X : ℝ) + (H : ℝ)) (Or.inl Bool.false_ne_true),
          hvanish false false h (X : ℝ) (Or.inl Bool.false_ne_true)]; simp
      rw [Finset.sum_eq_zero hz1, Finset.sum_eq_zero hz2, Finset.sum_eq_zero hz3]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      ring
    rw [hsplit]
    have hb1 := hend_sum ((X : ℝ) + (H : ℝ)) (by linarith) (by linarith)
    have hb2 := hend_sum (X : ℝ) le_rfl (by linarith)
    linarith
  have h1log : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
  have h1log_sq : 1 + Real.log (X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by nlinarith
  have hfinal_sum :
      800 * (1 + Real.log (X : ℝ)) * ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ)) +
        2400 * (10 ^ 4 * (1 + Real.log (X : ℝ)) *
          ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
            (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ))) ≤
        2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (16 / 1000 : ℝ) +
            (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) := by
    have hA : (1 + Real.log (X : ℝ)) * ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ)) ≤
        (1 + Real.log (X : ℝ)) ^ 2 * ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h1log_sq (by positivity)
    have hB :
        (1 + Real.log (X : ℝ)) *
          ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
            (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) ≤
        (1 + Real.log (X : ℝ)) ^ 2 *
          ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
            (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h1log_sq (by positivity)
    have hC1 : 0 ≤ (1 + Real.log (X : ℝ)) ^ 2 * ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ)) := by positivity
    have hC2 : 0 ≤ (1 + Real.log (X : ℝ)) ^ 2 *
        ((X : ℝ) ^ (16 / 1000 : ℝ) + (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
          (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) := by positivity
    linarith
  exact (hT92.trans (add_le_add hlin_term htrig_bd)).trans hfinal_sum

/-- **A2_04b2.2 (Smooth High-`b` Type-`I₁` / `I₂` Discrepancy Bound via `T102.2`)**:
For sufficiently large `X`, any outer modulus set `S_n` with `n ≤ X^{0.215}`, weights
`|c n| ≤ C_c * X^{0.001}`, and smooth inner range `[B₁(n), B₂(n))` with `X^{0.372} ≤ B₁(n) ≤ B₂(n) ≤ 2 * B₁(n)`,
`B₂(n) ≤ X^{0.430}`, and `n * B₁(n) ≤ X^{0.586}` has discrepancy `≤ C * C_c * X^{0.498}` for both
constant weight `1` (`useLog = false`) and logarithmic weight `Real.log b` (`useLog = true`). -/
theorem exists_smooth_high_typeI_discrepancy_level_point585 :
    ∃ (X₀ : ℕ) (C : ℝ), 100 ≤ X₀ ∧ 0 < C ∧
      ∀ (X : ℕ), X₀ ≤ X →
        ∀ (S_n : Finset ℕ) (B₁ B₂ : ℕ → ℕ) (c : ℕ → ℝ) (C_c : ℝ) (useLog : Bool),
          0 ≤ C_c →
          (∀ n ∈ S_n, 1 ≤ n ∧ (n : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) ∧
            |c n| ≤ C_c * (X : ℝ) ^ (1 / 1000 : ℝ) ∧
            (X : ℝ) ^ (372 / 1000 : ℝ) ≤ (B₁ n : ℝ) ∧ B₁ n ≤ B₂ n ∧ B₂ n ≤ 2 * B₁ n ∧
            (B₂ n : ℝ) ≤ (X : ℝ) ^ (430 / 1000 : ℝ) ∧
            (n : ℝ) * (B₁ n : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ)) →
          let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
          let w : ℕ → ℝ := fun b ↦ if useLog then Real.log (b : ℝ) else 1
          |∑ n ∈ S_n, c n *
              ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
                w b *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                    (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
            C * C_c * (X : ℝ) ^ (498 / 1000 : ℝ) := by
  refine ⟨10000, 10 ^ 19, by omega, by positivity, ?_⟩
  intro X hX S_n B₁ B₂ c C_c useLog hCc hnS H w
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_ge10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set J : ℕ := ⌊(X : ℝ) ^ (92 / 1000 : ℝ)⌋₊
  have hJ2 : 2 ≤ J := Nat.le_floor (rpow_one_eleventh_ge_two hX)
  have hJ1 : 1 ≤ J := by omega
  have hJ_le : (J : ℝ) ≤ (X : ℝ) ^ (92 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hJ_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (92 / 1000 : ℝ) ≤ (J : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (92 / 1000 : ℝ))
    change (X : ℝ) ^ (92 / 1000 : ℝ) < (J : ℝ) + 1 at hlt
    have h1J : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    linarith
  have hH_le : (H : ℝ) ≤ (X : ℝ) := two_mul_sqrt_add_one_le hX
  set N_top : ℕ := ⌊(X : ℝ) ^ (215 / 1000 : ℝ)⌋₊
  have hN_top_ge1 : 1 ≤ N_top := Nat.le_floor (Real.one_le_rpow hX_ge1 (by norm_num))
  have hN_top_le : (N_top : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hSn_sub : S_n ⊆ Finset.Icc 1 N_top := by
    intro n hn
    have h := hnS n hn
    exact Finset.mem_Icc.mpr ⟨h.1, Nat.le_floor h.2.1⟩
  have h1log_bd : 1 + Real.log (X : ℝ) ≤ 2000 * (X : ℝ) ^ (1 / 1000 : ℝ) := by
    have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by linarith
      have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) h4
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [half_le_log_two]
    have hinv := log_le_inv_mul_rpow hX_ge1 (by norm_num : (0 : ℝ) < 1 / 1000)
    linarith
  have htri :
      |∑ n ∈ S_n, c n *
          ∑ b ∈ Finset.Ico (B₁ n) (B₂ n),
            w b *
              ((((Finset.Ioc X (X + H)).filter (fun k ↦ n * b ∣ k)).card : ℝ) -
                (H : ℝ) / ((n * b : ℕ) : ℝ))| ≤
        ∑ n ∈ S_n, (C_c * (X : ℝ) ^ (1 / 1000 : ℝ)) *
          (2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 *
            ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (16 / 1000 : ℝ) +
              (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
              (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have h := hnS n hn
    rw [abs_mul]
    have hin := smooth_high_typeI_n_bound (useLog := useLog) hX hJ2 hJ_le hJ_ge hH_le h.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
    exact mul_le_mul h.2.2.1 hin (abs_nonneg _) (by positivity)
  refine htri.trans ?_
  have hsum_1 : ∑ n ∈ S_n, (1 : ℝ) ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := by
    calc
      ∑ n ∈ S_n, (1 : ℝ) ≤ ∑ _n ∈ Finset.Icc 1 N_top, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSn_sub fun _ _ _ ↦ by norm_num
      _ = (N_top : ℝ) := by simp [Finset.sum_const, Nat.card_Icc]
      _ ≤ (X : ℝ) ^ (215 / 1000 : ℝ) := hN_top_le
  have hsum_inv : ∑ n ∈ S_n, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    calc
      ∑ n ∈ S_n, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N_top, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSn_sub fun _ _ _ ↦ by positivity
      _ ≤ 1 + Real.log (N_top : ℝ) := sum_inv_Icc_le hN_top_ge1
      _ ≤ 1 + Real.log (X : ℝ) := by
            have hN_le_X : (N_top : ℝ) ≤ (X : ℝ) := hN_top_le.trans (by
              calc (X : ℝ) ^ (215 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
                _ = (X : ℝ) := Real.rpow_one _)
            have hN_pos : (0 : ℝ) < (N_top : ℝ) := by exact_mod_cast hN_top_ge1
            linarith [Real.log_le_log hN_pos hN_le_X]
  have hsum_sqrt : ∑ n ∈ S_n, (1 / Real.sqrt (n : ℝ)) ≤ 2 * (X : ℝ) ^ (1075 / 10000 : ℝ) := by
    calc
      ∑ n ∈ S_n, (1 / Real.sqrt (n : ℝ)) ≤ ∑ n ∈ Finset.Icc 1 N_top, (1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSn_sub fun _ _ _ ↦ by positivity
      _ ≤ 2 * Real.sqrt (N_top : ℝ) := sum_inv_sqrt_Icc_le N_top
      _ ≤ 2 * Real.sqrt ((X : ℝ) ^ (215 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN_top_le) (by norm_num)
      _ = 2 * (X : ℝ) ^ (1075 / 10000 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 2; norm_num
  have hsplit_Sn :
      (∑ n ∈ S_n, (C_c * (X : ℝ) ^ (1 / 1000 : ℝ)) *
        (2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 *
          ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (16 / 1000 : ℝ) +
            (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
            (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)))) =
      (C_c * (X : ℝ) ^ (1 / 1000 : ℝ)) * (2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2) *
        ((X : ℝ) ^ (494 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ) / (n : ℝ)) +
          (X : ℝ) ^ (16 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ)) +
          (X : ℝ) ^ (348 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ) / (n : ℝ)) +
          (X : ℝ) ^ (360 / 1000 : ℝ) * (∑ n ∈ S_n, (1 / Real.sqrt (n : ℝ)))) := by
    have hdiv_n : ∀ A : ℝ, ∑ n ∈ S_n, A / (n : ℝ) = A * ∑ n ∈ S_n, (1 : ℝ) / (n : ℝ) := by
      intro A; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hdiv_sn : ∀ A : ℝ, ∑ n ∈ S_n, A / Real.sqrt (n : ℝ) =
        A * ∑ n ∈ S_n, (1 / Real.sqrt (n : ℝ)) := by
      intro A; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hconst : ∀ A : ℝ, ∑ _n ∈ S_n, A = A * ∑ _n ∈ S_n, (1 : ℝ) := by
      intro A; simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [show (∑ n ∈ S_n, (C_c * (X : ℝ) ^ (1 / 1000 : ℝ)) *
          (2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 *
            ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (16 / 1000 : ℝ) +
              (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) +
              (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)))) =
        ((C_c * (X : ℝ) ^ (1 / 1000 : ℝ)) * (2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2)) *
          ∑ n ∈ S_n, ((X : ℝ) ^ (494 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (16 / 1000 : ℝ) +
            (X : ℝ) ^ (348 / 1000 : ℝ) / (n : ℝ) + (X : ℝ) ^ (360 / 1000 : ℝ) / Real.sqrt (n : ℝ)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hdiv_n ((X : ℝ) ^ (494 / 1000 : ℝ)), hconst, hdiv_n ((X : ℝ) ^ (348 / 1000 : ℝ)), hdiv_sn]
  rw [hsplit_Sn]
  have h1log3_bd : (1 + Real.log (X : ℝ)) ^ 3 ≤ (2000 * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1log_bd 3
  have h1log2_bd : (1 + Real.log (X : ℝ)) ^ 2 ≤ (2000 * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1log_bd 2
  have hinner_bd :
      (X : ℝ) ^ (494 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ) / (n : ℝ)) +
        (X : ℝ) ^ (16 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ)) +
        (X : ℝ) ^ (348 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ) / (n : ℝ)) +
        (X : ℝ) ^ (360 / 1000 : ℝ) * (∑ n ∈ S_n, (1 / Real.sqrt (n : ℝ))) ≤
      (X : ℝ) ^ (494 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
        (X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ) +
        (X : ℝ) ^ (348 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
        (X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ)) := by
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
      (mul_le_mul_of_nonneg_left hsum_1 (by positivity)))
      (mul_le_mul_of_nonneg_left hsum_inv (by positivity)))
      (mul_le_mul_of_nonneg_left hsum_sqrt (by positivity))
  have hr_494 : (X : ℝ) ^ (494 / 1000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 =
      (X : ℝ) ^ (497 / 1000 : ℝ) := by
    rw [show ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) *
        (X : ℝ) ^ (1 / 1000 : ℝ) by ring, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
      ← Real.rpow_add hX_pos]
    congr 1; norm_num
  have hr_16 : (X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 ≤
      (X : ℝ) ^ (497 / 1000 : ℝ) := by
    rw [sq, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hr_348 : (X : ℝ) ^ (348 / 1000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 ≤
      (X : ℝ) ^ (497 / 1000 : ℝ) := by
    rw [show ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 = (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) *
        (X : ℝ) ^ (1 / 1000 : ℝ) by ring, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
      ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hr_360 : (X : ℝ) ^ (360 / 1000 : ℝ) * (X : ℝ) ^ (1075 / 10000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 ≤
      (X : ℝ) ^ (497 / 1000 : ℝ) := by
    rw [sq, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hbig :
      (1 + Real.log (X : ℝ)) ^ 2 *
        ((X : ℝ) ^ (494 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
          (X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ) +
          (X : ℝ) ^ (348 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
          (X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ))) ≤
      4 * 10 ^ 10 * (X : ℝ) ^ (497 / 1000 : ℝ) := by
    have ht1 : (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (494 / 1000 : ℝ) ≤
        8 * 10 ^ 9 * (X : ℝ) ^ (497 / 1000 : ℝ) := by
      calc
        _ ≤ (2000 * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 * (X : ℝ) ^ (494 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right h1log3_bd (by positivity)
        _ = 8 * 10 ^ 9 * ((X : ℝ) ^ (494 / 1000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3) := by ring
        _ = 8 * 10 ^ 9 * (X : ℝ) ^ (497 / 1000 : ℝ) := by rw [hr_494]
    have ht2 : (1 + Real.log (X : ℝ)) ^ 2 * ((X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ)) ≤
        4 * 10 ^ 6 * (X : ℝ) ^ (497 / 1000 : ℝ) := by
      calc
        _ ≤ (2000 * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * ((X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1log2_bd (by positivity)
        _ = 4 * 10 ^ 6 * ((X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2) := by ring
        _ ≤ 4 * 10 ^ 6 * (X : ℝ) ^ (497 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hr_16 (by positivity)
    have ht3 : (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (348 / 1000 : ℝ) ≤
        8 * 10 ^ 9 * (X : ℝ) ^ (497 / 1000 : ℝ) := by
      calc
        _ ≤ (2000 * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3 * (X : ℝ) ^ (348 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right h1log3_bd (by positivity)
        _ = 8 * 10 ^ 9 * ((X : ℝ) ^ (348 / 1000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 3) := by ring
        _ ≤ 8 * 10 ^ 9 * (X : ℝ) ^ (497 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hr_348 (by positivity)
    have ht4 : (1 + Real.log (X : ℝ)) ^ 2 * ((X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ))) ≤
        8 * 10 ^ 6 * (X : ℝ) ^ (497 / 1000 : ℝ) := by
      calc
        _ ≤ (2000 * (X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * ((X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ))) :=
            mul_le_mul_of_nonneg_right h1log2_bd (by positivity)
        _ = 8 * 10 ^ 6 * ((X : ℝ) ^ (360 / 1000 : ℝ) * (X : ℝ) ^ (1075 / 10000 : ℝ) * ((X : ℝ) ^ (1 / 1000 : ℝ)) ^ 2) := by ring
        _ ≤ 8 * 10 ^ 6 * (X : ℝ) ^ (497 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hr_360 (by positivity)
    have hexp :
        (1 + Real.log (X : ℝ)) ^ 2 *
          ((X : ℝ) ^ (494 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
            (X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ) +
            (X : ℝ) ^ (348 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
            (X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ))) =
          (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (494 / 1000 : ℝ) +
            (1 + Real.log (X : ℝ)) ^ 2 * ((X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ)) +
            (1 + Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (348 / 1000 : ℝ) +
            (1 + Real.log (X : ℝ)) ^ 2 * ((X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ))) := by
      ring
    rw [hexp]
    have hnnZ : 0 ≤ (X : ℝ) ^ (497 / 1000 : ℝ) := by positivity
    linarith
  have hr_fin : (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (497 / 1000 : ℝ) =
      (X : ℝ) ^ (498 / 1000 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; congr 1; norm_num
  calc
    (C_c * (X : ℝ) ^ (1 / 1000 : ℝ)) * (2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2) *
        ((X : ℝ) ^ (494 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ) / (n : ℝ)) +
          (X : ℝ) ^ (16 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ)) +
          (X : ℝ) ^ (348 / 1000 : ℝ) * (∑ n ∈ S_n, (1 : ℝ) / (n : ℝ)) +
          (X : ℝ) ^ (360 / 1000 : ℝ) * (∑ n ∈ S_n, (1 / Real.sqrt (n : ℝ))))
      ≤ (C_c * (X : ℝ) ^ (1 / 1000 : ℝ)) * (2 * 10 ^ 8 * (1 + Real.log (X : ℝ)) ^ 2) *
          ((X : ℝ) ^ (494 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
            (X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ) +
            (X : ℝ) ^ (348 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
            (X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner_bd (by positivity)
    _ = 2 * 10 ^ 8 * C_c * (X : ℝ) ^ (1 / 1000 : ℝ) *
          ((1 + Real.log (X : ℝ)) ^ 2 *
            ((X : ℝ) ^ (494 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
              (X : ℝ) ^ (16 / 1000 : ℝ) * (X : ℝ) ^ (215 / 1000 : ℝ) +
              (X : ℝ) ^ (348 / 1000 : ℝ) * (1 + Real.log (X : ℝ)) +
              (X : ℝ) ^ (360 / 1000 : ℝ) * (2 * (X : ℝ) ^ (1075 / 10000 : ℝ)))) := by ring
    _ ≤ 2 * 10 ^ 8 * C_c * (X : ℝ) ^ (1 / 1000 : ℝ) * (4 * 10 ^ 10 * (X : ℝ) ^ (497 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = 8 * 10 ^ 18 * C_c * ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (497 / 1000 : ℝ)) := by ring
    _ = 8 * 10 ^ 18 * C_c * (X : ℝ) ^ (498 / 1000 : ℝ) := by rw [hr_fin]
    _ ≤ 10 ^ 19 * C_c * (X : ℝ) ^ (498 / 1000 : ℝ) := by
          have hnn : 0 ≤ C_c * (X : ℝ) ^ (498 / 1000 : ℝ) := by positivity
          nlinarith

/-- **A2_04b2.3 (4-Variable Cross-Coupled `P < a * b ≤ P'` Discrepancy Bound at Level `D = X^{0.585}`)**:
Decouples the cross-interval constraint `P < a * b ≤ P'` inside a 4-variable bilinear sum
`a ∈ [A₁, A₂)`, `b ∈ [B₁, B₂)`, `d₁ ∈ [D₁, 2 D₁)`, `d₂ ∈ [D₂, 2 D₂)` using `A2_04b1.2` + `A2_04b2.1`
to yield total discrepancy `≤ C * C_w ^ 4 * X^{0.4985}`. -/
private lemma abs_log_div_ge_div_of_le {u v M : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huM : u ≤ M) (hvM : v ≤ M) :
    |u - v| / M ≤ |Real.log (u / v)| := by
  have hM : 0 < M := lt_of_lt_of_le hu huM
  rcases le_or_gt v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at hlog
    have h1 : (u - v) / u ≤ Real.log (u / v) := by
      rw [Real.log_div hu.ne' hv.ne']
      have hvu_sub : v / u - 1 = -((u - v) / u) := by field_simp [hu.ne']; ring
      linarith
    have h2 : (u - v) / M ≤ (u - v) / u :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) hu huM
    exact h2.trans (h1.trans (le_abs_self _))
  · rw [abs_of_neg (sub_neg.mpr huv), neg_sub]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
    have h1 : (v - u) / v ≤ -Real.log (u / v) := by
      have huv_sub : u / v - 1 = -((v - u) / v) := by field_simp [hv.ne']; ring
      linarith
    have h2 : (v - u) / M ≤ (v - u) / v :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr huv.le) hv hvM
    exact h2.trans (h1.trans (neg_le_abs _))

private lemma sum_inv_abs_sub_half_Icc_le {Q₀ M : ℕ} (hQ₀ : Q₀ ≤ M) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, 1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)| ≤ 4 * (1 + Real.log (M : ℝ)) := by
  have hsplit :
      ∑ k ∈ Finset.Icc 1 M, 1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)| =
        (∑ k ∈ (Finset.Icc 1 M).filter (· ≤ Q₀), 1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)|) +
          (∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ Q₀),
            1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)|) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (· ≤ Q₀) _).symm
  rw [hsplit]
  have hle_part :
      ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ Q₀), 1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)| ≤
        2 * (1 + Real.log (M : ℝ)) := by
    calc
      ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ Q₀), 1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)|
        ≤ ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ Q₀), (2 : ℝ) / ((Q₀ - k + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_m := Finset.mem_filter.mp hk
            have hk_le : (k : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hk_m.2
            have habs : |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)| = (Q₀ : ℝ) - (k : ℝ) + 1 / 2 := by
              rw [abs_of_neg (by linarith)]; ring
            have hcast : ((Q₀ - k + 1 : ℕ) : ℝ) = (Q₀ : ℝ) - (k : ℝ) + 1 := by
              have : k ≤ Q₀ := hk_m.2
              push_cast [Nat.cast_sub this]; ring
            have hhalf_pos : (0 : ℝ) < (Q₀ : ℝ) - (k : ℝ) + 1 / 2 := by linarith
            rw [habs, hcast, div_le_div_iff₀ hhalf_pos (by linarith)]
            linarith
      _ = 2 * ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ Q₀), (1 : ℝ) / ((Q₀ - k + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 2 * ∑ j ∈ ((Finset.Icc 1 M).filter (· ≤ Q₀)).image (fun k ↦ Q₀ - k + 1),
            (1 : ℝ) / (j : ℝ) := by
            congr 1
            symm
            refine Finset.sum_image (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            omega
      _ ≤ 2 * ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            have hk_m := Finset.mem_filter.mp hk
            have hk_i := Finset.mem_Icc.mp hk_m.1
            have h1 : k ≤ Q₀ := hk_m.2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ 2 * (1 + Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le hM) (by norm_num)
  have hgt_part :
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ Q₀),
          1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)| ≤
        2 * (1 + Real.log (M : ℝ)) := by
    calc
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ Q₀),
          1 / |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)|
        ≤ ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ Q₀),
            (2 : ℝ) / ((k - Q₀ : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_m := Finset.mem_filter.mp hk
            have hlt : Q₀ < k := Nat.lt_of_not_le hk_m.2
            have hk_gt : (Q₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            have habs : |(k : ℝ) - ((Q₀ : ℝ) + 1 / 2)| = (k : ℝ) - (Q₀ : ℝ) - 1 / 2 := by
              rw [abs_of_pos (by linarith)]; ring
            have hcast : ((k - Q₀ : ℕ) : ℝ) = (k : ℝ) - (Q₀ : ℝ) := by
              rw [Nat.cast_sub hlt.le]
            have hhalf_pos : (0 : ℝ) < (k : ℝ) - (Q₀ : ℝ) - 1 / 2 := by linarith
            rw [habs, hcast, div_le_div_iff₀ hhalf_pos (by linarith)]
            linarith
      _ = 2 * ∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ Q₀),
            (1 : ℝ) / ((k - Q₀ : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 2 * ∑ j ∈ ((Finset.Icc 1 M).filter (fun k ↦ ¬ k ≤ Q₀)).image (fun k ↦ k - Q₀),
            (1 : ℝ) / (j : ℝ) := by
            congr 1
            symm
            refine Finset.sum_image (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
            have h1 : Q₀ < k₁ := Nat.lt_of_not_le (Finset.mem_filter.mp hk₁).2
            have h2 : Q₀ < k₂ := Nat.lt_of_not_le (Finset.mem_filter.mp hk₂).2
            omega
      _ ≤ 2 * ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            have hk_m := Finset.mem_filter.mp hk
            have hk_i := Finset.mem_Icc.mp hk_m.1
            have hlt : Q₀ < k := Nat.lt_of_not_le hk_m.2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ 2 * (1 + Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le hM) (by norm_num)
  linarith

private lemma cross_interval_approx_err_bound
    {P P' A₁ A₂ B₁ B₂ N : ℕ} {C_div : ℝ}
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hPP' : P < P') (hP'2P : P' ≤ 2 * P)
    (hA₁ : 1 ≤ A₁) (_hA₁₂ : A₁ < A₂) (hB₁ : 1 ≤ B₁) (_hB₁₂ : B₁ < B₂)
    (hlo : (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ))
    (hhi : (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ))
    (hCdiv : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div * (k : ℝ) ^ (1 / 4000 : ℝ)) :
    ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
      |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| ≤
      640 * C_div * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
        (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP'_pos : (0 : ℝ) < (P' : ℝ) := by exact_mod_cast (by omega : 0 < P')
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsep_pt : ∀ a ∈ Finset.Ico A₁ A₂, ∀ b ∈ Finset.Ico B₁ B₂,
      |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| ≤
        (20 * (P' : ℝ) / (N : ℝ)) *
          (1 / |((a * b : ℕ) : ℝ) - ((P : ℝ) + 1 / 2)| +
           1 / |((a * b : ℕ) : ℝ) - ((P' : ℝ) + 1 / 2)|) := by
    intro a ha b hb
    have ha_i := Finset.mem_Ico.mp ha
    have hb_i := Finset.mem_Ico.mp hb
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hlo_ab : (P : ℝ) / 4 ≤ (a : ℝ) * (b : ℝ) := by
      have ha_le : (A₁ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_i.1
      have hb_le : (B₁ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_i.1
      exact hlo.trans (mul_le_mul ha_le hb_le (by positivity) (by positivity))
    have hhi_ab : (a : ℝ) * (b : ℝ) ≤ 4 * (P' : ℝ) := by
      have ha_le : (a : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast ha_i.2.le
      have hb_le : (b : ℝ) ≤ (B₂ : ℝ) := by exact_mod_cast hb_i.2.le
      exact (mul_le_mul ha_le hb_le (by positivity) (by positivity)).trans hhi
    have hbd := truncSawtooth_and_sepLogIntervalApprox_bounds.2.1
      N P P' a b hN hP hPP' hP'2P ha1 hb1 hlo_ab hhi_ab
    have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
    have hinv_le : ∀ Q₀ : ℕ, Q₀ ≤ P' →
        1 / (2 * (N : ℝ) * |Real.log (((a : ℝ) * (b : ℝ)) / ((Q₀ : ℝ) + 1 / 2)) / 10|) ≤
          (20 * (P' : ℝ) / (N : ℝ)) *
            (1 / |((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)|) := by
      intro Q₀ hQ₀
      have hQ_pos : (0 : ℝ) < (Q₀ : ℝ) + 1 / 2 := by positivity
      have hQ_le : (Q₀ : ℝ) + 1 / 2 ≤ 4 * (P' : ℝ) := by
        have : (Q₀ : ℝ) ≤ (P' : ℝ) := by exact_mod_cast hQ₀
        have : (1 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast (by omega : 1 ≤ P')
        linarith
      have hlog_ge := abs_log_div_ge_div_of_le hab_pos hQ_pos hhi_ab hQ_le
      have hne_abs : |((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)| ≠ 0 := by
        intro hz
        have heq := sub_eq_zero.mp (abs_eq_zero.mp hz)
        have h2 : ((2 * (a * b) : ℕ) : ℝ) = ((2 * Q₀ + 1 : ℕ) : ℝ) := by
          push_cast at heq ⊢
          linarith
        have h3 : 2 * (a * b) = 2 * Q₀ + 1 := by exact_mod_cast h2
        omega
      have habs_pos : 0 < |((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)| :=
        lt_of_le_of_ne (abs_nonneg _) hne_abs.symm
      have hlog10_ge :
          |((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)| / (40 * (P' : ℝ)) ≤
            |Real.log (((a : ℝ) * (b : ℝ)) / ((Q₀ : ℝ) + 1 / 2)) / 10| := by
        rw [abs_div, show |(10 : ℝ)| = 10 by norm_num]
        have heq : (|(a : ℝ) * (b : ℝ) - ((Q₀ : ℝ) + 1 / 2)| / (4 * (P' : ℝ))) / 10 =
            |((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)| / (40 * (P' : ℝ)) := by
          push_cast; ring
        rw [← heq]
        exact div_le_div_of_nonneg_right hlog_ge (by norm_num)
      have hden_ge :
          2 * (N : ℝ) * (|((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)| / (40 * (P' : ℝ))) ≤
            2 * (N : ℝ) * |Real.log (((a : ℝ) * (b : ℝ)) / ((Q₀ : ℝ) + 1 / 2)) / 10| :=
        mul_le_mul_of_nonneg_left hlog10_ge (by positivity)
      have hden_pos :
          0 < 2 * (N : ℝ) * (|((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)| / (40 * (P' : ℝ))) := by
        positivity
      calc
        1 / (2 * (N : ℝ) * |Real.log (((a : ℝ) * (b : ℝ)) / ((Q₀ : ℝ) + 1 / 2)) / 10|)
          ≤ 1 / (2 * (N : ℝ) * (|((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)| / (40 * (P' : ℝ)))) :=
              one_div_le_one_div_of_le hden_pos hden_ge
        _ = (20 * (P' : ℝ) / (N : ℝ)) * (1 / |((a * b : ℕ) : ℝ) - ((Q₀ : ℝ) + 1 / 2)|) := by
              field_simp [hN_pos.ne', hP'_pos.ne', habs_pos.ne']; ring
    have h1 := hinv_le P hPP'.le
    have h2 := hinv_le P' le_rfl
    push_cast at h1 h2
    calc
      _ ≤ _ := hbd
      _ ≤ (20 * (P' : ℝ) / (N : ℝ)) * (1 / |((a * b : ℕ) : ℝ) - ((P : ℝ) + 1 / 2)|) +
            (20 * (P' : ℝ) / (N : ℝ)) * (1 / |((a * b : ℕ) : ℝ) - ((P' : ℝ) + 1 / 2)|) := by
            exact add_le_add (by simpa using h1) (by simpa using h2)
      _ = _ := by ring
  set Pairs : Finset (ℕ × ℕ) := Finset.Ico A₁ A₂ ×ˢ Finset.Ico B₁ B₂
  have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈ Finset.Icc 1 (4 * P') := by
    intro p hp
    have hp_m := Finset.mem_product.mp hp
    have ha := Finset.mem_Ico.mp hp_m.1
    have hb := Finset.mem_Ico.mp hp_m.2
    have hhi_nat : p.1 * p.2 ≤ 4 * P' := by
      have h1 : (p.1 : ℝ) * (p.2 : ℝ) ≤ 4 * (P' : ℝ) :=
        (mul_le_mul (by exact_mod_cast ha.2.le) (by exact_mod_cast hb.2.le)
          (by positivity) (by positivity)).trans hhi
      exact_mod_cast h1
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hhi_nat⟩
  have hfib_card : ∀ k ∈ Finset.Icc 1 (4 * P'),
      ((Pairs.filter (fun p ↦ p.1 * p.2 = k)).card : ℝ) ≤
        C_div * (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) := by
    intro k hk
    have hk_i := Finset.mem_Icc.mp hk
    have hinj : ((Pairs.filter (fun p ↦ p.1 * p.2 = k)).card : ℝ) ≤ (k.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1)
        (fun p hp ↦ by
          have hp_f := Finset.mem_filter.mp hp
          exact Nat.mem_divisors.mpr ⟨⟨p.2, hp_f.2.symm⟩, by omega⟩)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have h1 := Finset.mem_filter.mp hp₁
          have h2 := Finset.mem_filter.mp hp₂
          have hp1_pos : 0 < p₁.1 := by
            have := (Finset.mem_Ico.mp (Finset.mem_product.mp h1.1).1).1; omega
          dsimp only at heq
          have heq2 : p₁.2 = p₂.2 := by
            have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [h1.2, ← h2.2, heq]
            exact Nat.mul_left_cancel hp1_pos hmul
          exact Prod.ext heq heq2)
    have hcd := hCdiv k hk_i.1
    have hCdiv_nn : 0 ≤ C_div := by
      have h0 := hCdiv 1 le_rfl
      simp at h0
      linarith
    have hrpow : (k : ℝ) ^ (1 / 4000 : ℝ) ≤ (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk_i.2) (by norm_num)
    exact hinj.trans (hcd.trans (mul_le_mul_of_nonneg_left hrpow hCdiv_nn))
  have hsum_k :
      ∑ k ∈ Finset.Icc 1 (4 * P'),
        (1 / |(k : ℝ) - ((P : ℝ) + 1 / 2)| + 1 / |(k : ℝ) - ((P' : ℝ) + 1 / 2)|) ≤
        8 * (1 + Real.log (4 * (P' : ℝ))) := by
    rw [Finset.sum_add_distrib]
    have s1 := sum_inv_abs_sub_half_Icc_le (Q₀ := P) (M := 4 * P') (by omega) (by omega)
    have s2 := sum_inv_abs_sub_half_Icc_le (Q₀ := P') (M := 4 * P') (by omega) (by omega)
    push_cast at s1 s2
    linarith
  have hCdiv_nn : 0 ≤ C_div := by
    have h0 := hCdiv 1 le_rfl
    simp at h0
    linarith
  calc
    ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
        |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b|
      ≤ ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
          (20 * (P' : ℝ) / (N : ℝ)) *
            (1 / |((a * b : ℕ) : ℝ) - ((P : ℝ) + 1 / 2)| +
             1 / |((a * b : ℕ) : ℝ) - ((P' : ℝ) + 1 / 2)|) :=
          Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hsep_pt a ha b hb
    _ = ∑ p ∈ Pairs,
          (20 * (P' : ℝ) / (N : ℝ)) *
            (1 / |((p.1 * p.2 : ℕ) : ℝ) - ((P : ℝ) + 1 / 2)| +
             1 / |((p.1 * p.2 : ℕ) : ℝ) - ((P' : ℝ) + 1 / 2)|) := by
          dsimp [Pairs]; rw [Finset.sum_product]
    _ = ∑ k ∈ Finset.Icc 1 (4 * P'),
          ∑ _p ∈ Pairs.filter (fun p ↦ p.1 * p.2 = k),
            (20 * (P' : ℝ) / (N : ℝ)) *
              (1 / |(k : ℝ) - ((P : ℝ) + 1 / 2)| + 1 / |(k : ℝ) - ((P' : ℝ) + 1 / 2)|) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ k ∈ Finset.Icc 1 (4 * P'),
          ((Pairs.filter (fun p ↦ p.1 * p.2 = k)).card : ℝ) *
            ((20 * (P' : ℝ) / (N : ℝ)) *
              (1 / |(k : ℝ) - ((P : ℝ) + 1 / 2)| + 1 / |(k : ℝ) - ((P' : ℝ) + 1 / 2)|)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc 1 (4 * P'),
          (C_div * (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ)) *
            ((20 * (P' : ℝ) / (N : ℝ)) *
              (1 / |(k : ℝ) - ((P : ℝ) + 1 / 2)| + 1 / |(k : ℝ) - ((P' : ℝ) + 1 / 2)|)) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hfib_card k hk) (by positivity)
    _ = (C_div * (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ)) * (20 * (P' : ℝ) / (N : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (4 * P'),
            (1 / |(k : ℝ) - ((P : ℝ) + 1 / 2)| + 1 / |(k : ℝ) - ((P' : ℝ) + 1 / 2)|) := by
          simp_rw [← Finset.mul_sum, mul_assoc]
    _ ≤ (C_div * (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ)) * (20 * (P' : ℝ) / (N : ℝ)) *
          (8 * (1 + Real.log (4 * (P' : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
    _ ≤ 640 * C_div * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
          (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ) := by
          have heq : (C_div * (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ)) * (20 * (P' : ℝ) / (N : ℝ)) *
              (8 * (1 + Real.log (4 * (P' : ℝ)))) =
              160 * (C_div * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
                (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ)) := by ring
          have hP'1 : (1 : ℝ) ≤ 4 * (P' : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * P')
          have hlog_nn : 0 ≤ 1 + Real.log (4 * (P' : ℝ)) := by linarith [Real.log_nonneg hP'1]
          have hnn : 0 ≤ C_div * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
              (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ) := by positivity
          rw [heq]
          have h640 : 160 * (C_div * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
              (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ)) ≤
              640 * (C_div * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
                (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ)) := by linarith
          calc
            160 * (C_div * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
                (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ)) ≤ _ := h640
            _ = _ := by ring

private lemma sum_Ico_mul_fiber {A₁ A₂ B₁ B₂ : ℕ} (hA₁ : 1 ≤ A₁) (_hB₁ : 1 ≤ B₁)
    (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂, F a b (a * b)) =
      ∑ m ∈ Finset.Ico (A₁ * B₁) (A₂ * B₂),
        ∑ a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ m ∧ m / a ∈ Finset.Ico B₁ B₂),
          F a (m / a) m := by
  by_cases hA : A₁ < A₂
  · by_cases hB : B₁ < B₂
    · set Pairs : Finset (ℕ × ℕ) := Finset.Ico A₁ A₂ ×ˢ Finset.Ico B₁ B₂
      have hmaps : ∀ p ∈ Pairs, p.1 * p.2 ∈ Finset.Ico (A₁ * B₁) (A₂ * B₂) := by
        intro p hp
        have hp_m := Finset.mem_product.mp hp
        have ha := Finset.mem_Ico.mp hp_m.1
        have hb := Finset.mem_Ico.mp hp_m.2
        exact Finset.mem_Ico.mpr
          ⟨Nat.mul_le_mul ha.1 hb.1, Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.2⟩
      rw [← Finset.sum_product' (s := Finset.Ico A₁ A₂) (t := Finset.Ico B₁ B₂)
        (f := fun a b ↦ F a b (a * b))]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine Finset.sum_bij' (fun p _ ↦ p.1) (fun a _ ↦ (a, m / a)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        have hp_f := Finset.mem_filter.mp hp
        have hp_p := Finset.mem_product.mp hp_f.1
        have hp1_pos : 0 < p.1 := by have := (Finset.mem_Ico.mp hp_p.1).1; omega
        refine Finset.mem_filter.mpr ⟨hp_p.1, ⟨p.2, hp_f.2.symm⟩, ?_⟩
        rw [← hp_f.2, Nat.mul_div_cancel_left p.2 hp1_pos]
        exact hp_p.2
      · intro a ha
        have ha_f := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_f.1, ha_f.2.2⟩,
          Nat.mul_div_cancel' ha_f.2.1⟩
      · intro p hp
        have hp_f := Finset.mem_filter.mp hp
        have hp_p := Finset.mem_product.mp hp_f.1
        have hp1_pos : 0 < p.1 := by have := (Finset.mem_Ico.mp hp_p.1).1; omega
        ext <;> simp [← hp_f.2, Nat.mul_div_cancel_left p.2 hp1_pos]
      · intro a _
        rfl
      · intro p hp
        have hp_f := Finset.mem_filter.mp hp
        have hp_p := Finset.mem_product.mp hp_f.1
        have hp1_pos : 0 < p.1 := by have := (Finset.mem_Ico.mp hp_p.1).1; omega
        rw [← hp_f.2, Nat.mul_div_cancel_left p.2 hp1_pos]
    · have hBeq : Finset.Ico B₁ B₂ = ∅ := Finset.Ico_eq_empty (by omega)
      simp [hBeq]
  · have hAeq : Finset.Ico A₁ A₂ = ∅ := Finset.Ico_eq_empty (by omega)
    simp [hAeq]

private lemma four_var_bilinear_grouped_bound
    {X X₀₁ : ℕ} {C₁ C_div : ℝ}
    {A₁ A₂ B₁ B₂ D₁ D₂ : ℕ} {f_a f_b g₁ g₂ u v : ℕ → ℝ} {C_w : ℝ}
    (hX_ge : X₀₁ ≤ X) (hX1 : 1 ≤ X)
    (hC1 : ∀ (X' : ℕ), X₀₁ ≤ X' →
      ∀ (M₁ M₂ R K₁ K₂ : ℕ) (α β : ℕ → ℝ) (C_a C_b : ℝ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ → 1 ≤ R →
        (M₂ : ℝ) ≤ (X' : ℝ) ^ (375 / 1000 : ℝ) →
        (R : ℝ) ≤ (X' : ℝ) ^ (214 / 1000 : ℝ) →
        (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X' : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_a → 0 ≤ C_b →
        (∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X' : ℝ) ^ (1 / 1000 : ℝ)) →
        (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X' : ℝ) ^ (1 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X' : ℝ)⌋₊ + 1
        |∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              α m * β r *
                ((((Finset.Ioc X' (X' + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                  (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
          C₁ * C_a * C_b * (X' : ℝ) ^ (498 / 1000 : ℝ))
    (hC1_pos : 0 < C₁)
    (hCdiv : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div * (k : ℝ) ^ (1 / 2000 : ℝ))
    (hA₁ : 1 ≤ A₁) (hA₁₂ : A₁ ≤ A₂) (hA₂ : A₂ ≤ 2 * A₁)
    (hB₁ : 1 ≤ B₁) (_hB₁₂ : B₁ ≤ B₂) (hB₂ : B₂ ≤ 2 * B₁)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hBD_hi : (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hAD_hi : (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hABCD_hi : (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCw : 0 ≤ C_w)
    (hfa : ∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hfb : ∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hg₁ : ∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hg₂ : ∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hu : ∀ a, |u a| ≤ 1) (hv : ∀ b, |v b| ≤ 1) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    |∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
        ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
          (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ *
            ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
              (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
      4 * C₁ * (C_div * C_w ^ 2) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
  intro H
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hCdiv_nn : 0 ≤ C_div := by
    have h0 := hCdiv 1 le_rfl
    simp at h0
    linarith
  by_cases hAB_lt : A₁ < A₂ ∧ B₁ < B₂
  · rcases hAB_lt with ⟨hA_lt, hB_lt⟩
    let Δ : ℕ → ℝ := fun k ↦
      (((Finset.Ioc X (X + H)).filter (fun n ↦ k ∣ n)).card : ℝ) - (H : ℝ) / (k : ℝ)
    let α : ℕ → ℝ := fun m ↦
      ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ b ∣ m ∧ m / b ∈ Finset.Ico D₁ (2 * D₁)),
        (v b * f_b b) * g₁ (m / b)
    let β : ℕ → ℝ := fun r ↦
      ∑ a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂)),
        (u a * f_a a) * g₂ (r / a)
    set M₀ : ℕ := B₁ * D₁
    set M_top : ℕ := B₂ * (2 * D₁)
    set R₀ : ℕ := A₁ * D₂
    set R_top : ℕ := A₂ * (2 * D₂)
    have hM0_pos : 1 ≤ M₀ := Nat.mul_pos hB₁ hD₁
    have hR0_pos : 1 ≤ R₀ := Nat.mul_pos hA₁ hD₂
    have hM_lt : M₀ < M_top := Nat.mul_lt_mul_of_lt_of_lt hB_lt (by omega)
    have hR_lt : R₀ < R_top := Nat.mul_lt_mul_of_lt_of_lt hA_lt (by omega)
    have hM_top4 : M_top ≤ 4 * M₀ := by dsimp [M_top, M₀]; nlinarith
    have hR_top4 : R_top ≤ 4 * R₀ := by dsimp [R_top, R₀]; nlinarith
    have hM_top_X : (M_top : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) := by
      dsimp [M_top]; push_cast; exact hBD_hi
    have hR_top_X : (R_top : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
      dsimp [R_top]; push_cast; exact hAD_hi
    have hM_top_le_X : (M_top : ℝ) ≤ (X : ℝ) := hM_top_X.trans (by
      calc (X : ℝ) ^ (375 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    have hR_top_le_X : (R_top : ℝ) ≤ (X : ℝ) := hR_top_X.trans (by
      calc (X : ℝ) ^ (214 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    have hα_bd : ∀ m ∈ Finset.Ico M₀ M_top, |α m| ≤ (C_div * C_w ^ 2) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
      intro m hm
      have hm_i := Finset.mem_Ico.mp hm
      have hm1 : 1 ≤ m := by omega
      have hm_le_X : (m : ℝ) ≤ (X : ℝ) :=
        (by exact_mod_cast hm_i.2.le : (m : ℝ) ≤ (M_top : ℝ)).trans hM_top_le_X
      have hsub : (Finset.Ico B₁ B₂).filter (fun b ↦ b ∣ m ∧ m / b ∈ Finset.Ico D₁ (2 * D₁)) ⊆
          m.divisors := fun b hb ↦ Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hb).2.1, by omega⟩
      have hterm : ∀ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ b ∣ m ∧ m / b ∈ Finset.Ico D₁ (2 * D₁)),
          |(v b * f_b b) * g₁ (m / b)| ≤ C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
        intro b hb
        have hb_f := Finset.mem_filter.mp hb
        have hfb_b := hfb b hb_f.1
        have hg1_b := hg₁ (m / b) hb_f.2.2
        have hvb : |v b * f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ) := by
          rw [abs_mul]
          calc
            |v b| * |f_b b| ≤ 1 * (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) :=
                mul_le_mul (hu b |> fun _ ↦ hv b) hfb_b (abs_nonneg _) (by norm_num)
            _ = _ := one_mul _
        rw [abs_mul]
        calc
          |v b * f_b b| * |g₁ (m / b)| ≤ (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) *
              (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) :=
              mul_le_mul hvb hg1_b (abs_nonneg _) (by positivity)
          _ = C_w ^ 2 * ((X : ℝ) ^ (1 / 4000 : ℝ) * (X : ℝ) ^ (1 / 4000 : ℝ)) := by ring
          _ = C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      calc
        |α m| ≤ ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ b ∣ m ∧ m / b ∈ Finset.Ico D₁ (2 * D₁)),
            |(v b * f_b b) * g₁ (m / b)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ b ∣ m ∧ m / b ∈ Finset.Ico D₁ (2 * D₁)),
              (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) := Finset.sum_le_sum hterm
        _ = (((Finset.Ico B₁ B₂).filter (fun b ↦ b ∣ m ∧ m / b ∈ Finset.Ico D₁ (2 * D₁))).card : ℝ) *
              (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m.divisors.card : ℝ) * (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ (C_div * (m : ℝ) ^ (1 / 2000 : ℝ)) * (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hCdiv m hm1) (by positivity)
        _ ≤ (C_div * (X : ℝ) ^ (1 / 2000 : ℝ)) * (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) := by
              have hm_r : (m : ℝ) ^ (1 / 2000 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hm_le_X (by norm_num)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_r hCdiv_nn) (by positivity)
        _ = (C_div * C_w ^ 2) * ((X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ)) := by ring
        _ = (C_div * C_w ^ 2) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_add hX_pos]
              congr 2; norm_num
    have hβ_bd : ∀ r ∈ Finset.Ico R₀ R_top, |β r| ≤ (C_div * C_w ^ 2) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
      intro r hr
      have hr_i := Finset.mem_Ico.mp hr
      have hr1 : 1 ≤ r := by omega
      have hr_le_X : (r : ℝ) ≤ (X : ℝ) :=
        (by exact_mod_cast hr_i.2.le : (r : ℝ) ≤ (R_top : ℝ)).trans hR_top_le_X
      have hsub : (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂)) ⊆
          r.divisors := fun a ha ↦ Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2.1, by omega⟩
      have hterm : ∀ a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂)),
          |(u a * f_a a) * g₂ (r / a)| ≤ C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
        intro a ha
        have ha_f := Finset.mem_filter.mp ha
        have hfa_a := hfa a ha_f.1
        have hg2_a := hg₂ (r / a) ha_f.2.2
        have hua : |u a * f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ) := by
          rw [abs_mul]
          calc
            |u a| * |f_a a| ≤ 1 * (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) :=
                mul_le_mul (hu a) hfa_a (abs_nonneg _) (by norm_num)
            _ = _ := one_mul _
        rw [abs_mul]
        calc
          |u a * f_a a| * |g₂ (r / a)| ≤ (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) *
              (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) :=
              mul_le_mul hua hg2_a (abs_nonneg _) (by positivity)
          _ = C_w ^ 2 * ((X : ℝ) ^ (1 / 4000 : ℝ) * (X : ℝ) ^ (1 / 4000 : ℝ)) := by ring
          _ = C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
              rw [← Real.rpow_add hX_pos]; congr 2; norm_num
      calc
        |β r| ≤ ∑ a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂)),
            |(u a * f_a a) * g₂ (r / a)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂)),
              (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) := Finset.sum_le_sum hterm
        _ = (((Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂))).card : ℝ) *
              (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r.divisors.card : ℝ) * (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ (C_div * (r : ℝ) ^ (1 / 2000 : ℝ)) * (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hCdiv r hr1) (by positivity)
        _ ≤ (C_div * (X : ℝ) ^ (1 / 2000 : ℝ)) * (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) := by
              have hr_r : (r : ℝ) ^ (1 / 2000 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hr_le_X (by norm_num)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_r hCdiv_nn) (by positivity)
        _ = (C_div * C_w ^ 2) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
              rw [show (C_div * (X : ℝ) ^ (1 / 2000 : ℝ)) * (C_w ^ 2 * (X : ℝ) ^ (1 / 2000 : ℝ)) =
                  (C_div * C_w ^ 2) * ((X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ)) by ring,
                ← Real.rpow_add hX_pos]
              congr 2; norm_num
    have hgroup_eq :
        (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
          ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
            (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
          ∑ m ∈ Finset.Ico M₀ M_top, ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r) := by
      have h1 : ∀ a d₂,
          (∑ b ∈ Finset.Ico B₁ B₂, ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
            (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
            ∑ m ∈ Finset.Ico M₀ M_top,
              α m * ((u a * f_a a) * g₂ d₂ * Δ (m * (a * d₂))) := by
        intro a d₂
        have hfib := sum_Ico_mul_fiber (A₂ := B₂) (B₂ := 2 * D₁) hB₁ hD₁
          (fun b d₁ m ↦ (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (m * (a * d₂)))
        have hcomm :
            (∑ b ∈ Finset.Ico B₁ B₂, ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
              (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
              ∑ b ∈ Finset.Ico B₁ B₂, ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
                (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ ((b * d₁) * (a * d₂)) := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [show a * b * d₁ * d₂ = (b * d₁) * (a * d₂) by ring]
        rw [hcomm, hfib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      calc
        ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
            ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
              (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)
          = ∑ a ∈ Finset.Ico A₁ A₂, ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
              ∑ b ∈ Finset.Ico B₁ B₂, ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
                (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [show (∑ b ∈ Finset.Ico B₁ B₂, ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
                    ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                      (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
                  ∑ b ∈ Finset.Ico B₁ B₂, ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                    ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
                      (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) from
                Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm]
              exact Finset.sum_comm
        _ = ∑ a ∈ Finset.Ico A₁ A₂, ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
              ∑ m ∈ Finset.Ico M₀ M_top, α m * ((u a * f_a a) * g₂ d₂ * Δ (m * (a * d₂))) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ h1 a d₂
        _ = ∑ m ∈ Finset.Ico M₀ M_top,
              ∑ a ∈ Finset.Ico A₁ A₂, ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                α m * ((u a * f_a a) * g₂ d₂ * Δ (m * (a * d₂))) := by
              rw [show (∑ a ∈ Finset.Ico A₁ A₂, ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                    ∑ m ∈ Finset.Ico M₀ M_top, α m * ((u a * f_a a) * g₂ d₂ * Δ (m * (a * d₂)))) =
                  ∑ a ∈ Finset.Ico A₁ A₂, ∑ m ∈ Finset.Ico M₀ M_top,
                    ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂), α m * ((u a * f_a a) * g₂ d₂ * Δ (m * (a * d₂))) from
                Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
              exact Finset.sum_comm
        _ = ∑ m ∈ Finset.Ico M₀ M_top, ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [sum_Ico_mul_fiber hA₁ hD₂
                (fun a d₂ r ↦ α m * ((u a * f_a a) * g₂ d₂ * Δ (m * r)))]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [β]
              have hfactor :
                  (∑ a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂)),
                    α m * ((u a * f_a a) * g₂ (r / a) * Δ (m * r))) =
                    α m * (∑ a ∈ (Finset.Ico A₁ A₂).filter (fun a ↦ a ∣ r ∧ r / a ∈ Finset.Ico D₂ (2 * D₂)),
                      u a * f_a a * g₂ (r / a)) * Δ (m * r) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ by ring
              exact hfactor
    change |∑ a ∈ Finset.Ico A₁ A₂, _| ≤ _
    rw [hgroup_eq]
    let β' : ℕ → ℝ := fun r ↦ if r < R_top then β r else 0
    have hβ'_bd : ∀ R' : ℕ, R₀ ≤ R' →
        ∀ r ∈ Finset.Ico R' (2 * R'), |β' r| ≤ (C_div * C_w ^ 2) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
      intro R' hR' r hr
      have hr0 : R₀ ≤ r := hR'.trans (Finset.mem_Ico.mp hr).1
      dsimp [β']
      split_ifs with hlt
      · exact hβ_bd r (Finset.mem_Ico.mpr ⟨hr0, hlt⟩)
      · rw [abs_zero]; positivity
    have hblock_bd : ∀ M₁' M₂' R' : ℕ,
        M₀ ≤ M₁' → M₁' ≤ M₂' → M₂' ≤ 2 * M₁' → M₁' ≤ 2 * M₀ → M₂' ≤ M_top →
        R₀ ≤ R' → R' ≤ 2 * R₀ →
        |∑ m ∈ Finset.Ico M₁' M₂', ∑ r ∈ Finset.Ico R' (2 * R'), α m * β' r * Δ (m * r)| ≤
          C₁ * (C_div * C_w ^ 2) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      intro M₁' M₂' R' hM1'0 hM12' hM21' hM1'2 hM2'top hR'0 hR'20
      set K₂ : ℕ := M_top * (4 * R₀) + 1
      have hfilt_eq :
          (∑ m ∈ Finset.Ico M₁' M₂', ∑ r ∈ Finset.Ico R' (2 * R'), α m * β' r * Δ (m * r)) =
            ∑ m ∈ Finset.Ico M₁' M₂',
              ∑ r ∈ (Finset.Ico R' (2 * R')).filter (fun r ↦ 0 < m * r ∧ m * r ≤ K₂),
                α m * β' r * Δ (m * r) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_i := Finset.mem_Ico.mp hm
        rw [Finset.filter_true_of_mem]
        intro r hr
        have hr_i := Finset.mem_Ico.mp hr
        have hm_pos : 1 ≤ m := by omega
        have hr_pos : 1 ≤ r := by omega
        refine ⟨Nat.mul_pos hm_pos hr_pos, ?_⟩
        have hm_le : m ≤ M_top := hm_i.2.le.trans hM2'top
        have hr_le : r ≤ 4 * R₀ := hr_i.2.le.trans (by omega)
        calc m * r ≤ M_top * (4 * R₀) := Nat.mul_le_mul hm_le hr_le
          _ ≤ K₂ := by omega
      rw [hfilt_eq]
      have hM1'_pos : 1 ≤ M₁' := by omega
      have hR'_pos : 1 ≤ R' := by omega
      have hM2'_X : (M₂' : ℝ) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) :=
        (by exact_mod_cast hM2'top : (M₂' : ℝ) ≤ (M_top : ℝ)).trans hM_top_X
      have hR'_X : (R' : ℝ) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) := by
        have h1 : (R' : ℝ) ≤ (2 * R₀ : ℕ) := by exact_mod_cast hR'20
        have h2 : ((2 * R₀ : ℕ) : ℝ) ≤ (R_top : ℝ) := by
          dsimp [R₀, R_top]; push_cast
          have hA : (A₁ : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hA₁₂
          nlinarith [show (0 : ℝ) ≤ (D₂ : ℝ) by positivity]
        exact (h1.trans h2).trans hR_top_X
      have hMR'_X : (M₁' : ℝ) * (R' : ℝ) ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
        have hm_le : (M₁' : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM1'2
        have hr_le : (R' : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hR'20
        have hm0 : (M₀ : ℝ) = (B₁ : ℝ) * (D₁ : ℝ) := by dsimp [M₀]; push_cast; ring
        have hr0 : (R₀ : ℝ) = (A₁ : ℝ) * (D₂ : ℝ) := by dsimp [R₀]; push_cast; ring
        calc
          (M₁' : ℝ) * (R' : ℝ) ≤ (2 * (M₀ : ℝ)) * (2 * (R₀ : ℝ)) :=
              mul_le_mul hm_le hr_le (by positivity) (by positivity)
          _ = 4 * ((A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ)) := by rw [hm0, hr0]; ring
          _ ≤ 4 * (X : ℝ) ^ (586 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hABCD_hi (by norm_num)
      have hbd := hC1 X hX_ge M₁' M₂' R' 0 K₂ α β' (C_div * C_w ^ 2) (C_div * C_w ^ 2)
        hM1'_pos hM12' hM21' hR'_pos hM2'_X hR'_X hMR'_X (by positivity) (by positivity)
        (fun m hm ↦ hα_bd m (Finset.mem_Ico.mpr ⟨hM1'0.trans (Finset.mem_Ico.mp hm).1,
          (Finset.mem_Ico.mp hm).2.trans_le hM2'top⟩))
        (hβ'_bd R' hR'0)
      calc
        _ ≤ C₁ * (C_div * C_w ^ 2) * (C_div * C_w ^ 2) * (X : ℝ) ^ (498 / 1000 : ℝ) := hbd
        _ = C₁ * (C_div * C_w ^ 2) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by ring
    have hrect_bd : ∀ M₁' M₂' : ℕ,
        M₀ ≤ M₁' → M₁' ≤ M₂' → M₂' ≤ 2 * M₁' → M₁' ≤ 2 * M₀ → M₂' ≤ M_top →
        |∑ m ∈ Finset.Ico M₁' M₂', ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r)| ≤
          2 * C₁ * (C_div * C_w ^ 2) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      intro M₁' M₂' hM1'0 hM12' hM21' hM1'2 hM2'top
      by_cases hR_split : R_top ≤ 2 * R₀
      · have hsum_r_eq : ∀ m,
            (∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r)) =
              ∑ r ∈ Finset.Ico R₀ (2 * R₀), α m * β' r * Δ (m * r) := by
          intro m
          rw [← Finset.sum_Ico_consecutive (fun r ↦ α m * β' r * Δ (m * r)) hR_lt.le hR_split]
          have hzero_top : ∑ r ∈ Finset.Ico R_top (2 * R₀), α m * β' r * Δ (m * r) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              have hr_ge : R_top ≤ r := (Finset.mem_Ico.mp hr).1
              simp [β', not_lt.mpr hr_ge]
          rw [hzero_top, add_zero]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp [β', (Finset.mem_Ico.mp hr).2]
        simp_rw [hsum_r_eq]
        have hb := hblock_bd M₁' M₂' R₀ hM1'0 hM12' hM21' hM1'2 hM2'top le_rfl (by omega)
        have hnn : 0 ≤ C₁ * (C_div * C_w ^ 2) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by positivity
        linarith
      · have h2R_lt : 2 * R₀ < R_top := Nat.lt_of_not_le hR_split
        have hsum_r_eq : ∀ m,
            (∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r)) =
              (∑ r ∈ Finset.Ico R₀ (2 * R₀), α m * β' r * Δ (m * r)) +
                (∑ r ∈ Finset.Ico (2 * R₀) (4 * R₀), α m * β' r * Δ (m * r)) := by
          intro m
          symm
          calc
            ∑ r ∈ Finset.Ico R₀ (2 * R₀), α m * β' r * Δ (m * r) +
                ∑ r ∈ Finset.Ico (2 * R₀) (4 * R₀), α m * β' r * Δ (m * r)
              = ∑ r ∈ Finset.Ico R₀ (4 * R₀), α m * β' r * Δ (m * r) :=
                  Finset.sum_Ico_consecutive (fun r ↦ α m * β' r * Δ (m * r))
                    (by omega : R₀ ≤ 2 * R₀) (by omega : 2 * R₀ ≤ 4 * R₀)
            _ = ∑ r ∈ Finset.Ico R₀ R_top, α m * β' r * Δ (m * r) +
                  ∑ r ∈ Finset.Ico R_top (4 * R₀), α m * β' r * Δ (m * r) :=
                  (Finset.sum_Ico_consecutive (fun r ↦ α m * β' r * Δ (m * r))
                    hR_lt.le hR_top4).symm
            _ = ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r) := by
                  have hzero_top : ∑ r ∈ Finset.Ico R_top (4 * R₀), α m * β' r * Δ (m * r) = 0 :=
                    Finset.sum_eq_zero fun r hr ↦ by
                      have hr_ge : R_top ≤ r := (Finset.mem_Ico.mp hr).1
                      simp [β', not_lt.mpr hr_ge]
                  rw [hzero_top, add_zero]
                  refine Finset.sum_congr rfl fun r hr ↦ ?_
                  simp [β', (Finset.mem_Ico.mp hr).2]
        simp_rw [hsum_r_eq, Finset.sum_add_distrib]
        have hb1 := hblock_bd M₁' M₂' R₀ hM1'0 hM12' hM21' hM1'2 hM2'top le_rfl (by omega)
        have hb2 := hblock_bd M₁' M₂' (2 * R₀) hM1'0 hM12' hM21' hM1'2 hM2'top (by omega) le_rfl
        rw [show 2 * (2 * R₀) = 4 * R₀ by ring] at hb2
        exact (abs_add_le _ _).trans (by linarith)
    set M_mid : ℕ := min M_top (2 * M₀)
    have hsplit_M :
        (∑ m ∈ Finset.Ico M₀ M_top, ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r)) =
          (∑ m ∈ Finset.Ico M₀ M_mid, ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r)) +
            (∑ m ∈ Finset.Ico M_mid M_top, ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r)) :=
      (Finset.sum_Ico_consecutive _ (le_min hM_lt.le (by omega)) (min_le_left _ _)).symm
    rw [hsplit_M]
    have hblk1 := hrect_bd M₀ M_mid le_rfl (le_min hM_lt.le (by omega)) (min_le_right _ _)
      (by omega) (min_le_left _ _)
    have hblk2 :
        |∑ m ∈ Finset.Ico M_mid M_top, ∑ r ∈ Finset.Ico R₀ R_top, α m * β r * Δ (m * r)| ≤
          2 * C₁ * (C_div * C_w ^ 2) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
      by_cases hM_case : M_top ≤ 2 * M₀
      · have hmid : M_mid = M_top := min_eq_left hM_case
        rw [hmid, Finset.Ico_self, Finset.sum_empty, abs_zero]
        positivity
      · have h2M_lt : 2 * M₀ < M_top := Nat.lt_of_not_le hM_case
        have hmid : M_mid = 2 * M₀ := min_eq_right h2M_lt.le
        rw [hmid]
        exact hrect_bd (2 * M₀) M_top (by omega) h2M_lt.le (by omega) le_rfl le_rfl
    exact (abs_add_le _ _).trans (by linarith)
  · have hzero :
        (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
          ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
            (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ *
              ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))) = 0 := by
      rcases not_and_or.mp hAB_lt with hA_le | hB_le
      · have hAeq : Finset.Ico A₁ A₂ = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hAeq]
      · have hBeq : Finset.Ico B₁ B₂ = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hBeq]
    rw [hzero, abs_zero]
    positivity

private lemma cross_interval_total_err_bound
    {X P P' A₁ A₂ B₁ B₂ D₁ D₂ N : ℕ} {f_a f_b g₁ g₂ : ℕ → ℝ} {C_w C_div1 : ℝ}
    (hX10000 : 10000 ≤ X)
    (hN1 : 1 ≤ N) (hN_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (12 / 100 : ℝ) ≤ (N : ℝ))
    (hP : 1 ≤ P) (hPP' : P < P') (hP'2P : P' ≤ 2 * P)
    (hA₁ : 1 ≤ A₁) (hA_lt : A₁ < A₂) (hB₁ : 1 ≤ B₁) (hB_lt : B₁ < B₂)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hlo : (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ))
    (hhi : (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ))
    (hABCD_hi : (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCw : 0 ≤ C_w)
    (hCdiv1_ge1 : 1 ≤ C_div1)
    (hCdiv1 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div1 * (k : ℝ) ^ (1 / 4000 : ℝ))
    (hfa : ∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hfb : ∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hg₁ : ∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hg₂ : ∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    |∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
      ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
        ((if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b) *
          (f_a a * f_b b * g₁ d₁ * g₂ d₂ *
            ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
              (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ)))| ≤
      10 ^ 11 * C_div1 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
  intro H
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_ge10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
  have h1logX_2000 : 1 + Real.log (X : ℝ) ≤ 4000 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
    have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by linarith
      have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) h4
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [half_le_log_two]
    have hinv := log_le_inv_mul_rpow hX_ge1 (by norm_num : (0 : ℝ) < 1 / 2000)
    linarith
  let Δ : ℕ → ℝ := fun k ↦
    (((Finset.Ioc X (X + H)).filter (fun n ↦ k ∣ n)).card : ℝ) - (H : ℝ) / (k : ℝ)
  have htri :
      |∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
        ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
          ((if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b) *
            (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))| ≤
        ((D₁ : ℝ) * (D₂ : ℝ)) * (C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ)) *
          ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
            |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| := by
    have h1 :
        |∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
          ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
            ((if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b) *
              (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))| ≤
          ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
            ∑ _d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ _d₂ ∈ Finset.Ico D₂ (2 * D₂),
              |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| *
                (C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ ↦ ?_)
      have ha_pos : 1 ≤ a := hA₁.trans (Finset.mem_Ico.mp ha).1
      have hb_pos : 1 ≤ b := hB₁.trans (Finset.mem_Ico.mp hb).1
      have hd1_pos : 1 ≤ d₁ := hD₁.trans (Finset.mem_Ico.mp hd₁).1
      have hd2_pos : 1 ≤ d₂ := hD₂.trans (Finset.mem_Ico.mp hd₂).1
      have hdisc := abs_card_Ioc_dvd_sub_le X H (a * b * d₁ * d₂)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_pos hb_pos) hd1_pos) hd2_pos)
      have hw4 : |f_a a * f_b b * g₁ d₁ * g₂ d₂| ≤ C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul]
        calc
          |f_a a| * |f_b b| * |g₁ d₁| * |g₂ d₂|
            ≤ (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) * (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) *
                (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) * (C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) :=
                mul_le_mul (mul_le_mul (mul_le_mul (hfa a ha) (hfb b hb) (abs_nonneg _) (by positivity))
                  (hg₁ d₁ hd₁) (by positivity) (by positivity)) (hg₂ d₂ hd₂) (by positivity) (by positivity)
          _ = C_w ^ 4 * (((X : ℝ) ^ (1 / 4000 : ℝ) * (X : ℝ) ^ (1 / 4000 : ℝ)) *
                ((X : ℝ) ^ (1 / 4000 : ℝ) * (X : ℝ) ^ (1 / 4000 : ℝ))) := by ring
          _ = C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ) := by
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 2; norm_num
      rw [abs_mul, abs_mul]
      calc
        |_| * (|f_a a * f_b b * g₁ d₁ * g₂ d₂| * |Δ (a * b * d₁ * d₂)|)
          ≤ |_| * (C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hw4 hdisc (abs_nonneg _) (by positivity))
                (abs_nonneg _)
        _ = _ := by ring
    refine h1.trans ?_
    have hconst_d : ∀ a b : ℕ,
        (∑ _d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ _d₂ ∈ Finset.Ico D₂ (2 * D₂),
          |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| *
            (C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ))) =
          ((D₁ : ℝ) * (D₂ : ℝ)) * (C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ)) *
            |(if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b| := by
      intro a b
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [show 2 * D₁ - D₁ = D₁ by omega, show 2 * D₂ - D₂ = D₂ by omega]
      ring
    simp_rw [hconst_d, ← Finset.mul_sum]
    exact le_rfl
  have happ := cross_interval_approx_err_bound hN1 hP hPP' hP'2P hA₁ hA_lt hB₁ hB_lt hlo hhi hCdiv1
  have hP'_le_AB : (P' : ℝ) ≤ 8 * ((A₁ : ℝ) * (B₁ : ℝ)) := by
    have h1 : (P' : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hP'2P
    linarith
  have hDDP_le : (D₁ : ℝ) * (D₂ : ℝ) * (P' : ℝ) ≤ 8 * (X : ℝ) ^ (586 / 1000 : ℝ) := by
    calc
      (D₁ : ℝ) * (D₂ : ℝ) * (P' : ℝ)
        ≤ (D₁ : ℝ) * (D₂ : ℝ) * (8 * ((A₁ : ℝ) * (B₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left hP'_le_AB (by positivity)
      _ = 8 * ((A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ)) := by ring
      _ ≤ 8 * (X : ℝ) ^ (586 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hABCD_hi (by norm_num)
  have hP'_le_X : 4 * (P' : ℝ) ≤ 32 * (X : ℝ) := by
    have h1 : (A₁ : ℝ) * (B₁ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) := by
      have hd12 : (1 : ℝ) ≤ (D₁ : ℝ) * (D₂ : ℝ) := by
        have : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
        have : (1 : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast hD₂
        nlinarith
      nlinarith [show 0 ≤ (A₁ : ℝ) * (B₁ : ℝ) by positivity]
    have h2 : (X : ℝ) ^ (586 / 1000 : ℝ) ≤ (X : ℝ) := by
      calc (X : ℝ) ^ (586 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    linarith
  have hlog4P'_bd : 1 + Real.log (4 * (P' : ℝ)) ≤ 10 ^ 5 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
    have hP'1 : (1 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast (by omega : 1 ≤ P')
    have h4P_pos : (0 : ℝ) < 4 * (P' : ℝ) := by linarith
    have h32 : Real.log (32 * (X : ℝ)) = Real.log 32 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) hX_pos.ne'
    have hlog32 : Real.log (32 : ℝ) ≤ 32 := Real.log_le_self (by norm_num)
    have hl := Real.log_le_log h4P_pos hP'_le_X
    have h1X : 1 ≤ (X : ℝ) ^ (1 / 2000 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    linarith
  have hr4P'_bd : (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) ≤ 32 * (X : ℝ) ^ (1 / 4000 : ℝ) := by
    calc
      (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) ≤ (32 * (X : ℝ)) ^ (1 / 4000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hP'_le_X (by norm_num)
      _ = (32 : ℝ) ^ (1 / 4000 : ℝ) * (X : ℝ) ^ (1 / 4000 : ℝ) :=
          Real.mul_rpow (by norm_num) hX_pos.le
      _ ≤ 32 * (X : ℝ) ^ (1 / 4000 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (32 : ℝ) ^ (1 / 4000 : ℝ) ≤ (32 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 32 := Real.rpow_one 32
  have hdiv_N :
      640 * C_div1 * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
          (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) / (N : ℝ) ≤
        640 * C_div1 * (P' : ℝ) * (10 ^ 5 * (X : ℝ) ^ (1 / 2000 : ℝ)) *
          (32 * (X : ℝ) ^ (1 / 4000 : ℝ)) / ((1 / 2 : ℝ) * (X : ℝ) ^ (12 / 100 : ℝ)) := by
    have hlog4_nn : 0 ≤ 1 + Real.log (4 * (P' : ℝ)) := by
      have : (1 : ℝ) ≤ 4 * (P' : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * P')
      linarith [Real.log_nonneg this]
    have hnum_nn : 0 ≤ 640 * C_div1 * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
        (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) := by
      have : 0 ≤ C_div1 := by linarith
      positivity
    have hmul_num :
        640 * C_div1 * (P' : ℝ) * (1 + Real.log (4 * (P' : ℝ))) *
            (4 * (P' : ℝ)) ^ (1 / 4000 : ℝ) ≤
          640 * C_div1 * (P' : ℝ) * (10 ^ 5 * (X : ℝ) ^ (1 / 2000 : ℝ)) *
            (32 * (X : ℝ) ^ (1 / 4000 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog4P'_bd (by positivity)) hr4P'_bd
        (by positivity) (by positivity)
    exact div_le_div_nonneg hnum_nn hmul_num (by positivity) hN_ge
  have hrpow_err :
      (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (586 / 1000 : ℝ) *
          (X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 4000 : ℝ) / (X : ℝ) ^ (12 / 100 : ℝ) ≤
        (X : ℝ) ^ (4985 / 10000 : ℝ) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
      ← Real.rpow_sub hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  calc
    |∑ a ∈ Finset.Ico A₁ A₂, _| ≤ _ := htri
    _ ≤ ((D₁ : ℝ) * (D₂ : ℝ)) * (C_w ^ 4 * (X : ℝ) ^ (1 / 1000 : ℝ)) *
          (640 * C_div1 * (P' : ℝ) * (10 ^ 5 * (X : ℝ) ^ (1 / 2000 : ℝ)) *
            (32 * (X : ℝ) ^ (1 / 4000 : ℝ)) / ((1 / 2 : ℝ) * (X : ℝ) ^ (12 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (happ.trans hdiv_N) (by positivity)
    _ = 4096 * 10 ^ 6 * C_div1 * C_w ^ 4 * ((D₁ : ℝ) * (D₂ : ℝ) * (P' : ℝ)) *
          ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ) *
            (X : ℝ) ^ (1 / 4000 : ℝ) / (X : ℝ) ^ (12 / 100 : ℝ)) := by ring
    _ ≤ 4096 * 10 ^ 6 * C_div1 * C_w ^ 4 * (8 * (X : ℝ) ^ (586 / 1000 : ℝ)) *
          ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ) *
            (X : ℝ) ^ (1 / 4000 : ℝ) / (X : ℝ) ^ (12 / 100 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDDP_le (by positivity))
            (by positivity)
    _ = 32768 * 10 ^ 6 * C_div1 * C_w ^ 4 *
          ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (586 / 1000 : ℝ) *
            (X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (1 / 4000 : ℝ) / (X : ℝ) ^ (12 / 100 : ℝ)) := by ring
    _ ≤ 32768 * 10 ^ 6 * C_div1 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_err (by positivity)
    _ = (32768 * 10 ^ 6 : ℝ) * (C_div1 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) := by ring
    _ ≤ (10 ^ 11 : ℝ) * (C_div1 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 10 ^ 11 * C_div1 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by ring

private lemma cross_interval_sep_main_bound
    {X X₀₁ P P' A₁ A₂ B₁ B₂ D₁ D₂ N : ℕ} {f_a f_b g₁ g₂ : ℕ → ℝ} {C_w C₁ C_div2 : ℝ}
    (hX10000 : 10000 ≤ X) (hXX01 : X₀₁ ≤ X)
    (hC1 : ∀ (X' : ℕ), X₀₁ ≤ X' →
      ∀ (M₁ M₂ R K₁ K₂ : ℕ) (α β : ℕ → ℝ) (C_a C_b : ℝ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ → 1 ≤ R →
        (M₂ : ℝ) ≤ (X' : ℝ) ^ (375 / 1000 : ℝ) →
        (R : ℝ) ≤ (X' : ℝ) ^ (214 / 1000 : ℝ) →
        (M₁ : ℝ) * (R : ℝ) ≤ 4 * (X' : ℝ) ^ (586 / 1000 : ℝ) →
        0 ≤ C_a → 0 ≤ C_b →
        (∀ m ∈ Finset.Ico M₁ M₂, |α m| ≤ C_a * (X' : ℝ) ^ (1 / 1000 : ℝ)) →
        (∀ r ∈ Finset.Ico R (2 * R), |β r| ≤ C_b * (X' : ℝ) ^ (1 / 1000 : ℝ)) →
        let H : ℕ := ⌊2 * Real.sqrt (X' : ℝ)⌋₊ + 1
        |∑ m ∈ Finset.Ico M₁ M₂,
            ∑ r ∈ (Finset.Ico R (2 * R)).filter (fun r ↦ K₁ < m * r ∧ m * r ≤ K₂),
              α m * β r *
                ((((Finset.Ioc X' (X' + H)).filter (fun n ↦ m * r ∣ n)).card : ℝ) -
                  (H : ℝ) / ((m * r : ℕ) : ℝ))| ≤
          C₁ * C_a * C_b * (X' : ℝ) ^ (498 / 1000 : ℝ))
    (hC1_pos : 0 < C₁)
    (hCdiv2 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ C_div2 * (k : ℝ) ^ (1 / 2000 : ℝ))
    (hN1 : 1 ≤ N) (hN_le : (N : ℝ) ≤ (X : ℝ) ^ (12 / 100 : ℝ))
    (hP : 1 ≤ P) (hPP' : P < P') (hP'2P : P' ≤ 2 * P)
    (hA₁ : 1 ≤ A₁) (hA₁₂ : A₁ ≤ A₂) (hA₂ : A₂ ≤ 2 * A₁)
    (hB₁ : 1 ≤ B₁) (hB₁₂ : B₁ ≤ B₂) (hB₂ : B₂ ≤ 2 * B₁)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hBD_hi : (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ))
    (hAD_hi : (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ))
    (hABCD_hi : (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ))
    (hCw : 0 ≤ C_w)
    (hfa : ∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hfb : ∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hg₁ : ∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ))
    (hg₂ : ∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) :
    let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
    |∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
      ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
        sepLogIntervalApprox N P P' a b *
          (f_a a * f_b b * g₁ d₁ * g₂ d₂ *
            ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
              (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ)))| ≤
      10 ^ 6 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
  intro H
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_ge10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
  have h1logX_2000 : 1 + Real.log (X : ℝ) ≤ 4000 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
    have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by linarith
      have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) h4
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [half_le_log_two]
    have hinv := log_le_inv_mul_rpow hX_ge1 (by norm_num : (0 : ℝ) < 1 / 2000)
    linarith
  let Δ : ℕ → ℝ := fun k ↦
    (((Finset.Ioc X (X + H)).filter (fun n ↦ k ∣ n)).card : ℝ) - (H : ℝ) / (k : ℝ)
  let T : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun u v ↦
    ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
      ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
        (u a * f_a a) * (v b * f_b b) * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)
  have hT_bd : ∀ u v : ℕ → ℝ, (∀ a, |u a| ≤ 1) → (∀ b, |v b| ≤ 1) →
      |T u v| ≤ 4 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
    intro u v hu hv
    have hb := four_var_bilinear_grouped_bound hXX01 hX1 hC1 hC1_pos hCdiv2
      hA₁ hA₁₂ hA₂ hB₁ hB₁₂ hB₂ hD₁ hD₂ hBD_hi hAD_hi hABCD_hi hCw hfa hfb hg₁ hg₂ hu hv
    dsimp [T, Δ, H]
    calc
      _ ≤ 4 * C₁ * (C_div2 * C_w ^ 2) ^ 2 * (X : ℝ) ^ (498 / 1000 : ℝ) := hb
      _ = 4 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ) := by ring
  let c₀ : ℝ := Real.log (((P' : ℝ) + 1 / 2) / ((P : ℝ) + 1 / 2)) / 10
  let u₁ : ℕ → ℕ → ℝ := fun k a ↦ Real.sin ((Real.pi * (k : ℝ) / 5) * Real.log (a : ℝ))
  let v₁ : ℕ → ℕ → ℝ := fun k b ↦
    Real.cos ((Real.pi * (k : ℝ) / 5) * (Real.log (b : ℝ) - Real.log ((P : ℝ) + 1 / 2)))
  let u₂ : ℕ → ℕ → ℝ := fun k a ↦ Real.cos ((Real.pi * (k : ℝ) / 5) * Real.log (a : ℝ))
  let v₂ : ℕ → ℕ → ℝ := fun k b ↦
    Real.sin ((Real.pi * (k : ℝ) / 5) * (Real.log (b : ℝ) - Real.log ((P : ℝ) + 1 / 2)))
  let v₃ : ℕ → ℕ → ℝ := fun k b ↦
    Real.cos ((Real.pi * (k : ℝ) / 5) * (Real.log (b : ℝ) - Real.log ((P' : ℝ) + 1 / 2)))
  let v₄ : ℕ → ℕ → ℝ := fun k b ↦
    Real.sin ((Real.pi * (k : ℝ) / 5) * (Real.log (b : ℝ) - Real.log ((P' : ℝ) + 1 / 2)))
  have hc0_bd : |c₀| ≤ 1 := by
    have hP12 : (0 : ℝ) < (P : ℝ) + 1 / 2 := by positivity
    have hratio_ge : 1 ≤ ((P' : ℝ) + 1 / 2) / ((P : ℝ) + 1 / 2) := by
      rw [one_le_div hP12]
      have : (P : ℝ) ≤ (P' : ℝ) := by exact_mod_cast hPP'.le
      linarith
    have hratio_le : ((P' : ℝ) + 1 / 2) / ((P : ℝ) + 1 / 2) ≤ 2 := by
      rw [div_le_iff₀ hP12]
      have : (P' : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hP'2P
      linarith
    have hlog_nn : 0 ≤ Real.log (((P' : ℝ) + 1 / 2) / ((P : ℝ) + 1 / 2)) :=
      Real.log_nonneg hratio_ge
    have hlog_le : Real.log (((P' : ℝ) + 1 / 2) / ((P : ℝ) + 1 / 2)) ≤ 2 :=
      (Real.log_le_self (by positivity)).trans hratio_le
    dsimp [c₀]
    rw [abs_div, abs_of_nonneg hlog_nn, show |(10 : ℝ)| = 10 by norm_num]
    linarith
  have hsep_pt_eq : ∀ a ∈ Finset.Ico A₁ A₂, ∀ b ∈ Finset.Ico B₁ B₂,
      sepLogIntervalApprox N P P' a b =
        c₀ + (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
          ((u₁ k a * v₁ k b + u₂ k a * v₂ k b) - (u₁ k a * v₃ k b + u₂ k a * v₄ k b)) := by
    intro a ha b hb
    have ha1 : 1 ≤ a := hA₁.trans (Finset.mem_Ico.mp ha).1
    have hb1 : 1 ≤ b := hB₁.trans (Finset.mem_Ico.mp hb).1
    have hf1 := truncSawtooth_and_sepLogIntervalApprox_bounds.2.2 N a b ((P : ℝ) + 1 / 2)
      ha1 hb1 (by positivity)
    have hf2 := truncSawtooth_and_sepLogIntervalApprox_bounds.2.2 N a b ((P' : ℝ) + 1 / 2)
      ha1 hb1 (by positivity)
    rw [sepLogIntervalApprox, hf1, hf2]
    dsimp [c₀, u₁, v₁, u₂, v₂, v₃, v₄]
    rw [add_sub_assoc, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_sep_eq :
      (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
        ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
          sepLogIntervalApprox N P P' a b *
            (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))) =
        c₀ * T (fun _ ↦ 1) (fun _ ↦ 1) +
          (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
            (T (u₁ k) (v₁ k) + T (u₂ k) (v₂ k) - T (u₁ k) (v₃ k) - T (u₂ k) (v₄ k)) := by
    let W : ℕ → ℕ → ℝ := fun a b ↦
      ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
        f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)
    have hW_T : ∀ u v : ℕ → ℝ,
        T u v = ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂, (u a * v b) * W a b := by
      intro u v
      dsimp [T, W]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
    have hLHS_W :
        (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
          ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
            sepLogIntervalApprox N P P' a b *
              (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))) =
          ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
            (c₀ + (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
              ((u₁ k a * v₁ k b + u₂ k a * v₂ k b) -
                (u₁ k a * v₃ k b + u₂ k a * v₄ k b))) * W a b := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hsep_pt_eq a ha b hb]
      dsimp [W]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
    rw [hLHS_W]
    have hterm_ab : ∀ a b : ℕ,
        (c₀ + (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
          ((u₁ k a * v₁ k b + u₂ k a * v₂ k b) -
            (u₁ k a * v₃ k b + u₂ k a * v₄ k b))) * W a b =
          c₀ * ((1 * 1) * W a b) +
            (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
              (((u₁ k a * v₁ k b) * W a b + (u₂ k a * v₂ k b) * W a b) -
                (u₁ k a * v₃ k b) * W a b - (u₂ k a * v₄ k b) * W a b) := by
      intro a b
      rw [add_mul, mul_assoc (1 / Real.pi)]
      congr 1
      · ring
      · congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hterm_ab, Finset.sum_add_distrib]
    congr 1
    · rw [hW_T (fun _ ↦ 1) (fun _ ↦ 1)]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
    · rw [show (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
          (1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
            (((u₁ k a * v₁ k b) * W a b + (u₂ k a * v₂ k b) * W a b) -
              (u₁ k a * v₃ k b) * W a b - (u₂ k a * v₄ k b) * W a b)) =
          (1 / Real.pi) * ∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
            ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
              (((u₁ k a * v₁ k b) * W a b + (u₂ k a * v₂ k b) * W a b) -
                (u₁ k a * v₃ k b) * W a b - (u₂ k a * v₄ k b) * W a b) by
        conv_rhs =>
          rw [Finset.mul_sum]
          arg 2; ext a
          rw [Finset.mul_sum]]
      congr 1
      have hswap_b : ∀ a : ℕ,
          (∑ b ∈ Finset.Ico B₁ B₂, ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
            (((u₁ k a * v₁ k b) * W a b + (u₂ k a * v₂ k b) * W a b) -
              (u₁ k a * v₃ k b) * W a b - (u₂ k a * v₄ k b) * W a b)) =
            ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
              ∑ b ∈ Finset.Ico B₁ B₂,
                (((u₁ k a * v₁ k b) * W a b + (u₂ k a * v₂ k b) * W a b) -
                  (u₁ k a * v₃ k b) * W a b - (u₂ k a * v₄ k b) * W a b) := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
      simp_rw [hswap_b]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hW_T]
  rw [hsum_sep_eq]
  have hpi_inv : 0 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 1 := by
    have hpi_gt : (1 : ℝ) < Real.pi := lt_of_lt_of_le (by norm_num) Real.two_le_pi
    exact ⟨by positivity, div_le_one_of_le₀ hpi_gt.le (by positivity)⟩
  have hconst_bd :
      |c₀ * T (fun _ ↦ 1) (fun _ ↦ 1)| ≤
        4 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
    rw [abs_mul]
    calc
      |c₀| * |T (fun _ ↦ 1) (fun _ ↦ 1)|
        ≤ 1 * (4 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ)) :=
            mul_le_mul hc0_bd (hT_bd _ _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num))
              (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hharm_k : ∀ k : ℕ,
      |T (u₁ k) (v₁ k) + T (u₂ k) (v₂ k) - T (u₁ k) (v₃ k) - T (u₂ k) (v₄ k)| ≤
        16 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ) := by
    intro k
    have h1 := hT_bd (u₁ k) (v₁ k) (fun a ↦ Real.abs_sin_le_one _) (fun b ↦ Real.abs_cos_le_one _)
    have h2 := hT_bd (u₂ k) (v₂ k) (fun a ↦ Real.abs_cos_le_one _) (fun b ↦ Real.abs_sin_le_one _)
    have h3 := hT_bd (u₁ k) (v₃ k) (fun a ↦ Real.abs_sin_le_one _) (fun b ↦ Real.abs_cos_le_one _)
    have h4 := hT_bd (u₂ k) (v₄ k) (fun a ↦ Real.abs_cos_le_one _) (fun b ↦ Real.abs_sin_le_one _)
    calc
      |T (u₁ k) (v₁ k) + T (u₂ k) (v₂ k) - T (u₁ k) (v₃ k) - T (u₂ k) (v₄ k)|
        ≤ |T (u₁ k) (v₁ k) + T (u₂ k) (v₂ k) - T (u₁ k) (v₃ k)| + |T (u₂ k) (v₄ k)| :=
            abs_sub _ _
      _ ≤ (|T (u₁ k) (v₁ k) + T (u₂ k) (v₂ k)| + |T (u₁ k) (v₃ k)|) + |T (u₂ k) (v₄ k)| := by
            gcongr; exact abs_sub _ _
      _ ≤ ((|T (u₁ k) (v₁ k)| + |T (u₂ k) (v₂ k)|) + |T (u₁ k) (v₃ k)|) + |T (u₂ k) (v₄ k)| := by
            gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hN_le_X : (N : ℝ) ≤ (X : ℝ) := hN_le.trans (by
    calc (X : ℝ) ^ (12 / 100 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsum_inv_N : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤
      4000 * (X : ℝ) ^ (1 / 2000 : ℝ) := by
    calc
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := sum_inv_Icc_le hN1
      _ ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_le_log hN_pos hN_le_X]
      _ ≤ 4000 * (X : ℝ) ^ (1 / 2000 : ℝ) := h1logX_2000
  have hharm_sum :
      |(1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
          (T (u₁ k) (v₁ k) + T (u₂ k) (v₂ k) - T (u₁ k) (v₃ k) - T (u₂ k) (v₄ k))| ≤
        64000 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
    have hrpow_s : (X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (498 / 1000 : ℝ) =
        (X : ℝ) ^ (4985 / 10000 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; congr 1; norm_num
    calc
      |(1 / Real.pi) * ∑ k ∈ Finset.Icc 1 N, _|
        = (1 / Real.pi) * |∑ k ∈ Finset.Icc 1 N, _| := by
            rw [abs_mul, abs_of_nonneg hpi_inv.1]
      _ ≤ 1 * |∑ k ∈ Finset.Icc 1 N, _| :=
            mul_le_mul_of_nonneg_right hpi_inv.2 (abs_nonneg _)
      _ = |∑ k ∈ Finset.Icc 1 N, _| := one_mul _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
            |T (u₁ k) (v₁ k) + T (u₂ k) (v₂ k) - T (u₁ k) (v₃ k) - T (u₂ k) (v₄ k)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) *
            (16 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hharm_k k) (by positivity)
      _ = (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) *
            (16 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ)) := by
            rw [← Finset.sum_mul]
      _ ≤ (4000 * (X : ℝ) ^ (1 / 2000 : ℝ)) *
            (16 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (498 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_inv_N (by positivity)
      _ = 64000 * C₁ * C_div2 ^ 2 * C_w ^ 4 *
            ((X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (498 / 1000 : ℝ)) := by ring
      _ = 64000 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
            rw [hrpow_s]
  have hrpow_498 : (X : ℝ) ^ (498 / 1000 : ℝ) ≤ (X : ℝ) ^ (4985 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hconst_bd' :
      |c₀ * T (fun _ ↦ 1) (fun _ ↦ 1)| ≤
        4 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
    hconst_bd.trans (mul_le_mul_of_nonneg_left hrpow_498 (by positivity))
  calc
    |c₀ * T (fun _ ↦ 1) (fun _ ↦ 1) + _|
      ≤ |c₀ * T (fun _ ↦ 1) (fun _ ↦ 1)| + |_| := abs_add_le _ _
    _ ≤ 4 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
          64000 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
          add_le_add hconst_bd' hharm_sum
    _ ≤ 10 ^ 6 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
          have hnn : 0 ≤ C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
            positivity
          nlinarith

/-- **A2_04b2.3 (4-Variable Cross-Coupled `P < a * b ≤ P'` Discrepancy Bound at Level `D = X^{0.585}`)**:
Decouples the cross-interval constraint `P < a * b ≤ P'` inside a 4-variable bilinear sum
`a ∈ [A₁, A₂)`, `b ∈ [B₁, B₂)`, `d₁ ∈ [D₁, 2 D₁)`, `d₂ ∈ [D₂, 2 D₂)` using `A2_04b1.2` + `A2_04b2.1`
to yield total discrepancy `≤ C * C_w ^ 4 * X^{0.4985}`. -/
theorem exists_cross_interval_bilinear_discrepancy_level_point585 :
    ∃ (X₀ : ℕ) (C : ℝ), 100 ≤ X₀ ∧ 0 < C ∧
      ∀ (X : ℕ), X₀ ≤ X →
        ∀ (P P' A₁ A₂ B₁ B₂ D₁ D₂ : ℕ) (f_a f_b g₁ g₂ : ℕ → ℝ) (C_w : ℝ),
          1 ≤ P → P < P' → P' ≤ 2 * P →
          1 ≤ A₁ → A₁ ≤ A₂ → A₂ ≤ 2 * A₁ →
          1 ≤ B₁ → B₁ ≤ B₂ → B₂ ≤ 2 * B₁ →
          1 ≤ D₁ → 1 ≤ D₂ →
          (P : ℝ) / 4 ≤ (A₁ : ℝ) * (B₁ : ℝ) →
          (A₂ : ℝ) * (B₂ : ℝ) ≤ 4 * (P' : ℝ) →
          (B₂ : ℝ) * (2 * (D₁ : ℝ)) ≤ (X : ℝ) ^ (375 / 1000 : ℝ) →
          (A₂ : ℝ) * (2 * (D₂ : ℝ)) ≤ (X : ℝ) ^ (214 / 1000 : ℝ) →
          (A₁ : ℝ) * (B₁ : ℝ) * (D₁ : ℝ) * (D₂ : ℝ) ≤ (X : ℝ) ^ (586 / 1000 : ℝ) →
          0 ≤ C_w →
          (∀ a ∈ Finset.Ico A₁ A₂, |f_a a| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
          (∀ b ∈ Finset.Ico B₁ B₂, |f_b b| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
          (∀ d₁ ∈ Finset.Ico D₁ (2 * D₁), |g₁ d₁| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
          (∀ d₂ ∈ Finset.Ico D₂ (2 * D₂), |g₂ d₂| ≤ C_w * (X : ℝ) ^ (1 / 4000 : ℝ)) →
          let H : ℕ := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
          |∑ a ∈ Finset.Ico A₁ A₂,
              ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
                ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
                  ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                    f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                      ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                        (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))| ≤
            C * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
  obtain ⟨X₀₁, C₁, _, hC1_pos, hC1⟩ := exists_bilinear_discrepancy_level_point585
  obtain ⟨C_div1, hCdiv1_ge1, hCdiv1⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (ε := 1 / 4000) (by norm_num)
  obtain ⟨C_div2, hCdiv2_ge1, hCdiv2⟩ :=
    card_divisors_le_const_mul_rpow_of_pos (ε := 1 / 2000) (by norm_num)
  refine ⟨max 10000 X₀₁, 10 ^ 11 * C_div1 + 10 ^ 6 * C₁ * C_div2 ^ 2,
    le_trans (by omega) (le_max_left _ _), by positivity, ?_⟩
  intro X hX P P' A₁ A₂ B₁ B₂ D₁ D₂ f_a f_b g₁ g₂ C_w
    hP hPP' hP'2P hA₁ hA₁₂ hA₂ hB₁ hB₁₂ hB₂ hD₁ hD₂ hlo hhi hBD_hi hAD_hi hABCD_hi
    hCw hfa hfb hg₁ hg₂ H
  have hX10000 : 10000 ≤ X := (le_max_left 10000 X₀₁).trans hX
  have hXX01 : X₀₁ ≤ X := (le_max_right 10000 X₀₁).trans hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_ge10000 : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
  by_cases hAB_lt : A₁ < A₂ ∧ B₁ < B₂
  · rcases hAB_lt with ⟨hA_lt, hB_lt⟩
    let Δ : ℕ → ℝ := fun k ↦
      (((Finset.Ioc X (X + H)).filter (fun n ↦ k ∣ n)).card : ℝ) - (H : ℝ) / (k : ℝ)
    set N : ℕ := ⌊(X : ℝ) ^ (12 / 100 : ℝ)⌋₊
    have hN_ge2 : 2 ≤ N := Nat.le_floor ((rpow_one_eleventh_ge_two hX10000).trans
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)))
    have hN1 : 1 ≤ N := by omega
    have hN_le : (N : ℝ) ≤ (X : ℝ) ^ (12 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hN_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (12 / 100 : ℝ) ≤ (N : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (12 / 100 : ℝ))
      change (X : ℝ) ^ (12 / 100 : ℝ) < (N : ℝ) + 1 at hlt
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have hsplit_ind :
        (∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
            ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
              ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂)) =
          (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
            ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
              sepLogIntervalApprox N P P' a b * (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))) +
          (∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
            ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
              ((if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b) *
                (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hind_eq :
          (if P < a * b ∧ a * b ≤ P' then
            ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
              f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂) else 0) =
            (∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
              (if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) *
                (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))) := by
        split_ifs
        · refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ by ring
        · simp
      rw [hind_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
    have herr_bd := cross_interval_total_err_bound hX10000 hN1 hN_ge hP hPP' hP'2P
      hA₁ hA_lt hB₁ hB_lt hD₁ hD₂ hlo hhi hABCD_hi hCw hCdiv1_ge1 hCdiv1 hfa hfb hg₁ hg₂
    have hsep_bd := cross_interval_sep_main_bound hX10000 hXX01 hC1 hC1_pos hCdiv2
      hN1 hN_le hP hPP' hP'2P hA₁ hA₁₂ hA₂ hB₁ hB₁₂ hB₂ hD₁ hD₂ hBD_hi hAD_hi hABCD_hi
      hCw hfa hfb hg₁ hg₂
    calc
      |∑ a ∈ Finset.Ico A₁ A₂, _|
        ≤ |∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                sepLogIntervalApprox N P P' a b *
                  (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))| +
            |∑ a ∈ Finset.Ico A₁ A₂, ∑ b ∈ Finset.Ico B₁ B₂,
              ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁), ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                ((if P < a * b ∧ a * b ≤ P' then (1 : ℝ) else 0) - sepLogIntervalApprox N P P' a b) *
                  (f_a a * f_b b * g₁ d₁ * g₂ d₂ * Δ (a * b * d₁ * d₂))| := by
            rw [hsplit_ind]; exact abs_add_le _ _
      _ ≤ 10 ^ 6 * C₁ * C_div2 ^ 2 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) +
            10 ^ 11 * C_div1 * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) :=
            add_le_add hsep_bd herr_bd
      _ = (10 ^ 11 * C_div1 + 10 ^ 6 * C₁ * C_div2 ^ 2) * C_w ^ 4 * (X : ℝ) ^ (4985 / 10000 : ℝ) := by
            ring
  · have hzero :
        (∑ a ∈ Finset.Ico A₁ A₂,
          ∑ b ∈ (Finset.Ico B₁ B₂).filter (fun b ↦ P < a * b ∧ a * b ≤ P'),
            ∑ d₁ ∈ Finset.Ico D₁ (2 * D₁),
              ∑ d₂ ∈ Finset.Ico D₂ (2 * D₂),
                f_a a * f_b b * g₁ d₁ * g₂ d₂ *
                  ((((Finset.Ioc X (X + H)).filter (fun k ↦ a * b * d₁ * d₂ ∣ k)).card : ℝ) -
                    (H : ℝ) / ((a * b * d₁ * d₂ : ℕ) : ℝ))) = 0 := by
      rcases not_and_or.mp hAB_lt with hA_le | hB_le
      · have hAeq : Finset.Ico A₁ A₂ = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hAeq]
      · have hBeq : Finset.Ico B₁ B₂ = ∅ := Finset.Ico_eq_empty (by omega)
        simp [hBeq]
    rw [hzero, abs_zero]
    positivity

end Andrica
