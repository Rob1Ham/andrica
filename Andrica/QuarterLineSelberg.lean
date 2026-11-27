import Andrica.CramerBridgeDischarge
import Andrica.QuarterLineL2
import Andrica.ZeroBridgeSparsity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Task `T44D` — Unconditional Discharge of `SelbergSecondMomentBridge` from Sharp Second-Difference $L^2$

Isolated Neon proof task (`Andrica/Tasks/T44D_SelbergBridgeFromL2.lean`).
Proves `∃ C : ℝ, 0 ≤ C ∧ SelbergSecondMomentBridge C` (`Andrica/RH.lean`) from the sharp
`O(X^4 η^3 (log X)^2)` second-difference $L^2$ moment (`hL2_sharp` from `T44C.4`) together with
our already-discharged `exists_cramerGapBridge` (`Andrica/CramerBridgeDischarge.lean`) and
Chebyshev's upper bound `Chebyshev.theta_le_log4_mul_x`:
1. `card_dyadic_prime_shell_le`: `# {k < N | X ≤ p_k < 2 * X} ≤ 4 * X / log X` (`X ≥ 2`).
2. `psi_sub_psi_le_of_primeFree_general`: For `100000 ≤ X ≤ a ≤ b ≤ 4 * X` with `b - a ≤ H` (`H ≤ X / 4`)
   and `Chebyshev.theta b = Chebyshev.theta a`,
   `Chebyshev.psi b - Chebyshev.psi a ≤ (H / (2 * √X)) * log (4 * X) + 3 * (log (4 * X))^2`.
3. `exists_selbergSecondMomentBridge_of_sharp_L2`: Splits `k ∈ shell N X` (`100000 ≤ X`) into:
   - bounded `X ≤ X_max` (finitely many primes bounded by Bertrand `andricaDiff_lt_sqrt_two_sub_one_mul`),
   - small gaps `primeGap k ≤ 64 * (log (8 * X))^2` (bounded by `card_dyadic_prime_shell_le`), and
   - dyadic large-gap shells `64 * (log (8 * X))^2 * 2^j ≤ primeGap k < 64 * (log (8 * X))^2 * 2^(j+1)`
     up to Cramér's `c * √(2*X) * log(2*X) ≤ X / 4` (`exists_cramerGapBridge`), where `η_j = H_j / (8 * X)`
     yields `N(H_j) * H_j^2 ≤ C' * X * (log X)^2` per scale across `O(log (2 * X))` scales!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

open Classical in
/-- **T44D.1**: Chebyshev dyadic shell prime count bound: for `2 ≤ X` and any `N : ℕ`,
`# {k < N | X ≤ nthPrime k < 2 * X} ≤ 4 * X / Real.log X`. -/
theorem card_dyadic_prime_shell_le (N : ℕ) {X : ℝ} (hX : 2 ≤ X) :
    ((Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X)
        (Finset.range N)).card : ℝ) ≤
      4 * X / Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set S : Finset ℕ :=
    Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X) (Finset.range N)
  set T : Finset ℕ := (Finset.Icc 0 ⌊2 * X⌋₊).filter Nat.Prime
  have hinj : Function.Injective nthPrime :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hsub : S.image nthPrime ⊆ T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    have hk_mem := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, nthPrime_prime k⟩
    exact Nat.le_floor hk_mem.2.le
  have hcard_eq : S.card = (S.image nthPrime).card :=
    (Finset.card_image_of_injective S hinj).symm
  have hsum_log :
      (S.card : ℝ) * Real.log X ≤ ∑ k ∈ S, Real.log (nthPrime k : ℝ) := by
    calc (S.card : ℝ) * Real.log X
      = ∑ _k ∈ S, Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, Real.log (nthPrime k : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_mem := (Finset.mem_filter.mp hk).2
        exact Real.log_le_log hX_pos hk_mem.1
  have hsum_img :
      ∑ k ∈ S, Real.log (nthPrime k : ℝ) = ∑ p ∈ S.image nthPrime, Real.log (p : ℝ) := by
    symm
    exact Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)
  have hsum_T :
      ∑ p ∈ S.image nthPrime, Real.log (p : ℝ) ≤ ∑ p ∈ T, Real.log (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
  have htheta_eq : ∑ p ∈ T, Real.log (p : ℝ) = Chebyshev.theta (2 * X) := by
    rw [Chebyshev.theta_eq_sum_Icc]
  have htheta_le : Chebyshev.theta (2 * X) ≤ 4 * X := by
    have h1 := Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ 2 * X)
    have hlog4 : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    nlinarith
  have hmul_le : (S.card : ℝ) * Real.log X ≤ 4 * X := by
    linarith [hsum_log, hsum_img, hsum_T, htheta_eq, htheta_le]
  exact (le_div_iff₀ hlogX_pos).mpr hmul_le

private lemma sum_inv_sq_Icc_three_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 - 1 / ((max 2 N : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rcases lt_or_ge n 2 with hn | hn
      · have hIcc : Finset.Icc 3 (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        have hmax : max 2 (n + 1) = 2 := by omega
        rw [hIcc, hmax, Finset.sum_empty]
        norm_num
      · have hIcc : Finset.Icc 3 (n + 1) = insert (n + 1) (Finset.Icc 3 n) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : n + 1 ∉ Finset.Icc 3 n := by simp
        have hmax_n : max 2 n = n := max_eq_right hn
        have hmax_s : max 2 (n + 1) = n + 1 := max_eq_right (by omega)
        rw [hIcc, Finset.sum_insert hnot, hmax_s]
        rw [hmax_n] at ih
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
          rw [div_sub_div _ _ hn_pos.ne' hn1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith

/-- **T44D.2**: Prime-power `ψ` jump bound on arbitrary prime-free windows `(a, b]` with
`100000 ≤ X ≤ a ≤ b ≤ 4 * X` and `b - a ≤ H ≤ X / 4` (extending `psi_sub_psi_le_two_log_sq_of_primeFree`
beyond `H ≤ 2 * √a` all the way to Cramér/sublinear scales `H ≤ X / 4`). -/
theorem psi_sub_psi_le_of_primeFree_general {X a b H : ℝ}
    (hX : 100000 ≤ X) (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ 4 * X)
    (hgap : b - a ≤ H) (hH : H ≤ X / 4)
    (hno_primes : Chebyshev.theta b = Chebyshev.theta a) :
    0 ≤ Chebyshev.psi b - Chebyshev.psi a ∧
      Chebyshev.psi b - Chebyshev.psi a ≤
        (H / (2 * Real.sqrt X)) * Real.log (4 * X) + 3 * (Real.log (4 * X)) ^ 2 := by
  refine ⟨sub_nonneg.mpr (Chebyshev.psi_mono hab), ?_⟩
  let _ := hH
  have hX_pos : 0 < X := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hH_nonneg : 0 ≤ H := by linarith
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hb2 : 2 ≤ b := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hlog4X_nonneg : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  set N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNa : ⌊Real.log a / Real.log 2⌋₊ ≤ N := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log ha_pos hab) hlog2_pos.le
  have hpsi_b :
      Chebyshev.psi b = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hb_pos.le le_rfl
  have hpsi_a :
      Chebyshev.psi a = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' ha_pos.le hNa
  have hN_ge : 1 ≤ N := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) hb2
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  rw [hpsi_b, hpsi_a, ← Finset.sum_sub_distrib, hIcc, Finset.sum_insert h1_not]
  have hterm1 :
      Chebyshev.theta (b ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) -
        Chebyshev.theta (a ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) = 0 := by
    simp [hno_primes]
  rw [hterm1, zero_add]
  have hterm_gen :
      ∀ k ∈ Finset.Icc 2 N,
        Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))) ≤
          ((1 / (k : ℝ)) * X ^ ((1 : ℝ) / (k : ℝ) - 1) * H + 1) *
            ((1 / (k : ℝ)) * Real.log (4 * X)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    set α : ℝ := (1 : ℝ) / (k : ℝ)
    have hα0 : 0 < α := by positivity
    have hα_half : α ≤ 1 / 2 := by
      dsimp [α]
      exact one_div_le_one_div_of_le (by norm_num) hk_real
    have hα1 : α < 1 := by linarith
    have hmvt : b ^ α - a ^ α ≤ α * a ^ (α - 1) * (b - a) :=
      rpow_sub_rpow_le_of_pos ha_pos hab hα0 hα1
    have ha_le_X_rpow : a ^ (α - 1) ≤ X ^ (α - 1) := by
      have hneg : α - 1 ≤ 0 := by linarith
      exact Real.rpow_le_rpow_of_nonpos hX_pos ha hneg
    have hdiff_le : b ^ α - a ^ α ≤ α * X ^ (α - 1) * H := by
      have h1 : α * a ^ (α - 1) ≤ α * X ^ (α - 1) :=
        mul_le_mul_of_nonneg_left ha_le_X_rpow hα0.le
      have h2 : α * a ^ (α - 1) * (b - a) ≤ α * X ^ (α - 1) * H :=
        mul_le_mul h1 hgap (sub_nonneg.mpr hab) (by positivity)
      exact hmvt.trans h2
    have harpow_le : a ^ α ≤ b ^ α := Real.rpow_le_rpow ha_pos.le hab hα0.le
    have hfl_le : ⌊a ^ α⌋₊ ≤ ⌊b ^ α⌋₊ := Nat.floor_mono harpow_le
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    have hsub :
        (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime ⊆
          (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hsdiff_sub :
        (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime ⊆
          Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊ := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      refine ⟨Nat.lt_of_not_le fun hle ↦ hp.2 ⟨⟨Nat.zero_le _, hle⟩, hp.1.2⟩, hp.1.1.2⟩
    have hpt_le :
        ∀ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime,
          Real.log (p : ℝ) ≤ α * Real.log (4 * X) := by
      intro p hp
      have hp_mem := Finset.mem_Ioc.mp (hsdiff_sub hp)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp_mem.1
        exact_mod_cast this
      have hp_le_4X_rpow : (p : ℝ) ≤ (4 * X) ^ α := by
        have hp_fl : (p : ℝ) ≤ (⌊b ^ α⌋₊ : ℝ) := by exact_mod_cast hp_mem.2
        have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
        have hb_rpow : b ^ α ≤ (4 * X) ^ α := Real.rpow_le_rpow hb_pos.le hb hα0.le
        exact hp_fl.trans (hfl_b.trans hb_rpow)
      calc Real.log (p : ℝ)
        ≤ Real.log ((4 * X) ^ α) := Real.log_le_log hp_pos hp_le_4X_rpow
      _ = α * Real.log (4 * X) := Real.log_rpow (by positivity) α
    have hcard_Ioc :
        ((Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) ≤ α * X ^ (α - 1) * H + 1 := by
      rw [Nat.card_Ioc]
      have hcast : ((⌊b ^ α⌋₊ - ⌊a ^ α⌋₊ : ℕ) : ℝ) = (⌊b ^ α⌋₊ : ℝ) - (⌊a ^ α⌋₊ : ℝ) :=
        Nat.cast_sub hfl_le
      rw [hcast]
      have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
      have hfl_a : a ^ α < (⌊a ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (a ^ α)
      linarith
    calc
      ∑ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
          (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime, (α * Real.log (4 * X)) :=
          Finset.sum_le_sum hpt_le
      _ = (((Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime).card : ℝ) * (α * Real.log (4 * X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) * (α * Real.log (4 * X)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hα0.le hlog4X_nonneg)
          exact_mod_cast Finset.card_le_card hsdiff_sub
      _ ≤ (α * X ^ (α - 1) * H + 1) * (α * Real.log (4 * X)) :=
          mul_le_mul_of_nonneg_right hcard_Ioc (mul_nonneg hα0.le hlog4X_nonneg)
  have hX_sixth : (6 : ℝ) ≤ X ^ (1 / 6 : ℝ) := by
    calc (6 : ℝ) = ((6 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
    _ ≤ X ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num at hX ⊢; linarith) (by norm_num)
  have hX_neg_half : X ^ (-1 / 2 : ℝ) = (Real.sqrt X)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hX_pos.le]
    ring_nf
  have hX_neg_two_thirds : X ^ (-2 / 3 : ℝ) ≤ (6 * Real.sqrt X)⁻¹ := by
    have hsplit : X ^ (-2 / 3 : ℝ) = X ^ (-1 / 2 : ℝ) * X ^ (-1 / 6 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hinv6 : X ^ (-1 / 6 : ℝ) ≤ 1 / 6 := by
      rw [show (-1 / 6 : ℝ) = -(1 / 6 : ℝ) by ring, Real.rpow_neg hX_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hX_sixth
    rw [hsplit, hX_neg_half]
    calc (Real.sqrt X)⁻¹ * X ^ (-1 / 6 : ℝ)
      ≤ (Real.sqrt X)⁻¹ * (1 / 6) := mul_le_mul_of_nonneg_left hinv6 (by positivity)
    _ = (6 * Real.sqrt X)⁻¹ := by ring
  have hterm_split :
      ∀ k ∈ Finset.Icc 2 N,
        Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))) ≤
          (if k = 2 then (H / (4 * Real.sqrt X)) * Real.log (4 * X)
           else ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2)) +
          (1 / 2) * Real.log (4 * X) := by
    intro k hk
    have hgen := hterm_gen k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlog_half : (1 / (k : ℝ)) * Real.log (4 * X) ≤ (1 / 2) * Real.log (4 * X) := by
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hk_real) hlog4X_nonneg
    by_cases hk_eq : k = 2
    · subst hk_eq
      simp only [↓reduceIte]
      have hpow : X ^ ((1 : ℝ) / ((2 : ℕ) : ℝ) - 1) = (Real.sqrt X)⁻¹ := by
        rw [← hX_neg_half]
        norm_num
      rw [hpow] at hgen
      have heq :
          ((1 / ((2 : ℕ) : ℝ)) * (Real.sqrt X)⁻¹ * H + 1) *
              ((1 / ((2 : ℕ) : ℝ)) * Real.log (4 * X)) =
            (H / (4 * Real.sqrt X)) * Real.log (4 * X) + (1 / 2) * Real.log (4 * X) := by
        push_cast
        ring
      linarith [hgen, heq]
    · simp only [hk_eq, ↓reduceIte]
      have hk3 : 3 ≤ k := by omega
      have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hexp : (1 : ℝ) / (k : ℝ) - 1 ≤ -2 / 3 := by
        have h13 : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk_real
        linarith
      have hrpow_le : X ^ ((1 : ℝ) / (k : ℝ) - 1) ≤ (6 * Real.sqrt X)⁻¹ :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp).trans hX_neg_two_thirds
      have hmain_le :
          ((1 / (k : ℝ)) * X ^ ((1 : ℝ) / (k : ℝ) - 1) * H) * ((1 / (k : ℝ)) * Real.log (4 * X)) ≤
            ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        have h1 : (1 / (k : ℝ)) * X ^ ((1 : ℝ) / (k : ℝ) - 1) * H ≤
            (1 / (k : ℝ)) * (6 * Real.sqrt X)⁻¹ * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_nonneg
          exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        have h2 :
            ((1 / (k : ℝ)) * (6 * Real.sqrt X)⁻¹ * H) * ((1 / (k : ℝ)) * Real.log (4 * X)) =
              ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          ring
        calc ((1 / (k : ℝ)) * X ^ ((1 : ℝ) / (k : ℝ) - 1) * H) * ((1 / (k : ℝ)) * Real.log (4 * X))
          ≤ ((1 / (k : ℝ)) * (6 * Real.sqrt X)⁻¹ * H) * ((1 / (k : ℝ)) * Real.log (4 * X)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2) := h2
      nlinarith [hgen, hmain_le, hlog_half]
  have hsum_le :
      ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ)))) ≤
        (∑ k ∈ Finset.Icc 2 N,
          if k = 2 then (H / (4 * Real.sqrt X)) * Real.log (4 * X)
          else ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2)) +
        ((Finset.Icc 2 N).card : ℝ) * ((1 / 2) * Real.log (4 * X)) := by
    calc ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))))
      ≤ ∑ k ∈ Finset.Icc 2 N,
          ((if k = 2 then (H / (4 * Real.sqrt X)) * Real.log (4 * X)
            else ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2)) +
            (1 / 2) * Real.log (4 * X)) := Finset.sum_le_sum hterm_split
    _ = (∑ k ∈ Finset.Icc 2 N,
          if k = 2 then (H / (4 * Real.sqrt X)) * Real.log (4 * X)
          else ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2)) +
          ((Finset.Icc 2 N).card : ℝ) * ((1 / 2) * Real.log (4 * X)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hpart1 :
      (∑ k ∈ Finset.Icc 2 N,
        if k = 2 then (H / (4 * Real.sqrt X)) * Real.log (4 * X)
        else ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2)) ≤
        (H / (2 * Real.sqrt X)) * Real.log (4 * X) := by
    rcases lt_or_ge N 2 with hN2 | hN2
    · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
    · have hIcc2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h2_not : (2 : ℕ) ∉ Finset.Icc 3 N := by simp
      rw [hIcc2, Finset.sum_insert h2_not]
      simp only [↓reduceIte]
      have hsum_3 :
          ∑ k ∈ Finset.Icc 3 N,
              (if k = 2 then (H / (4 * Real.sqrt X)) * Real.log (4 * X)
               else ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * ((1 : ℝ) / (k : ℝ) ^ 2)) =
            ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) *
              ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk3 : k ≠ 2 := by
          have := (Finset.mem_Icc.mp hk).1
          omega
        simp [hk3]
      rw [hsum_3]
      have hinv_sum : ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 := by
        have := sum_inv_sq_Icc_three_le N
        have hpos : (0 : ℝ) ≤ 1 / ((max 2 N : ℕ) : ℝ) := by positivity
        linarith
      have hcoef : 0 ≤ (H / (6 * Real.sqrt X)) * Real.log (4 * X) := by positivity
      have hmul :
          ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) *
              ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤
            ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hinv_sum hcoef
      have hhalf_le :
          (H / (4 * Real.sqrt X)) * Real.log (4 * X) +
              ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * (1 / 2) ≤
            (H / (2 * Real.sqrt X)) * Real.log (4 * X) := by
        have hdiff :
            (H / (2 * Real.sqrt X)) * Real.log (4 * X) -
              ((H / (4 * Real.sqrt X)) * Real.log (4 * X) +
                ((H / (6 * Real.sqrt X)) * Real.log (4 * X)) * (1 / 2)) =
              (1 / 6) * ((H / Real.sqrt X) * Real.log (4 * X)) := by ring
        have hnonneg : 0 ≤ (1 / 6 : ℝ) * ((H / Real.sqrt X) * Real.log (4 * X)) := by positivity
        linarith
      linarith
  have hpart2 :
      ((Finset.Icc 2 N).card : ℝ) * ((1 / 2) * Real.log (4 * X)) ≤ 3 * (Real.log (4 * X)) ^ 2 := by
    have hcard_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log (4 * X) := by
      have hcardN : (Finset.Icc 2 N).card ≤ N := by
        rw [Nat.card_Icc]
        omega
      have hcard_real : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
      have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
        Nat.floor_le (div_nonneg hlogb_nonneg hlog2_pos.le)
      have hlog_le : Real.log b ≤ Real.log (4 * X) := Real.log_le_log hb_pos hb
      have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv_le : Real.log b / Real.log 2 ≤ 2 * Real.log (4 * X) := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith
      exact hcard_real.trans (hN_real.trans hdiv_le)
    calc ((Finset.Icc 2 N).card : ℝ) * ((1 / 2) * Real.log (4 * X))
      ≤ (2 * Real.log (4 * X)) * ((1 / 2) * Real.log (4 * X)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (Real.log (4 * X)) ^ 2 := by ring
    _ ≤ 3 * (Real.log (4 * X)) ^ 2 := by nlinarith [sq_nonneg (Real.log (4 * X))]
  linarith [hsum_le, hpart1, hpart2]

private lemma psiOne_eq_sum_max' {x B : ℝ} (hxB : x ≤ B) :
    psiOne x = ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 := by
  unfold psiOne
  by_cases hx : x < 0
  · rw [Nat.floor_of_nonpos hx.le, Finset.Ioc_eq_empty_of_le (Nat.zero_le 0), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hn).1
    have hmax : max (x - (n : ℝ)) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero]
  · push Not at hx
    have hfl : ⌊x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hxB
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊B⌋₊ := Finset.Ioc_subset_Ioc_right hfl
    have hsum1 :
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) =
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp hn).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
    rw [hsum1]
    refine Finset.sum_subset hsub fun n hn hn_not ↦ ?_
    have hn_pos : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hn_gt : ⌊x⌋₊ < n := by
      by_contra hle
      exact hn_not (Finset.mem_Ioc.mpr ⟨hn_pos, Nat.le_of_not_lt hle⟩)
    have hlt : x < (n : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]

private lemma integrableOn_symSecondDiffPsiOneErr_sq' {X η : ℝ} (hX : 0 ≤ X) (hη : 0 ≤ η) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2)
      (Set.Icc X (3 * X)) := by
  set B : ℝ := 3 * X * (1 + η) ^ 2
  let g : ℝ → ℝ := fun y ↦
    ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
  have hg_cont : Continuous g := by
    refine continuous_finsetSum _ fun n _ ↦ ?_
    exact continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  let F : ℝ → ℝ := fun u ↦
    ((g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) -
      (2 + η) * (g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) +
      (1 + η) * (g u - (u - 1) ^ 2 / 2)) ^ 2
  have hF_cont : Continuous F := by
    have hc0 : Continuous (fun u : ℝ ↦ g u - (u - 1) ^ 2 / 2) :=
      hg_cont.sub (((continuous_id.sub continuous_const).pow 2).div_const 2)
    have hc1 : Continuous (fun u : ℝ ↦ g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) :=
      (hg_cont.comp (continuous_id.mul continuous_const)).sub
        ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
    have hc2 : Continuous (fun u : ℝ ↦ g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) :=
      (hg_cont.comp (continuous_id.mul continuous_const)).sub
        ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
    exact ((hc2.sub (continuous_const.mul hc1)).add (continuous_const.mul hc0)).pow 2
  have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2) F (Set.Icc X (3 * X)) := by
    intro u hu
    have hu0 : 0 ≤ u := hX.trans hu.1
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith
    have h2 : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    have hu_le1 : u ≤ B := by
      dsimp [B]
      calc u ≤ 3 * X := hu.2
        _ ≤ 3 * X * (1 + η) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    have hu_le2 : u * (1 + η) ≤ B := by
      dsimp [B]
      calc u * (1 + η) ≤ (3 * X) * (1 + η) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
        _ ≤ (3 * X) * (1 + η) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hu_le3 : u * (1 + η) ^ 2 ≤ B := by
      dsimp [B]
      exact mul_le_mul_of_nonneg_right hu.2 (by positivity)
    dsimp [F]
    unfold symSecondDiffPsiOneErr psiOneCentered
    rw [psiOne_eq_sum_max' hu_le3, psiOne_eq_sum_max' hu_le2, psiOne_eq_sum_max' hu_le1]
  exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc

private lemma log_le_four_rpow_quarter {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  set q : ℝ := y ^ (1 / 4 : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq4 : q ^ (4 : ℕ) = y := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  calc Real.log y = Real.log (q ^ (4 : ℕ)) := by rw [hq4]
    _ = 4 * Real.log q := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (q - 1) := by linarith [Real.log_le_sub_one_of_pos hq_pos]
    _ ≤ 4 * q := by linarith

private lemma primeGap_lt_nthPrime (k : ℕ) : (primeGap k : ℝ) < (nthPrime k : ℝ) := by
  have hber := andricaDiff_lt_sqrt_two_sub_one_mul k
  unfold andricaDiff at hber
  have hsqrt_lt : Real.sqrt (nthPrime (k + 1) : ℝ) < Real.sqrt (2 * (nthPrime k : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num)]
    linarith
  have hsq_lt : (nthPrime (k + 1) : ℝ) < 2 * (nthPrime k : ℝ) := by
    have h1 : (Real.sqrt (nthPrime (k + 1) : ℝ)) ^ 2 < (Real.sqrt (2 * (nthPrime k : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)] at h1
  have hgap_cast : (primeGap k : ℝ) = (nthPrime (k + 1) : ℝ) - (nthPrime k : ℝ) := by
    unfold primeGap
    exact Nat.cast_sub (nthPrime_lt_succ k).le
  linarith

private lemma dyad_shell_sum_le {K X H₀ H_j : ℝ} {S : Finset ℕ}
    (hX_pos : 0 < X) (hX_100k : 100000 ≤ X)
    (hK : 0 < K)
    (hL2 : ∀ X' η : ℝ, 100000 ≤ X' → 1 / X' ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2)
    (hH₀_ge : 128 ≤ H₀) (hH₀_eq : H₀ = 128 * (Real.log (8 * X)) ^ 2)
    (hH_j_ge_H₀ : H₀ ≤ H_j) (hH_j_le : H_j ≤ X / 4)
    (hX_quarter_ge : (128 : ℝ) ≤ X ^ (1 / 4 : ℝ))
    (hS_sub : ∀ k ∈ S, X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X)
    (hS_gap : ∀ k ∈ S, H_j ≤ (primeGap k : ℝ) ∧ (primeGap k : ℝ) < 2 * H_j) :
    ∑ k ∈ S, (primeGap k : ℝ) ^ 2 ≤ 1024 * K * X * (Real.log (2 * X)) ^ 2 := by
  have hH₀_pos : 0 < H₀ := by linarith
  have hH_j_pos : 0 < H_j := lt_of_lt_of_le hH₀_pos hH_j_ge_H₀
  set η_j : ℝ := H_j / (8 * X)
  have hη_pos : 0 < η_j := by dsimp [η_j]; positivity
  have hη_low : 1 / X ≤ η_j := by
    dsimp [η_j]
    rw [div_le_div_iff₀ hX_pos (by positivity)]
    have : 128 ≤ H_j := hH₀_ge.trans hH_j_ge_H₀
    nlinarith
  have hη_le_32 : η_j ≤ 1 / 32 := by
    dsimp [η_j]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hη_high : η_j ≤ 1 / 2 := by linarith
  have hL2_j := hL2 X η_j hX_100k hη_low hη_high
  let I : ℕ → Set ℝ := fun k ↦ Set.Icc (nthPrime k : ℝ) ((nthPrime k : ℝ) + H_j / 8)
  have hI_sub : ∀ k ∈ S, I k ⊆ Set.Icc X (3 * X) := by
    intro k hk u hu
    have hk_mem := hS_sub k hk
    exact ⟨by linarith [hu.1, hk_mem.1], by linarith [hu.2, hk_mem.2, hH_j_le]⟩
  have hgap_ge_H_j : ∀ k ∈ S, (nthPrime k : ℝ) + H_j ≤ (nthPrime (k + 1) : ℝ) := by
    intro k hk
    have h1 : H_j ≤ (primeGap k : ℝ) := (hS_gap k hk).1
    have hgap_cast : (primeGap k : ℝ) = (nthPrime (k + 1) : ℝ) - (nthPrime k : ℝ) := by
      unfold primeGap
      exact Nat.cast_sub (nthPrime_lt_succ k).le
    linarith
  have hI_disj : Set.Pairwise (↑S : Set ℕ) (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp_le : (nthPrime (k₁ + 1) : ℝ) ≤ (nthPrime k₂ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt
      have hg1 := hgap_ge_H_j k₁ hk₁
      have h1 : u ≤ (nthPrime k₁ : ℝ) + H_j / 8 := hu₁.2
      have h2 : (nthPrime k₂ : ℝ) ≤ u := hu₂.1
      linarith
    · have hp_le : (nthPrime (k₂ + 1) : ℝ) ≤ (nthPrime k₁ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt
      have hg2 := hgap_ge_H_j k₂ hk₂
      have h1 : u ≤ (nthPrime k₂ : ℝ) + H_j / 8 := hu₂.2
      have h2 : (nthPrime k₁ : ℝ) ≤ u := hu₁.1
      linarith
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hsqrtX_ge_14log : 14 * Real.log (4 * X) ≤ Real.sqrt X := by
    have hlog4X : Real.log (4 * X) ≤ 4 * (4 * X) ^ (1 / 4 : ℝ) :=
      log_le_four_rpow_quarter (by positivity)
    have h4_14 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
    have h4X_14 : (4 * X) ^ (1 / 4 : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le]
      exact mul_le_mul_of_nonneg_right h4_14 (by positivity)
    have hsqrt_eq : Real.sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]
      norm_num
    calc 14 * Real.log (4 * X)
      ≤ 14 * (4 * (4 * X) ^ (1 / 4 : ℝ)) := by linarith
    _ ≤ 14 * (4 * (2 * X ^ (1 / 4 : ℝ))) := by linarith
    _ = 112 * X ^ (1 / 4 : ℝ) := by ring
    _ ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
        nlinarith [hX_quarter_ge, show (0 : ℝ) ≤ X ^ (1 / 4 : ℝ) by positivity]
    _ = Real.sqrt X := hsqrt_eq.symm
  have hI_lower :
      ∀ k ∈ S, ∀ u ∈ I k,
        (1 / 4 : ℝ) * η_j ^ 4 * X ^ 4 ≤ (symSecondDiffPsiOneErr u η_j) ^ 2 := by
    intro k hk u hu
    have hu_sub := hI_sub k hk hu
    have hu1 : X ≤ u := hu_sub.1
    have hu2 : u ≤ 3 * X := hu_sub.2
    have hu_pos : 0 < u := lt_of_lt_of_le hX_pos hu1
    have hquad_eta : 2 * η_j + η_j ^ 2 ≤ (65 / 32) * η_j := by nlinarith
    have hgap_u : u * (1 + η_j) ^ 2 - u ≤ 7 * η_j * X := by
      calc u * (1 + η_j) ^ 2 - u = u * (2 * η_j + η_j ^ 2) := by ring
        _ ≤ u * ((65 / 32) * η_j) := mul_le_mul_of_nonneg_left hquad_eta hu_pos.le
        _ ≤ (3 * X) * ((65 / 32) * η_j) :=
            mul_le_mul_of_nonneg_right hu2 (by positivity)
        _ ≤ 7 * η_j * X := by nlinarith
    have hu_lt_next : u * (1 + η_j) ^ 2 < (nthPrime (k + 1) : ℝ) := by
      have h1 : u * (1 + η_j) ^ 2 - u ≤ (195 / 256) * H_j := by
        calc u * (1 + η_j) ^ 2 - u = u * (2 * η_j + η_j ^ 2) := by ring
          _ ≤ u * ((65 / 32) * η_j) := mul_le_mul_of_nonneg_left hquad_eta hu_pos.le
          _ ≤ (3 * X) * ((65 / 32) * η_j) :=
              mul_le_mul_of_nonneg_right hu2 (by positivity)
          _ = (195 / 256) * H_j := by
              dsimp [η_j]
              field_simp [hX_pos.ne']
              ring
      have hg := hgap_ge_H_j k hk
      linarith [hu.2, h1, hg, hH_j_pos]
    have hno_primes : Chebyshev.theta (u * (1 + η_j) ^ 2) = Chebyshev.theta u := by
      rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      constructor
      · rintro ⟨hp_fl, hp_prime⟩
        refine ⟨?_, hp_prime⟩
        have hp_le_real : (p : ℝ) ≤ u * (1 + η_j) ^ 2 :=
          (Nat.cast_le.mpr hp_fl).trans (Nat.floor_le (by positivity))
        have hp_lt_next : p < nthPrime (k + 1) := by
          exact_mod_cast hp_le_real.trans_lt hu_lt_next
        have hp_le_k : p ≤ nthPrime k := by
          by_contra hgt
          have hk_lt_p : nthPrime k < p := Nat.lt_of_not_le hgt
          have hle_next : nthPrime (k + 1) ≤ p :=
            (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp_prime).mpr hk_lt_p
          omega
        have hp_le_u : (p : ℝ) ≤ u := (Nat.cast_le.mpr hp_le_k).trans hu.1
        exact Nat.le_floor hp_le_u
      · rintro ⟨hp_fl, hp_prime⟩
        refine ⟨hp_fl.trans (Nat.floor_mono ?_), hp_prime⟩
        have h1 : (1 : ℝ) ≤ (1 + η_j) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right hu_pos.le h1
    have hu_le_b : u ≤ u * (1 + η_j) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (1 + η_j) ^ 2 := by nlinarith
      exact le_mul_of_one_le_right hu_pos.le h1
    have hb_le_4X : u * (1 + η_j) ^ 2 ≤ 4 * X := by
      have hsq : (1 + η_j) ^ 2 ≤ 4 / 3 := by nlinarith
      calc u * (1 + η_j) ^ 2 ≤ (3 * X) * (4 / 3) :=
            mul_le_mul hu2 hsq (by positivity) (by positivity)
        _ = 4 * X := by ring
    have h7H_le : 7 * η_j * X ≤ X / 4 := by nlinarith
    have hpsi_diff :=
      (psi_sub_psi_le_of_primeFree_general hX_100k hu1 hu_le_b hb_le_4X
        hgap_u h7H_le hno_primes).2
    have hterm1_le :
        (7 * η_j * X / (2 * Real.sqrt X)) * Real.log (4 * X) ≤ (1 / 4) * η_j * u := by
      have h1 : 14 * Real.log (4 * X) * (η_j * X) ≤ Real.sqrt X * (η_j * u) :=
        mul_le_mul hsqrtX_ge_14log (mul_le_mul_of_nonneg_left hu1 hη_pos.le)
          (by positivity) (by positivity)
      have h2 :
          (7 * η_j * X / (2 * Real.sqrt X)) * Real.log (4 * X) =
            (14 * Real.log (4 * X) * (η_j * X)) / (4 * Real.sqrt X) := by ring
      rw [h2, div_le_iff₀ (by positivity)]
      linarith
    have hterm2_le : 3 * (Real.log (4 * X)) ^ 2 ≤ (1 / 4) * η_j * u := by
      have hlog4_le : Real.log (4 * X) ≤ Real.log (8 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hsq_le : (Real.log (4 * X)) ^ 2 ≤ (Real.log (8 * X)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog4_le 2
      have hη_X : 16 * (Real.log (8 * X)) ^ 2 ≤ η_j * X := by
        have h1 : H₀ / (8 * X) ≤ η_j := by
          dsimp [η_j]
          exact div_le_div_of_nonneg_right hH_j_ge_H₀ (by positivity)
        have h2 : H₀ / 8 = 16 * (Real.log (8 * X)) ^ 2 := by
          rw [hH₀_eq]
          ring
        have h3 : (H₀ / (8 * X)) * X = H₀ / 8 := by
          field_simp [hX_pos.ne']
        have h4 : (H₀ / (8 * X)) * X ≤ η_j * X :=
          mul_le_mul_of_nonneg_right h1 hX_pos.le
        linarith
      have hη_u : 16 * (Real.log (8 * X)) ^ 2 ≤ η_j * u :=
        hη_X.trans (mul_le_mul_of_nonneg_left hu1 hη_pos.le)
      linarith
    have hpsi_half :
        Chebyshev.psi (u * (1 + η_j) ^ 2) - Chebyshev.psi u ≤ (1 / 2) * η_j * u := by
      linarith
    set delta2 : ℝ :=
      psiOne (u * (1 + η_j) ^ 2) - (2 + η_j) * psiOne (u * (1 + η_j)) + (1 + η_j) * psiOne u
    have herr_eq :
        symSecondDiffPsiOneErr u η_j =
          delta2 - (1 / 2) * u ^ 2 * η_j ^ 2 * (1 + η_j) * (2 + η_j) := by
      unfold symSecondDiffPsiOneErr psiOneCentered
      dsimp [delta2]
      ring
    set h₁ : ℝ := η_j * u
    set h₂ : ℝ := (1 + η_j) * h₁
    have hh₁ : 0 < h₁ := mul_pos hη_pos hu_pos
    have hh₂ : 0 < h₂ := mul_pos (by linarith) hh₁
    have hfwd1 := psi_le_psiOne_forward_diff u hh₁
    have hbwd2 := psiOne_backward_diff_le_psi (u * (1 + η_j) ^ 2) hh₂
    have hu_add1 : u + h₁ = u * (1 + η_j) := by dsimp [h₁]; ring
    have hu_sub2 : u * (1 + η_j) ^ 2 - h₂ = u * (1 + η_j) := by dsimp [h₂, h₁]; ring
    rw [hu_add1] at hfwd1
    rw [hu_sub2] at hbwd2
    have hΔ_upper : delta2 ≤ h₂ * (Chebyshev.psi (u * (1 + η_j) ^ 2) - Chebyshev.psi u) := by
      have hdiff_le :
          (psiOne (u * (1 + η_j) ^ 2) - psiOne (u * (1 + η_j))) / h₂ -
            (psiOne (u * (1 + η_j)) - psiOne u) / h₁ ≤
              Chebyshev.psi (u * (1 + η_j) ^ 2) - Chebyshev.psi u :=
        sub_le_sub hbwd2 hfwd1
      have hmul := mul_le_mul_of_nonneg_left hdiff_le hh₂.le
      have hdiv_eq :
          h₂ * ((psiOne (u * (1 + η_j) ^ 2) - psiOne (u * (1 + η_j))) / h₂ -
              (psiOne (u * (1 + η_j)) - psiOne u) / h₁) = delta2 := by
        dsimp [delta2, h₂]
        field_simp [hh₁.ne', (by linarith : (1 + η_j) ≠ 0)]
        ring
      linarith
    have hΔ_bound : delta2 ≤ (1 / 2) * η_j ^ 2 * u ^ 2 * (1 + η_j) := by
      calc delta2 ≤ h₂ * (Chebyshev.psi (u * (1 + η_j) ^ 2) - Chebyshev.psi u) := hΔ_upper
        _ ≤ h₂ * ((1 / 2) * η_j * u) := mul_le_mul_of_nonneg_left hpsi_half hh₂.le
        _ = (1 / 2) * η_j ^ 2 * u ^ 2 * (1 + η_j) := by dsimp [h₂, h₁]; ring
    have herr_le : symSecondDiffPsiOneErr u η_j ≤ -((1 / 2) * η_j ^ 2 * u ^ 2) := by
      rw [herr_eq]
      have hsq1 : (1 : ℝ) ≤ (1 + η_j) ^ 2 := one_le_pow₀ (by linarith [hη_pos])
      have hmul : (1 / 2) * η_j ^ 2 * u ^ 2 ≤ (1 / 2) * η_j ^ 2 * u ^ 2 * (1 + η_j) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hsq1
      have hmain :
          (1 / 2) * η_j ^ 2 * u ^ 2 * (1 + η_j) -
              (1 / 2) * u ^ 2 * η_j ^ 2 * (1 + η_j) * (2 + η_j) =
            -((1 / 2) * η_j ^ 2 * u ^ 2 * (1 + η_j) ^ 2) := by ring
      calc delta2 - (1 / 2) * u ^ 2 * η_j ^ 2 * (1 + η_j) * (2 + η_j)
        ≤ (1 / 2) * η_j ^ 2 * u ^ 2 * (1 + η_j) -
            (1 / 2) * u ^ 2 * η_j ^ 2 * (1 + η_j) * (2 + η_j) := sub_le_sub_right hΔ_bound _
      _ = -((1 / 2) * η_j ^ 2 * u ^ 2 * (1 + η_j) ^ 2) := hmain
      _ ≤ -((1 / 2) * η_j ^ 2 * u ^ 2) := neg_le_neg hmul
    have hX2_le_u2 : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX_pos.le hu1 2
    have hlower : (1 / 2) * η_j ^ 2 * X ^ 2 ≤ |symSecondDiffPsiOneErr u η_j| := by
      have h1 : (1 / 2) * η_j ^ 2 * X ^ 2 ≤ (1 / 2) * η_j ^ 2 * u ^ 2 :=
        mul_le_mul_of_nonneg_left hX2_le_u2 (by positivity)
      exact h1.trans ((le_neg.mpr herr_le).trans (neg_le_abs _))
    calc (1 / 4 : ℝ) * η_j ^ 4 * X ^ 4
      = ((1 / 2) * η_j ^ 2 * X ^ 2) ^ 2 := by ring
    _ ≤ |symSecondDiffPsiOneErr u η_j| ^ 2 := pow_le_pow_left₀ (by positivity) hlower 2
    _ = (symSecondDiffPsiOneErr u η_j) ^ 2 := sq_abs _
  have hf_int :
      MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η_j) ^ 2)
        (Set.Icc X (3 * X)) :=
    integrableOn_symSecondDiffPsiOneErr_sq' hX_pos.le hη_pos.le
  have hI_int_lb :
      ∀ k ∈ S, (1 / 4 : ℝ) * η_j ^ 5 * X ^ 5 ≤
        ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η_j) ^ 2 := by
    intro k hk
    have hle_ab : (nthPrime k : ℝ) ≤ (nthPrime k : ℝ) + H_j / 8 := by linarith
    have hvol_ne_top : MeasureTheory.volume (I k) ≠ ⊤ := by
      dsimp [I]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hvol_real : MeasureTheory.volume.real (I k) = η_j * X := by
      dsimp [I, η_j]
      rw [Real.volume_real_Icc_of_le hle_ab]
      field_simp [hX_pos.ne']
      ring
    have hset := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Icc hvol_ne_top
      (hI_lower k hk) (hf_int.mono_set (hI_sub k hk))
    rw [hvol_real] at hset
    calc (1 / 4 : ℝ) * η_j ^ 5 * X ^ 5
      = ((1 / 4 : ℝ) * η_j ^ 4 * X ^ 4) * (η_j * X) := by ring
    _ ≤ ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η_j) ^ 2 := hset
  have hsum_int :
      (S.card : ℝ) * ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5) ≤
        ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η_j) ^ 2 := by
    have h1 :
        (S.card : ℝ) * ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5) ≤
          ∑ k ∈ S, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η_j) ^ 2 := by
      calc (S.card : ℝ) * ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5)
        = ∑ _k ∈ S, ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η_j) ^ 2 :=
            Finset.sum_le_sum hI_int_lb
    have h2 :
        ∑ k ∈ S, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η_j) ^ 2 =
          ∫ u : ℝ in ⋃ k ∈ S, I k, (symSecondDiffPsiOneErr u η_j) ^ 2 := by
      symm
      exact MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_Icc)
        hI_disj (fun k hk ↦ hf_int.mono_set (hI_sub k hk))
    have h3 :
        ∫ u : ℝ in ⋃ k ∈ S, I k, (symSecondDiffPsiOneErr u η_j) ^ 2 ≤
          ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η_j) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_set hf_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall ?_)
      intro u hu
      simp only [Set.mem_iUnion, exists_prop] at hu
      rcases hu with ⟨k, hk, huk⟩
      exact hI_sub k hk huk
    exact h1.trans (h2.le.trans h3)
  have hcomb :
      (S.card : ℝ) * ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5) ≤
        K * X ^ 4 * η_j ^ 3 * (Real.log X) ^ 2 := hsum_int.trans hL2_j
  have hcard_dyad :
      (S.card : ℝ) * (4 * H_j ^ 2) ≤ 1024 * K * X * (Real.log X) ^ 2 := by
    have hfac_pos : 0 < (1 / 4 : ℝ) * η_j ^ 5 * X ^ 5 := by positivity
    have hcard_le_div :
        (S.card : ℝ) ≤ (K * X ^ 4 * η_j ^ 3 * (Real.log X) ^ 2) /
          ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5) := (le_div_iff₀ hfac_pos).mpr hcomb
    have hmul_H :
        (S.card : ℝ) * (4 * H_j ^ 2) ≤
          ((K * X ^ 4 * η_j ^ 3 * (Real.log X) ^ 2) / ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5)) *
            (4 * H_j ^ 2) :=
      mul_le_mul_of_nonneg_right hcard_le_div (by positivity)
    have heq :
        ((K * X ^ 4 * η_j ^ 3 * (Real.log X) ^ 2) / ((1 / 4 : ℝ) * η_j ^ 5 * X ^ 5)) *
            (4 * H_j ^ 2) =
          1024 * K * X * (Real.log X) ^ 2 := by
      dsimp [η_j]
      field_simp [hX_pos.ne', hH_j_pos.ne']
      ring
    linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_le_2X : Real.log X ≤ Real.log (2 * X) :=
    Real.log_le_log hX_pos (by linarith)
  have hlogX_sq_le : (Real.log X) ^ 2 ≤ (Real.log (2 * X)) ^ 2 :=
    pow_le_pow_left₀ hlogX_pos.le hlogX_le_2X 2
  have hterm_dyad : ∀ k ∈ S, (primeGap k : ℝ) ^ 2 ≤ 4 * H_j ^ 2 := by
    intro k hk
    have hlt : (primeGap k : ℝ) < 2 * H_j := (hS_gap k hk).2
    have hsq : (primeGap k : ℝ) ^ 2 ≤ (2 * H_j) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 2
    linarith [show (2 * H_j) ^ 2 = 4 * H_j ^ 2 by ring]
  calc ∑ k ∈ S, (primeGap k : ℝ) ^ 2
    ≤ ∑ _k ∈ S, (4 * H_j ^ 2) := Finset.sum_le_sum hterm_dyad
  _ = (S.card : ℝ) * (4 * H_j ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  _ ≤ 1024 * K * X * (Real.log X) ^ 2 := hcard_dyad
  _ ≤ 1024 * K * X * (Real.log (2 * X)) ^ 2 := by
      refine mul_le_mul_of_nonneg_left hlogX_sq_le (by positivity)

private lemma sum_biUnion_le_sum {s : Finset ℕ} {t : ℕ → Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ j ∈ s, ∑ x ∈ t j, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
          ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
        have hsub : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by simp
        rw [hsub, Finset.sum_union disjoint_sdiff_self_right]
        exact add_le_add le_rfl
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ ↦ hf x))
      linarith

/-- **T44D.3 (Discharge of `SelbergSecondMomentBridge` from Sharp Second-Difference $L^2$ Moment)**:
Eliminates the final analytic RH/GRH bridge predicate in `Andrica/RH.lean`! -/
theorem exists_selbergSecondMomentBridge_of_sharp_L2
    (hL2_sharp : RiemannHypothesis →
      ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
        (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
          K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ SelbergSecondMomentBridge C := by
  by_cases hRH : RiemannHypothesis
  swap
  · exact ⟨0, le_rfl, fun h ↦ absurd h hRH⟩
  obtain ⟨K, hK, hL2⟩ := hL2_sharp hRH
  obtain ⟨c, hc, N₀, hCram⟩ := exists_cramerGapBridge
  set X_max : ℝ := max (max ((2 : ℝ) ^ (28 : ℕ)) (nthPrime N₀ : ℝ)) ((64 * (c + 1)) ^ 4)
  have hX_max_ge_28 : (2 : ℝ) ^ (28 : ℕ) ≤ X_max := (le_max_left _ _).trans (le_max_left _ _)
  have hX_max_pos : 0 < X_max := by
    have : (0 : ℝ) < (2 : ℝ) ^ (28 : ℕ) := by positivity
    linarith
  set C_low : ℝ := 12 * X_max ^ 3 / 100000
  set C_med : ℝ := 2097152
  set C_hi : ℝ := 2048 * K
  refine ⟨C_low + C_med + C_hi, by positivity, ?_⟩
  intro _hRH N X hX_100k
  set shell : Finset ℕ :=
    Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X) (Finset.range N)
  have hX_pos : 0 < X := by linarith
  have hlog2X_ge_one : 1 ≤ Real.log (2 * X) := by
    have h4 : (4 : ℝ) ≤ 2 * X := by linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h1 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h4
    linarith
  rcases le_or_gt X X_max with hX_le | hX_gt
  · have hsub_range : shell ⊆ Finset.range (⌊2 * X_max⌋₊ + 1) := by
      intro k hk
      have hk_lt : (nthPrime k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2
      have hk_add : k + 2 ≤ nthPrime k := Nat.add_two_le_nth_prime k
      have hk_real : (k : ℝ) < 2 * X_max := by
        have : (k : ℝ) + 2 ≤ (nthPrime k : ℝ) := by exact_mod_cast hk_add
        linarith
      have hfl : k ≤ ⌊2 * X_max⌋₊ := Nat.le_floor hk_real.le
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hfl)
    have hcard_le : (shell.card : ℝ) ≤ 3 * X_max := by
      have hc1 : (shell.card : ℝ) ≤ ((⌊2 * X_max⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_range).trans (by rw [Finset.card_range])
      have hc2 : (⌊2 * X_max⌋₊ : ℝ) ≤ 2 * X_max := Nat.floor_le (by positivity)
      have h1_le : 1 ≤ X_max := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) := by norm_num
        linarith
      push_cast at hc1
      linarith
    have hterm_le : ∀ k ∈ shell, (primeGap k : ℝ) ^ 2 ≤ (2 * X_max) ^ 2 := by
      intro k hk
      have hk_lt : (nthPrime k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2
      have hgap_lt : (primeGap k : ℝ) < 2 * X_max :=
        (primeGap_lt_nthPrime k).trans (by linarith)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hgap_lt.le 2
    have hsum_low : ∑ k ∈ shell, (primeGap k : ℝ) ^ 2 ≤ 12 * X_max ^ 3 := by
      calc ∑ k ∈ shell, (primeGap k : ℝ) ^ 2
        ≤ ∑ _k ∈ shell, (2 * X_max) ^ 2 := Finset.sum_le_sum hterm_le
      _ = (shell.card : ℝ) * (2 * X_max) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * X_max) * (2 * X_max) ^ 2 := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 12 * X_max ^ 3 := by ring
    have hlog_pow_ge : 1 ≤ (Real.log (2 * X)) ^ 3 := one_le_pow₀ hlog2X_ge_one
    have hscale :
        12 * X_max ^ 3 ≤ C_low * X * (Real.log (2 * X)) ^ 3 := by
      have h1 : 12 * X_max ^ 3 = C_low * 100000 * 1 := by
        dsimp [C_low]
        ring
      have h2 : C_low * 100000 * 1 ≤ C_low * X * (Real.log (2 * X)) ^ 3 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hX_100k (by positivity))
          hlog_pow_ge (by norm_num) (by positivity)
      linarith
    have hC_le : C_low ≤ C_low + C_med + C_hi := by
      have : 0 ≤ C_med + C_hi := by positivity
      linarith
    calc ∑ k ∈ shell, (primeGap k : ℝ) ^ 2
      ≤ C_low * X * (Real.log (2 * X)) ^ 3 := hsum_low.trans hscale
    _ ≤ (C_low + C_med + C_hi) * X * (Real.log (2 * X)) ^ 3 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hX_pos.le) (by positivity)
  · have hX_ge_28 : (2 : ℝ) ^ (28 : ℕ) ≤ X := hX_max_ge_28.trans hX_gt.le
    have hX_quarter_ge : (128 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
      calc (128 : ℝ) = ((128 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
      _ ≤ X ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num at hX_ge_28 ⊢; linarith) (by norm_num)
    have hX_N0 : (nthPrime N₀ : ℝ) < X :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hX_gt
    have hX_c : (64 * (c + 1)) ^ 4 < X :=
      lt_of_le_of_lt (le_max_right _ _) hX_gt
    have hX_c_quarter : 64 * (c + 1) ≤ X ^ (1 / 4 : ℝ) := by
      calc 64 * (c + 1) = ((64 * (c + 1)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
      _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hX_c.le (by norm_num)
    have hgap_cramer : ∀ k ∈ shell, (primeGap k : ℝ) ≤ X / 4 := by
      intro k hk
      have hk_mem := (Finset.mem_filter.mp hk).2
      have hN0_lt_p : nthPrime N₀ < nthPrime k := by
        exact_mod_cast hX_N0.trans_le hk_mem.1
      have hN0_lt_k : N₀ < k :=
        (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hN0_lt_p
      have hcram := hCram hRH k hN0_lt_k.le
      have hp_pos : (0 : ℝ) < (nthPrime k : ℝ) := by linarith [hk_mem.1]
      have hsqrt_le : Real.sqrt (nthPrime k : ℝ) ≤ Real.sqrt (2 * X) :=
        Real.sqrt_le_sqrt hk_mem.2.le
      have hlog_le : Real.log (nthPrime k : ℝ) ≤ Real.log (2 * X) :=
        Real.log_le_log hp_pos hk_mem.2.le
      have h1 : (primeGap k : ℝ) ≤ c * Real.sqrt (2 * X) * Real.log (2 * X) := by
        have hmul : c * Real.sqrt (nthPrime k : ℝ) * Real.log (nthPrime k : ℝ) ≤
            c * Real.sqrt (2 * X) * Real.log (2 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hc.le) hlog_le
            (Real.log_nonneg (by linarith [two_le_nthPrime k])) (by positivity)
        exact hcram.trans hmul
      have hlog2X_rpow : Real.log (2 * X) ≤ 4 * (2 * X) ^ (1 / 4 : ℝ) :=
        log_le_four_rpow_quarter (by positivity)
      have h2X_sqrt : Real.sqrt (2 * X) = (2 * X) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h2X_prod : (2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 4 : ℝ) = (2 * X) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        norm_num
      have h2_34 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by norm_num
      have h2X_34 : (2 * X) ^ (3 / 4 : ℝ) ≤ 2 * X ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hX_pos.le]
        exact mul_le_mul_of_nonneg_right h2_34 (by positivity)
      have hc_bound : 8 * c ≤ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by linarith
      have hX_split : (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) = X / 4 := by
        have hmul : X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) = X := by
          rw [← Real.rpow_add hX_pos]
          norm_num
        linarith
      calc (primeGap k : ℝ)
        ≤ c * Real.sqrt (2 * X) * Real.log (2 * X) := h1
      _ ≤ c * (2 * X) ^ (1 / 2 : ℝ) * (4 * (2 * X) ^ (1 / 4 : ℝ)) := by
          rw [h2X_sqrt]
          exact mul_le_mul_of_nonneg_left hlog2X_rpow (by positivity)
      _ = 4 * c * ((2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 4 : ℝ)) := by ring
      _ = 4 * c * (2 * X) ^ (3 / 4 : ℝ) := by rw [h2X_prod]
      _ ≤ 4 * c * (2 * X ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h2X_34 (by positivity)
      _ = (8 * c) * X ^ (3 / 4 : ℝ) := by ring
      _ ≤ ((1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) * X ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hc_bound (by positivity)
      _ = X / 4 := hX_split
    set H₀ : ℝ := 128 * (Real.log (8 * X)) ^ 2
    have hlog8X_ge_one : 1 ≤ Real.log (8 * X) := by
      have h8 : (4 : ℝ) ≤ 8 * X := by linarith
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        norm_num
      have h1 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2 : Real.log 4 ≤ Real.log (8 * X) := Real.log_le_log (by norm_num) h8
      linarith
    have hH₀_ge : 128 ≤ H₀ := by
      dsimp [H₀]
      have : 1 ≤ (Real.log (8 * X)) ^ 2 := one_le_pow₀ hlog8X_ge_one
      linarith
    have hH₀_pos : 0 < H₀ := by linarith
    set shell_small : Finset ℕ := Finset.filter (fun k ↦ (primeGap k : ℝ) ≤ H₀) shell
    set shell_large : Finset ℕ := Finset.filter (fun k ↦ H₀ < (primeGap k : ℝ)) shell
    have hsplit : shell ⊆ shell_small ∪ shell_large := by
      intro k hk
      rcases le_or_gt (primeGap k : ℝ) H₀ with hle | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hgt⟩)
    have hsum_split :
        ∑ k ∈ shell, (primeGap k : ℝ) ^ 2 ≤
          (∑ k ∈ shell_small, (primeGap k : ℝ) ^ 2) +
            (∑ k ∈ shell_large, (primeGap k : ℝ) ^ 2) := by
      have hdisj : Disjoint shell_small shell_large := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 : (primeGap k : ℝ) ≤ H₀ := (Finset.mem_filter.mp hk1).2
        have h2 : H₀ < (primeGap k : ℝ) := (Finset.mem_filter.mp hk2).2
        linarith
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ ↦ sq_nonneg _)
    have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
    have hlog2X_le_2logX : Real.log (2 * X) ≤ 2 * Real.log X := by
      have h2X : Real.log (2 * X) = Real.log 2 + Real.log X :=
        Real.log_mul (by norm_num) hX_pos.ne'
      have hlog2_le : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlog8X_le_2log2X : Real.log (8 * X) ≤ 2 * Real.log (2 * X) := by
      have h8X : 8 * X = 4 * (2 * X) := by ring
      rw [h8X, Real.log_mul (by norm_num) (by positivity)]
      have hlog4_le : Real.log 4 ≤ Real.log (2 * X) :=
        Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hsmall_bound :
        ∑ k ∈ shell_small, (primeGap k : ℝ) ^ 2 ≤ C_med * X * (Real.log (2 * X)) ^ 3 := by
      have hH₀_le : H₀ ≤ 512 * (Real.log (2 * X)) ^ 2 := by
        dsimp [H₀]
        have hsq : (Real.log (8 * X)) ^ 2 ≤ (2 * Real.log (2 * X)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hlog8X_le_2log2X 2
        linarith
      have hterm_small : ∀ k ∈ shell_small,
          (primeGap k : ℝ) ^ 2 ≤ 262144 * (Real.log (2 * X)) ^ 4 := by
        intro k hk
        have hle : (primeGap k : ℝ) ≤ H₀ := (Finset.mem_filter.mp hk).2
        have hle2 : (primeGap k : ℝ) ≤ 512 * (Real.log (2 * X)) ^ 2 := hle.trans hH₀_le
        have hsq : (primeGap k : ℝ) ^ 2 ≤ (512 * (Real.log (2 * X)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle2 2
        linarith [show (512 * (Real.log (2 * X)) ^ 2) ^ 2 = 262144 * (Real.log (2 * X)) ^ 4 by ring]
      have hcard_shell : (shell_small.card : ℝ) ≤ 4 * X / Real.log X := by
        have hsub_shell : shell_small ⊆ shell := Finset.filter_subset _ _
        have hc : (shell_small.card : ℝ) ≤ (shell.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_shell
        exact hc.trans (card_dyadic_prime_shell_le N (by linarith : (2 : ℝ) ≤ X))
      calc ∑ k ∈ shell_small, (primeGap k : ℝ) ^ 2
        ≤ ∑ _k ∈ shell_small, (262144 * (Real.log (2 * X)) ^ 4) := Finset.sum_le_sum hterm_small
      _ = (shell_small.card : ℝ) * (262144 * (Real.log (2 * X)) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * X / Real.log X) * (262144 * (Real.log (2 * X)) ^ 4) :=
          mul_le_mul_of_nonneg_right hcard_shell (by positivity)
      _ ≤ (4 * X / Real.log X) * (262144 * ((2 * Real.log X) * (Real.log (2 * X)) ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow4 : (Real.log (2 * X)) ^ 4 = Real.log (2 * X) * (Real.log (2 * X)) ^ 3 := by ring
          rw [hpow4]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlog2X_le_2logX (by positivity)) (by norm_num)
      _ = C_med * X * (Real.log (2 * X)) ^ 3 := by
          dsimp [C_med]
          field_simp [hlogX_pos.ne']
          ring
    set L_gap : ℕ := Nat.log 2 ⌊X⌋₊
    let dyad : ℕ → Finset ℕ := fun j ↦
      Finset.filter
        (fun k ↦ H₀ * (2 : ℝ) ^ j ≤ (primeGap k : ℝ) ∧
          (primeGap k : ℝ) < 2 * (H₀ * (2 : ℝ) ^ j))
        shell_large
    have hlarge_sub : shell_large ⊆ (Finset.range (L_gap + 1)).biUnion dyad := by
      intro k hk
      have hk_shell : k ∈ shell := (Finset.mem_filter.mp hk).1
      have hk_gt : H₀ < (primeGap k : ℝ) := (Finset.mem_filter.mp hk).2
      have hk_le_q : (primeGap k : ℝ) ≤ X / 4 := hgap_cramer k hk_shell
      set qk : ℕ := ⌊(primeGap k : ℝ) / H₀⌋₊
      have h1_lt : 1 < (primeGap k : ℝ) / H₀ := (one_lt_div hH₀_pos).mpr hk_gt
      have hqk_ge1 : 1 ≤ qk := Nat.le_floor (by simpa using h1_lt.le)
      have hqk_ne : qk ≠ 0 := by omega
      have hqk_le_X : qk ≤ ⌊X⌋₊ := by
        refine Nat.floor_mono ?_
        have hdiv1 : (primeGap k : ℝ) / H₀ ≤ (primeGap k : ℝ) :=
          div_le_self (Nat.cast_nonneg _) (by linarith)
        linarith
      set j : ℕ := Nat.log 2 qk
      have hj_le : j ≤ L_gap :=
        Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hqk_ne).trans hqk_le_X)
      have hpow_le : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
      have hlt_pow : qk < 2 ^ (j + 1) :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
      have hlow_real : H₀ * (2 : ℝ) ^ j ≤ (primeGap k : ℝ) := by
        have h1 : ((2 ^ j : ℕ) : ℝ) ≤ (qk : ℝ) := by exact_mod_cast hpow_le
        have h2 : (qk : ℝ) ≤ (primeGap k : ℝ) / H₀ := Nat.floor_le (by positivity)
        have h3 : (2 : ℝ) ^ j ≤ (primeGap k : ℝ) / H₀ := by
          push_cast at h1
          exact h1.trans h2
        have h4 : (2 : ℝ) ^ j * H₀ ≤ (primeGap k : ℝ) := (le_div_iff₀ hH₀_pos).mp h3
        linarith
      have hhigh_real : (primeGap k : ℝ) < 2 * (H₀ * (2 : ℝ) ^ j) := by
        have h1 : (primeGap k : ℝ) / H₀ < (qk : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (qk + 1 : ℕ) ≤ 2 ^ (j + 1) := hlt_pow
        have h3 : (qk : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast h2
        have h4 : (primeGap k : ℝ) / H₀ < 2 * (2 : ℝ) ^ j := by
          have : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ']
          linarith
        calc (primeGap k : ℝ) = ((primeGap k : ℝ) / H₀) * H₀ := by
              field_simp [hH₀_pos.ne']
          _ < (2 * (2 : ℝ) ^ j) * H₀ := mul_lt_mul_of_pos_right h4 hH₀_pos
          _ = 2 * (H₀ * (2 : ℝ) ^ j) := by ring
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), ?_⟩
      exact Finset.mem_filter.mpr ⟨hk, hlow_real, hhigh_real⟩
    have hdyad_bound :
        ∀ j ∈ Finset.range (L_gap + 1),
          ∑ k ∈ dyad j, (primeGap k : ℝ) ^ 2 ≤ 1024 * K * X * (Real.log (2 * X)) ^ 2 := by
      intro j _hj
      set H_j : ℝ := H₀ * (2 : ℝ) ^ j
      by_cases hH_j_le : H_j ≤ X / 4
      swap
      · have hempty : dyad j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          have hk_large : k ∈ shell_large := (Finset.mem_filter.mp hk).1
          have hk_shell : k ∈ shell := (Finset.mem_filter.mp hk_large).1
          have h1 : H_j ≤ (primeGap k : ℝ) := (Finset.mem_filter.mp hk).2.1
          have h2 : (primeGap k : ℝ) ≤ X / 4 := hgap_cramer k hk_shell
          linarith
        rw [hempty, Finset.sum_empty]
        positivity
      have hH_j_ge_H₀ : H₀ ≤ H_j :=
        le_mul_of_one_le_right hH₀_pos.le (one_le_pow₀ (by norm_num))
      refine dyad_shell_sum_le hX_pos hX_100k hK hL2 hH₀_ge rfl hH_j_ge_H₀ hH_j_le
        hX_quarter_ge ?_ ?_
      · intro k hk
        have hk_large : k ∈ shell_large := (Finset.mem_filter.mp hk).1
        have hk_shell : k ∈ shell := (Finset.mem_filter.mp hk_large).1
        exact (Finset.mem_filter.mp hk_shell).2
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
    have hL_gap_bound : ((L_gap + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * X) := by
      have hfl_pos : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr (by linarith)
      have h2L : 2 ^ L_gap ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 hfl_pos.ne'
      have h2L_real : (2 : ℝ) ^ L_gap ≤ X := by
        have hcast : ((2 ^ L_gap : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := Nat.cast_le.mpr h2L
        push_cast at hcast
        exact hcast.trans (Nat.floor_le hX_pos.le)
      have h2L1_real : (2 : ℝ) ^ (L_gap + 1) ≤ 2 * X := by
        rw [pow_succ']
        linarith
      have hlog_mul : ((L_gap + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * X) :=
        Real.le_log_of_pow_le (by norm_num) h2L1_real
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hhalf_lt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hlarge_bound :
        ∑ k ∈ shell_large, (primeGap k : ℝ) ^ 2 ≤ C_hi * X * (Real.log (2 * X)) ^ 3 := by
      calc ∑ k ∈ shell_large, (primeGap k : ℝ) ^ 2
        ≤ ∑ k ∈ (Finset.range (L_gap + 1)).biUnion dyad, (primeGap k : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hlarge_sub (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (L_gap + 1), ∑ k ∈ dyad j, (primeGap k : ℝ) ^ 2 :=
            sum_biUnion_le_sum (fun _ ↦ sq_nonneg _)
      _ ≤ ∑ _j ∈ Finset.range (L_gap + 1), (1024 * K * X * (Real.log (2 * X)) ^ 2) :=
            Finset.sum_le_sum hdyad_bound
      _ = ((L_gap + 1 : ℕ) : ℝ) * (1024 * K * X * (Real.log (2 * X)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * Real.log (2 * X)) * (1024 * K * X * (Real.log (2 * X)) ^ 2) :=
            mul_le_mul_of_nonneg_right hL_gap_bound (by positivity)
      _ = C_hi * X * (Real.log (2 * X)) ^ 3 := by
            dsimp [C_hi]
            ring
    have hC_le : C_med + C_hi ≤ C_low + C_med + C_hi := by
      have : 0 ≤ C_low := by positivity
      linarith
    calc ∑ k ∈ shell, (primeGap k : ℝ) ^ 2
      ≤ (∑ k ∈ shell_small, (primeGap k : ℝ) ^ 2) +
          (∑ k ∈ shell_large, (primeGap k : ℝ) ^ 2) := hsum_split
    _ ≤ C_med * X * (Real.log (2 * X)) ^ 3 + C_hi * X * (Real.log (2 * X)) ^ 3 :=
          add_le_add hsmall_bound hlarge_bound
    _ = (C_med + C_hi) * X * (Real.log (2 * X)) ^ 3 := by ring
    _ ≤ (C_low + C_med + C_hi) * X * (Real.log (2 * X)) ^ 3 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hX_pos.le)
            (by positivity)


/-- **T44D.4 (Independent Quarter-Line Residue Proof of `SelbergSecondMomentBridge`)**:
Instantiates `exists_selbergSecondMomentBridge_of_sharp_L2` with `exists_symSecondDiff_sharp_L2_of_rh`
(`X ≥ 100,000`)! -/
theorem exists_selbergSecondMomentBridge_quarterLine :
    ∃ C : ℝ, 0 ≤ C ∧ SelbergSecondMomentBridge C :=
  exists_selbergSecondMomentBridge_of_sharp_L2 exists_symSecondDiff_sharp_L2_of_rh

end Andrica
