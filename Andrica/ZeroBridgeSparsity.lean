import Andrica.SmoothedPerron
import Andrica.GaussianPlancherel
import Andrica.PhaseTransition
import Andrica.RH
import Andrica.Counterexample
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Task T40 — Prime-Free Second-Difference Lower Bound & Zero-Bridge Global `O(log⁵ p_N)` Sparsity

Isolated Neon proof task for `Andrica/ZeroBridgeSparsity.lean` (Stage II, Wave 10).
Keep all public `def` and `theorem` names and signatures below byte-for-byte unchanged.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Centered Cesàro Chebyshev function `ψ₁(y) - (y - 1)^2 / 2` (matches `T39`). -/
noncomputable def psiOneCentered' (y : ℝ) : ℝ :=
  psiOne y - (y - 1) ^ 2 / 2

/-- Constant-annihilating symmetric multiplicative second difference of `psiOneCentered'` (matches `T39`). -/
noncomputable def symSecondDiffPsiOneErr' (u η : ℝ) : ℝ :=
  psiOneCentered' (u * (1 + η) ^ 2) -
    (2 + η) * psiOneCentered' (u * (1 + η)) +
    (1 + η) * psiOneCentered' u

/-- **T40a (Prime-Power `ψ` Jump Bound on Prime-Free Short Intervals)**:
Whenever `2 ≤ a ≤ b`, `b - a ≤ 2 * √a`, and `Chebyshev.theta b = Chebyshev.theta a` (zero primes in
`(⌊a⌋₊, ⌊b⌋₊]`), `Chebyshev.psi_eq_sum_theta'` and `rpow_sub_rpow_le_of_pos` imply that at most one
`k`-th prime power lies in `(a, b]` for each `k ≥ 2`, yielding `0 ≤ ψ b - ψ a ≤ 2 * (log b)^2`. -/
theorem psi_sub_psi_le_two_log_sq_of_primeFree {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hgap : b - a ≤ 2 * Real.sqrt a)
    (hno_primes : Chebyshev.theta b = Chebyshev.theta a) :
    0 ≤ Chebyshev.psi b - Chebyshev.psi a ∧
      Chebyshev.psi b - Chebyshev.psi a ≤ 2 * (Real.log b) ^ 2 := by
  refine ⟨sub_nonneg.mpr (Chebyshev.psi_mono hab), ?_⟩
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hb2 : 2 ≤ b := ha.trans hab
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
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
  have hterm_le :
      ∀ k ∈ Finset.Icc 2 N,
        Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log b := by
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
    have ha_rpow_le : a ^ (α - 1) ≤ a ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have ha_neg_half : a ^ (-1 / 2 : ℝ) = (Real.sqrt a)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le]
      ring_nf
    have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hdiff_le_one : b ^ α - a ^ α ≤ 1 := by
      calc b ^ α - a ^ α
        ≤ α * a ^ (α - 1) * (b - a) := hmvt
      _ ≤ (1 / 2) * (Real.sqrt a)⁻¹ * (2 * Real.sqrt a) := by
          have h1 : α * a ^ (α - 1) ≤ (1 / 2) * (Real.sqrt a)⁻¹ := by
            rw [← ha_neg_half]
            exact mul_le_mul hα_half ha_rpow_le (by positivity) (by norm_num)
          exact mul_le_mul h1 hgap (sub_nonneg.mpr hab) (by positivity)
      _ = 1 := by field_simp [hsqrt_pos.ne']
    have harpow_le : a ^ α ≤ b ^ α := Real.rpow_le_rpow ha_pos.le hab hα0.le
    have hfl_le : ⌊a ^ α⌋₊ ≤ ⌊b ^ α⌋₊ := Nat.floor_mono harpow_le
    have hfl_lt : ⌊b ^ α⌋₊ < ⌊a ^ α⌋₊ + 2 := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      have h1 : a ^ α < (⌊a ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (a ^ α)
      push_cast
      linarith
    have hfl_succ : ⌊b ^ α⌋₊ ≤ ⌊a ^ α⌋₊ + 1 := by omega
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
          Real.log (p : ℝ) ≤ Real.log b := by
      intro p hp
      have hp_mem := Finset.mem_Ioc.mp (hsdiff_sub hp)
      have hp_le_b : (p : ℝ) ≤ b := by
        have hp_fl : (p : ℝ) ≤ (⌊b ^ α⌋₊ : ℝ) := by exact_mod_cast hp_mem.2
        have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
        have hb_rpow : b ^ α ≤ b ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hα1.le
        simpa using hp_fl.trans (hfl_b.trans hb_rpow)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp_mem.1
        exact_mod_cast this
      exact Real.log_le_log hp_pos hp_le_b
    calc
      ∑ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
          (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime, Real.log b :=
          Finset.sum_le_sum hpt_le
      _ = (((Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime).card : ℝ) * Real.log b := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) * Real.log b := by
          refine mul_le_mul_of_nonneg_right ?_ hlogb_nonneg
          exact_mod_cast Finset.card_le_card hsdiff_sub
      _ ≤ 1 * Real.log b := by
          refine mul_le_mul_of_nonneg_right ?_ hlogb_nonneg
          have hcard : (Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊).card ≤ 1 := by
            rw [Nat.card_Ioc]
            omega
          exact_mod_cast hcard
      _ = Real.log b := one_mul _
  have hcard_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log b := by
    have hcardN : (Finset.Icc 2 N).card ≤ N := by
      rw [Nat.card_Icc]
      omega
    have hcard_real : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
    have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogb_nonneg hlog2_pos.le)
    have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hdiv_le : Real.log b / Real.log 2 ≤ 2 * Real.log b := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    exact hcard_real.trans (hN_real.trans hdiv_le)
  calc
    ∑ k ∈ Finset.Icc 2 N,
        (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))))
      ≤ ∑ _k ∈ Finset.Icc 2 N, Real.log b := Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc 2 N).card : ℝ) * Real.log b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log b) * Real.log b := mul_le_mul_of_nonneg_right hcard_le hlogb_nonneg
    _ = 2 * (Real.log b) ^ 2 := by ring

/-- **T40b (Symmetric Second-Difference Lower Bound on Prime-Free Windows Above `2 ^ 48`)**:
For `X ≥ 2 ^ 48`, `X ≤ u ≤ 3 * X`, and `η = 1 / (4 * √X)`, if `(u, u * (1 + η)^2]` contains no primes
(`Chebyshev.theta (u * (1 + η)^2) = Chebyshev.theta u`), then the quadratic main term
`(1 / 2) * u^2 * η^2 * (1 + η) * (2 + η) ≥ η^2 * u^2` dominates the `O(η * u * (log u)^2)` prime-power
contribution (`q8 = (4 * X)^(1/8)`), forcing `(1 / 2) * η ^ 2 * u ^ 2 ≤ |symSecondDiffPsiOneErr' u η|`. -/
theorem half_eta_sq_mul_sq_le_abs_symSecondDiff_of_primeFree {X u : ℝ}
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hu1 : X ≤ u) (hu2 : u ≤ 3 * X)
    (hno_primes : Chebyshev.theta (u * (1 + 1 / (4 * Real.sqrt X)) ^ 2) = Chebyshev.theta u) :
    let η : ℝ := 1 / (4 * Real.sqrt X)
    (1 / 2) * η ^ 2 * u ^ 2 ≤ |symSecondDiffPsiOneErr' u η| := by
  intro η
  have hX_pos : 0 < X := by
    have : (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) := by positivity
    linarith
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hu_pos : 0 < u := lt_of_lt_of_le hX_pos hu1
  have hsqrtX_ge : (2 : ℝ) ^ (24 : ℕ) ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ))]
    refine Real.sqrt_le_sqrt ?_
    calc ((2 : ℝ) ^ (24 : ℕ)) ^ 2 = (2 : ℝ) ^ (48 : ℕ) := by norm_num
      _ ≤ X := hX
  have hη_le : η ≤ 1 / 10 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h24 : (10 : ℝ) ≤ 4 * (2 : ℝ) ^ (24 : ℕ) := by norm_num
    linarith
  set delta2 : ℝ :=
    psiOne (u * (1 + η) ^ 2) - (2 + η) * psiOne (u * (1 + η)) + (1 + η) * psiOne u
  have herr_eq :
      symSecondDiffPsiOneErr' u η = delta2 - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) := by
    unfold symSecondDiffPsiOneErr' psiOneCentered'
    dsimp [delta2]
    ring
  set h₁ : ℝ := η * u
  set h₂ : ℝ := (1 + η) * h₁
  have hh₁ : 0 < h₁ := mul_pos hη_pos hu_pos
  have hh₂ : 0 < h₂ := mul_pos (by linarith) hh₁
  have hfwd1 := psi_le_psiOne_forward_diff u hh₁
  have hbwd2 := psiOne_backward_diff_le_psi (u * (1 + η) ^ 2) hh₂
  have hu_add1 : u + h₁ = u * (1 + η) := by dsimp [h₁]; ring
  have hu_sub2 : u * (1 + η) ^ 2 - h₂ = u * (1 + η) := by dsimp [h₂, h₁]; ring
  rw [hu_add1] at hfwd1
  rw [hu_sub2] at hbwd2
  have hΔ_upper : delta2 ≤ h₂ * (Chebyshev.psi (u * (1 + η) ^ 2) - Chebyshev.psi u) := by
    have hdiff_le :
        (psiOne (u * (1 + η) ^ 2) - psiOne (u * (1 + η))) / h₂ -
          (psiOne (u * (1 + η)) - psiOne u) / h₁ ≤
            Chebyshev.psi (u * (1 + η) ^ 2) - Chebyshev.psi u :=
      sub_le_sub hbwd2 hfwd1
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hh₂.le
    have hdiv_eq :
        h₂ * ((psiOne (u * (1 + η) ^ 2) - psiOne (u * (1 + η))) / h₂ -
            (psiOne (u * (1 + η)) - psiOne u) / h₁) = delta2 := by
      dsimp [delta2, h₂]
      field_simp [hh₁.ne', (by linarith : (1 + η) ≠ 0)]
      ring
    linarith
  have hua : 2 ≤ u := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hu_le_b : u ≤ u * (1 + η) ^ 2 := by
    have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith
    exact le_mul_of_one_le_right hu_pos.le h1
  have hgap : u * (1 + η) ^ 2 - u ≤ 2 * Real.sqrt u := by
    have hu_η : u * η ≤ (3 / 4) * Real.sqrt X := by
      dsimp [η]
      have hX_div : X / Real.sqrt X = Real.sqrt X :=
        (div_eq_iff hsqrtX_pos.ne').mpr (Real.mul_self_sqrt hX_pos.le).symm
      calc u * (1 / (4 * Real.sqrt X)) = u / (4 * Real.sqrt X) := by ring
        _ ≤ (3 * X) / (4 * Real.sqrt X) := div_le_div_of_nonneg_right hu2 (by positivity)
        _ = (3 / 4) * (X / Real.sqrt X) := by ring
        _ = (3 / 4) * Real.sqrt X := by rw [hX_div]
    have hsqrt_le : Real.sqrt X ≤ Real.sqrt u := Real.sqrt_le_sqrt hu1
    have hquad_η : 2 * η + η ^ 2 ≤ (9 / 4) * η := by nlinarith
    calc u * (1 + η) ^ 2 - u = u * (2 * η + η ^ 2) := by ring
      _ ≤ u * ((9 / 4) * η) := mul_le_mul_of_nonneg_left hquad_η hu_pos.le
      _ = (9 / 4) * (u * η) := by ring
      _ ≤ (9 / 4) * ((3 / 4) * Real.sqrt X) := by linarith
      _ ≤ 2 * Real.sqrt u := by linarith
  have hpsi_diff := (psi_sub_psi_le_two_log_sq_of_primeFree hua hu_le_b hgap hno_primes).2
  have hb_le_4X : u * (1 + η) ^ 2 ≤ 4 * X := by
    have hsq_le : (1 + η) ^ 2 ≤ 4 / 3 := by nlinarith
    calc u * (1 + η) ^ 2 ≤ (3 * X) * (4 / 3) := by
          exact mul_le_mul hu2 hsq_le (by positivity) (by positivity)
      _ = 4 * X := by ring
  set q8 : ℝ := (4 * X) ^ (1 / 8 : ℝ)
  have hq8_pos : 0 < q8 := by dsimp [q8]; positivity
  have hq8_pow : q8 ^ (8 : ℕ) = 4 * X := by
    dsimp [q8]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog_le : Real.log (u * (1 + η) ^ 2) ≤ 8 * q8 := by
    have hb_pos : 0 < u * (1 + η) ^ 2 := by positivity
    calc Real.log (u * (1 + η) ^ 2) ≤ Real.log (4 * X) := Real.log_le_log hb_pos hb_le_4X
      _ = Real.log (q8 ^ (8 : ℕ)) := by rw [hq8_pow]
      _ = 8 * Real.log q8 := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (q8 - 1) := by linarith [Real.log_le_sub_one_of_pos hq8_pos]
      _ ≤ 8 * q8 := by linarith
  have hlog_nonneg : 0 ≤ Real.log (u * (1 + η) ^ 2) := Real.log_nonneg (by linarith)
  have hlog_sq_le : (Real.log (u * (1 + η) ^ 2)) ^ 2 ≤ 64 * q8 ^ 2 := by
    calc (Real.log (u * (1 + η) ^ 2)) ^ 2 ≤ (8 * q8) ^ 2 :=
          sq_le_sq' (by linarith) hlog_le
      _ = 64 * q8 ^ 2 := by ring
  have hq8_sq : q8 ^ 2 = (4 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    dsimp [q8]
    calc ((4 * X) ^ (1 / 8 : ℝ)) ^ 2
      = ((4 * X) ^ (1 / 8 : ℝ)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ = (4 * X) ^ ((1 / 8 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_mul (by positivity)]
    _ = (4 * X) ^ (1 / 4 : ℝ) := by norm_num
    _ = (4 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hX_pos.le
  have h4_rpow : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hX_quarter_ge : (4096 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    calc (4096 : ℝ) = ((4096 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ X ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num at hX ⊢; linarith) (by norm_num)
  have hsqrtX_eq : Real.sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]
    norm_num
  have hlog_vs_eta_u : 2 * (Real.log (u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 2) * η * u := by
    have hX4_nonneg : 0 ≤ X ^ (1 / 4 : ℝ) := by positivity
    have hleft : 2 * (Real.log (u * (1 + η) ^ 2)) ^ 2 ≤ 256 * X ^ (1 / 4 : ℝ) := by
      calc 2 * (Real.log (u * (1 + η) ^ 2)) ^ 2
        ≤ 2 * (64 * q8 ^ 2) := mul_le_mul_of_nonneg_left hlog_sq_le (by norm_num)
      _ = 128 * ((4 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by rw [hq8_sq]; ring
      _ ≤ 128 * (2 * X ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4_rpow hX4_nonneg) (by norm_num)
      _ = 256 * X ^ (1 / 4 : ℝ) := by ring
    have hright : 512 * X ^ (1 / 4 : ℝ) ≤ (1 / 2) * η * u := by
      have h1 : 512 * X ^ (1 / 4 : ℝ) ≤ (1 / 8) * Real.sqrt X := by
        rw [hsqrtX_eq]
        calc 512 * X ^ (1 / 4 : ℝ) = (1 / 8) * (4096 * X ^ (1 / 4 : ℝ)) := by ring
          _ ≤ (1 / 8) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_quarter_ge hX4_nonneg)
                (by norm_num)
          _ = (1 / 8) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := rfl
      have h2 : (1 / 8) * Real.sqrt X ≤ (1 / 2) * η * X := by
        dsimp [η]
        have hX_div : X / Real.sqrt X = Real.sqrt X :=
          (div_eq_iff hsqrtX_pos.ne').mpr (Real.mul_self_sqrt hX_pos.le).symm
        refine le_of_eq ?_
        conv_lhs => rw [← hX_div]
        field_simp [hsqrtX_pos.ne']
        ring
      have h3 : (1 / 2) * η * X ≤ (1 / 2) * η * u :=
        mul_le_mul_of_nonneg_left hu1 (by positivity)
      exact h1.trans (h2.trans h3)
    have hmid : 256 * X ^ (1 / 4 : ℝ) ≤ 512 * X ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) hX4_nonneg
    exact hleft.trans (hmid.trans hright)
  have hΔ_bound : delta2 ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by
    calc delta2 ≤ h₂ * (Chebyshev.psi (u * (1 + η) ^ 2) - Chebyshev.psi u) := hΔ_upper
      _ ≤ h₂ * (2 * (Real.log (u * (1 + η) ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hpsi_diff hh₂.le
      _ ≤ h₂ * ((1 / 2) * η * u) := mul_le_mul_of_nonneg_left hlog_vs_eta_u hh₂.le
      _ = (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by dsimp [h₂, h₁]; ring
  have herr_le : symSecondDiffPsiOneErr' u η ≤ -((1 / 2) * η ^ 2 * u ^ 2) := by
    rw [herr_eq]
    have hsq1 : (1 : ℝ) ≤ (1 + η) ^ 2 := by nlinarith
    have hmul : (1 / 2) * η ^ 2 * u ^ 2 ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsq1
    have hmain :
        (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) -
            (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) =
          -((1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2) := by ring
    calc delta2 - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)
      ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) -
          (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) := sub_le_sub_right hΔ_bound _
    _ = -((1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2) := hmain
    _ ≤ -((1 / 2) * η ^ 2 * u ^ 2) := neg_le_neg hmul
  exact (le_neg.mpr herr_le).trans (neg_le_abs _)

private lemma psiOne_eq_sum_max {x B : ℝ} (hxB : x ≤ B) :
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

private lemma integrableOn_symSecondDiffPsiOneErr_sq {X η : ℝ} (hX : 0 ≤ X) (hη : 0 ≤ η) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr' u η) ^ 2)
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
  have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr' u η) ^ 2) F (Set.Icc X (3 * X)) := by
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
    unfold symSecondDiffPsiOneErr' psiOneCentered'
    rw [psiOne_eq_sum_max hu_le3, psiOne_eq_sum_max hu_le2, psiOne_eq_sum_max hu_le1]
  exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc

open Classical in
/-- **T40c (Dyadic Shell `O(log⁴ X)` Counterexample Sparsity from Second-Difference $L^2$ Moment)**:
For `X ≥ 2 ^ 48`, each `k` with `X ≤ nthPrime k < 2 * X` and `¬ AndricaAt k` contributes a pairwise
disjoint prime-free subinterval `Set.Icc ((nthPrime k : ℝ) + 1) ((nthPrime k : ℝ) + Real.sqrt X / 2) ⊆ Set.Icc X (3 * X)`
on which `(symSecondDiffPsiOneErr' u (1 / (4 * √X)))^2 ≥ X^2 / 1024`, cancelling `X^(5/2)` against the
`T39d` `L²` upper bound! -/
theorem card_not_andricaAt_shell_le_of_symSecondDiff_L2 {K X : ℝ} (hK : 0 < K)
    (hL2 : ∀ X' η : ℝ, 1000000 ≤ X' → 1 / X' ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr' u η) ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 4)
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (N : ℕ) :
    ((Finset.filter
        (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧ ¬ AndricaAt k)
        (Finset.range N)).card : ℝ) ≤
      64 * K * (Real.log X) ^ 4 := by
  have hX_pos : 0 < X := by
    have : (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) := by positivity
    linarith
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hsqrtX_ge : (2 : ℝ) ^ (24 : ℕ) ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ))]
    refine Real.sqrt_le_sqrt ?_
    calc ((2 : ℝ) ^ (24 : ℕ)) ^ 2 = (2 : ℝ) ^ (48 : ℕ) := by norm_num
      _ ≤ X := hX
  set η : ℝ := 1 / (4 * Real.sqrt X)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hX_1e6 : 1000000 ≤ X := by
    have : (1000000 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hη_low : 1 / X ≤ η := by
    dsimp [η]
    rw [one_div_le_one_div hX_pos (by positivity)]
    have h4 : 4 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X := by
      have h4_le : (4 : ℝ) ≤ Real.sqrt X := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) := by norm_num
        linarith
      exact mul_le_mul_of_nonneg_right h4_le hsqrtX_pos.le
    simpa [Real.mul_self_sqrt hX_pos.le] using h4
  have hη_high : η ≤ 1 / 2 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    have : (2 : ℝ) ≤ 4 * (2 : ℝ) ^ (24 : ℕ) := by norm_num
    linarith
  have hL2_X := hL2 X η hX_1e6 hη_low hη_high
  let S : Finset ℕ := Finset.filter
    (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧ ¬ AndricaAt k)
    (Finset.range N)
  let I : ℕ → Set ℝ := fun k ↦ Set.Icc ((nthPrime k : ℝ) + 1) ((nthPrime k : ℝ) + Real.sqrt X / 2)
  have h_gap_gt : ∀ k ∈ S, (nthPrime k : ℝ) + 2 * Real.sqrt X + 1 ≤ (nthPrime (k + 1) : ℝ) := by
    intro k hk
    have hk_mem := (Finset.mem_filter.mp hk).2
    have hXk : X ≤ (nthPrime k : ℝ) := hk_mem.1
    have hnot : ¬ AndricaAt k := hk_mem.2.2
    have hdiff_ge : 1 ≤ andricaDiff k := not_lt.mp hnot
    unfold andricaDiff at hdiff_ge
    have hsqrt_le : Real.sqrt (nthPrime k : ℝ) + 1 ≤ Real.sqrt (nthPrime (k + 1) : ℝ) := by linarith
    have hsq : (Real.sqrt (nthPrime k : ℝ) + 1) ^ 2 ≤ (nthPrime (k + 1) : ℝ) := by
      calc (Real.sqrt (nthPrime k : ℝ) + 1) ^ 2
        ≤ (Real.sqrt (nthPrime (k + 1) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsqrt_le 2
      _ = (nthPrime (k + 1) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsqrt_X_le : Real.sqrt X ≤ Real.sqrt (nthPrime k : ℝ) := Real.sqrt_le_sqrt hXk
    calc (nthPrime k : ℝ) + 2 * Real.sqrt X + 1
      ≤ (nthPrime k : ℝ) + 2 * Real.sqrt (nthPrime k : ℝ) + 1 := by linarith
    _ = (Real.sqrt (nthPrime k : ℝ) + 1) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
    _ ≤ (nthPrime (k + 1) : ℝ) := hsq
  have hI_sub : ∀ k ∈ S, I k ⊆ Set.Icc X (3 * X) := by
    intro k hk u hu
    have hk_mem := (Finset.mem_filter.mp hk).2
    have hsqrt_le_X : Real.sqrt X / 2 ≤ X := by
      have : Real.sqrt X ≤ Real.sqrt X * Real.sqrt X := by
        have h1 : (1 : ℝ) ≤ Real.sqrt X := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) := by norm_num
          linarith
        exact le_mul_of_one_le_right hsqrtX_pos.le h1
      rw [Real.mul_self_sqrt hX_pos.le] at this
      linarith
    exact ⟨by linarith [hu.1, hk_mem.1], by linarith [hu.2, hk_mem.2.1, hsqrt_le_X]⟩
  have hI_disj : Set.Pairwise (↑S : Set ℕ) (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsucc : k₁ + 1 ≤ k₂ := hlt
      have hp_le : (nthPrime (k₁ + 1) : ℝ) ≤ (nthPrime k₂ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hsucc
      have hgap1 := h_gap_gt k₁ hk₁
      have h1 : u ≤ (nthPrime k₁ : ℝ) + Real.sqrt X / 2 := hu₁.2
      have h2 : (nthPrime k₂ : ℝ) + 1 ≤ u := hu₂.1
      linarith
    · have hsucc : k₂ + 1 ≤ k₁ := hlt
      have hp_le : (nthPrime (k₂ + 1) : ℝ) ≤ (nthPrime k₁ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hsucc
      have hgap2 := h_gap_gt k₂ hk₂
      have h1 : u ≤ (nthPrime k₂ : ℝ) + Real.sqrt X / 2 := hu₂.2
      have h2 : (nthPrime k₁ : ℝ) + 1 ≤ u := hu₁.1
      linarith
  have hI_lower : ∀ k ∈ S, ∀ u ∈ I k, X ^ 2 / 1024 ≤ (symSecondDiffPsiOneErr' u η) ^ 2 := by
    intro k hk u hu
    have hk_mem := (Finset.mem_filter.mp hk).2
    have hu_sub := hI_sub k hk hu
    have hu1 : X ≤ u := hu_sub.1
    have hu2 : u ≤ 3 * X := hu_sub.2
    have hu_pos : 0 < u := hX_pos.trans_le hu1
    have hu_lt_next : u * (1 + η) ^ 2 < (nthPrime (k + 1) : ℝ) := by
      have hmul_bound : u * (2 * η + η ^ 2) ≤ (3 / 2) * Real.sqrt X + 3 / 16 := by
        have h1 : u * (2 * η) ≤ (3 * X) * (2 * η) := mul_le_mul_of_nonneg_right hu2 (by positivity)
        have h2 : (3 * X) * (2 * η) = (3 / 2) * Real.sqrt X := by
          dsimp [η]
          have hX_div : X / Real.sqrt X = Real.sqrt X :=
            (div_eq_iff hsqrtX_pos.ne').mpr (Real.mul_self_sqrt hX_pos.le).symm
          calc (3 * X) * (2 * (1 / (4 * Real.sqrt X))) = (3 / 2) * (X / Real.sqrt X) := by ring
            _ = (3 / 2) * Real.sqrt X := by rw [hX_div]
        have h3 : u * η ^ 2 ≤ (3 * X) * η ^ 2 := mul_le_mul_of_nonneg_right hu2 (by positivity)
        have h4 : (3 * X) * η ^ 2 = 3 / 16 := by
          dsimp [η]
          calc (3 * X) * (1 / (4 * Real.sqrt X)) ^ 2
            = (3 / 16) * (X / (Real.sqrt X * Real.sqrt X)) := by ring
          _ = 3 / 16 := by rw [Real.mul_self_sqrt hX_pos.le, div_self hX_pos.ne', mul_one]
        linarith
      have hgapk := h_gap_gt k hk
      calc u * (1 + η) ^ 2 = u + u * (2 * η + η ^ 2) := by ring
        _ ≤ ((nthPrime k : ℝ) + Real.sqrt X / 2) + ((3 / 2) * Real.sqrt X + 3 / 16) := by
            linarith [hu.2, hmul_bound]
        _ = (nthPrime k : ℝ) + 2 * Real.sqrt X + 3 / 16 := by ring
        _ < (nthPrime k : ℝ) + 2 * Real.sqrt X + 1 := by norm_num
        _ ≤ (nthPrime (k + 1) : ℝ) := hgapk
    have hno_primes : Chebyshev.theta (u * (1 + η) ^ 2) = Chebyshev.theta u := by
      rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      constructor
      · rintro ⟨hp_fl, hp_prime⟩
        refine ⟨?_, hp_prime⟩
        have hp_le_real : (p : ℝ) ≤ u * (1 + η) ^ 2 :=
          (Nat.cast_le.mpr hp_fl).trans (Nat.floor_le (by positivity))
        have hp_lt_next : p < nthPrime (k + 1) := by
          exact_mod_cast hp_le_real.trans_lt hu_lt_next
        have hp_le_k : p ≤ nthPrime k := by
          by_contra hgt
          have hk_lt_p : nthPrime k < p := Nat.lt_of_not_le hgt
          have hle_next : nthPrime (k + 1) ≤ p :=
            (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp_prime).mpr hk_lt_p
          omega
        have hk_lt_u : (nthPrime k : ℝ) < u := by linarith [hu.1]
        have hp_lt_u : (p : ℝ) < u := (Nat.cast_le.mpr hp_le_k).trans_lt hk_lt_u
        exact Nat.le_floor hp_lt_u.le
      · rintro ⟨hp_fl, hp_prime⟩
        refine ⟨hp_fl.trans (Nat.floor_mono ?_), hp_prime⟩
        have h1 : (1 : ℝ) ≤ (1 + η) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right (by linarith) h1
    have habs := half_eta_sq_mul_sq_le_abs_symSecondDiff_of_primeFree hX hu1 hu2 hno_primes
    have hη_sq : η ^ 2 = 1 / (16 * X) := by
      dsimp [η]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hX_pos.le]
      norm_num
    have hlower : X / 32 ≤ |symSecondDiffPsiOneErr' u η| := by
      calc X / 32 = (1 / 2) * (1 / (16 * X)) * X ^ 2 := by
            field_simp [hX_pos.ne']
            ring
        _ = (1 / 2) * η ^ 2 * X ^ 2 := by rw [hη_sq]
        _ ≤ (1 / 2) * η ^ 2 * u ^ 2 := by
            have : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX_pos.le hu1 2
            nlinarith
        _ ≤ |symSecondDiffPsiOneErr' u η| := habs
    calc X ^ 2 / 1024 = (X / 32) ^ 2 := by ring
      _ ≤ |symSecondDiffPsiOneErr' u η| ^ 2 := sq_le_sq' (by linarith) hlower
      _ = (symSecondDiffPsiOneErr' u η) ^ 2 := sq_abs _
  have hf_int :
      MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr' u η) ^ 2)
        (Set.Icc X (3 * X)) :=
    integrableOn_symSecondDiffPsiOneErr_sq hX_pos.le hη_pos.le
  have hI_int_lb :
      ∀ k ∈ S, X ^ 2 * Real.sqrt X / 4096 ≤
        ∫ u : ℝ in I k, (symSecondDiffPsiOneErr' u η) ^ 2 := by
    intro k hk
    have hle_ab : (nthPrime k : ℝ) + 1 ≤ (nthPrime k : ℝ) + Real.sqrt X / 2 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) := by norm_num
      linarith
    have hvol_ne_top : MeasureTheory.volume (I k) ≠ ⊤ := by
      dsimp [I]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hvol_real : Real.sqrt X / 4 ≤ MeasureTheory.volume.real (I k) := by
      dsimp [I]
      rw [Real.volume_real_Icc_of_le hle_ab]
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) := by norm_num
      linarith
    have hset := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Icc hvol_ne_top
      (hI_lower k hk) (hf_int.mono_set (hI_sub k hk))
    calc X ^ 2 * Real.sqrt X / 4096
      = (X ^ 2 / 1024) * (Real.sqrt X / 4) := by ring
    _ ≤ (X ^ 2 / 1024) * MeasureTheory.volume.real (I k) :=
        mul_le_mul_of_nonneg_left hvol_real (by positivity)
    _ ≤ ∫ u : ℝ in I k, (symSecondDiffPsiOneErr' u η) ^ 2 := hset
  have hsum_int :
      (S.card : ℝ) * (X ^ 2 * Real.sqrt X / 4096) ≤
        ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr' u η) ^ 2 := by
    have h1 :
        (S.card : ℝ) * (X ^ 2 * Real.sqrt X / 4096) ≤
          ∑ k ∈ S, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr' u η) ^ 2 := by
      calc (S.card : ℝ) * (X ^ 2 * Real.sqrt X / 4096)
        = ∑ _k ∈ S, (X ^ 2 * Real.sqrt X / 4096) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr' u η) ^ 2 := Finset.sum_le_sum hI_int_lb
    have h2 :
        ∑ k ∈ S, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr' u η) ^ 2 =
          ∫ u : ℝ in ⋃ k ∈ S, I k, (symSecondDiffPsiOneErr' u η) ^ 2 := by
      symm
      exact MeasureTheory.integral_biUnion_finset S (fun _ _ ↦ measurableSet_Icc) hI_disj
        (fun k hk ↦ hf_int.mono_set (hI_sub k hk))
    have h3 :
        ∫ u : ℝ in ⋃ k ∈ S, I k, (symSecondDiffPsiOneErr' u η) ^ 2 ≤
          ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr' u η) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_set hf_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall ?_)
      intro u hu
      simp only [Set.mem_iUnion, exists_prop] at hu
      rcases hu with ⟨k, hk, huk⟩
      exact hI_sub k hk huk
    exact h1.trans (h2.le.trans h3)
  have hRHS_eq :
      K * X ^ 4 * η ^ 3 * (Real.log X) ^ 4 =
        64 * K * (Real.log X) ^ 4 * (X ^ 2 * Real.sqrt X / 4096) := by
    dsimp [η]
    have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX_pos.le
    calc K * X ^ 4 * (1 / (4 * Real.sqrt X)) ^ 3 * (Real.log X) ^ 4
      = K * (Real.sqrt X ^ 2) ^ 4 * (1 / (64 * Real.sqrt X ^ 3)) * (Real.log X) ^ 4 := by
          rw [hsq]
          ring
    _ = 64 * K * (Real.log X) ^ 4 * ((Real.sqrt X ^ 2) ^ 2 * Real.sqrt X / 4096) := by
          field_simp [hsqrtX_pos.ne']
          ring
    _ = 64 * K * (Real.log X) ^ 4 * (X ^ 2 * Real.sqrt X / 4096) := by rw [hsq]
  have hcomb :
      (S.card : ℝ) * (X ^ 2 * Real.sqrt X / 4096) ≤
        64 * K * (Real.log X) ^ 4 * (X ^ 2 * Real.sqrt X / 4096) := by
    linarith [hsum_int, hL2_X]
  have hfac_pos : 0 < X ^ 2 * Real.sqrt X / 4096 := by positivity
  exact le_of_mul_le_mul_right hcomb hfac_pos

open Classical in
/-- **T40d (Global All-`N` `O(log⁵ p_N)` Exception Sparsity from Second-Difference $L^2$ Moment)**:
Covers `[2^48, nthPrime N)` with dyadic shells `2^48 * 2^j` (`Nat.log 2`) and bounds indices with
`nthPrime k < 2^48` by `k < 2^48`, establishing global polylogarithmic sparsity across all `N : ℕ`
without `SelbergSecondMomentBridge`! -/
theorem card_not_andricaAt_range_le_log_pow_five_of_symSecondDiff_L2 {K : ℝ} (hK : 0 < K)
    (hL2 : ∀ X' η : ℝ, 1000000 ≤ X' → 1 / X' ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr' u η) ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 : ℝ) ^ (48 : ℕ) + 64 * K / Real.log 2, by positivity, ?_⟩
  intro N
  have h2N_ge4 : (4 : ℝ) ≤ 2 * (nthPrime N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (nthPrime N : ℝ) := by exact_mod_cast two_le_nthPrime N
    linarith
  have hlog2N_gt_one : 1 < Real.log (2 * (nthPrime N : ℝ)) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h1 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 4 ≤ Real.log (2 * (nthPrime N : ℝ)) :=
      Real.log_le_log (by norm_num) h2N_ge4
    linarith
  have hlog2N_pow5_ge_one : 1 ≤ (Real.log (2 * (nthPrime N : ℝ))) ^ 5 :=
    one_le_pow₀ hlog2N_gt_one.le
  let low : Finset ℕ :=
    Finset.filter (fun k ↦ nthPrime k < 2 ^ 48 ∧ ¬ AndricaAt k) (Finset.range N)
  let high : Finset ℕ :=
    Finset.filter (fun k ↦ 2 ^ 48 ≤ nthPrime k ∧ ¬ AndricaAt k) (Finset.range N)
  have hsplit :
      Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N) ⊆ low ∪ high := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rcases lt_or_ge (nthPrime k) (2 ^ 48) with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk.1, hlt, hk.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk.1, hge, hk.2⟩)
  have hlow_card : (low.card : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by
    have hsub_low : low ⊆ Finset.range (2 ^ 48) := by
      intro k hk
      have hlt : nthPrime k < 2 ^ 48 := (Finset.mem_filter.mp hk).2.1
      have hk_le : k + 2 ≤ nthPrime k := Nat.add_two_le_nth_prime k
      exact Finset.mem_range.mpr (by omega)
    exact_mod_cast (Finset.card_le_card hsub_low).trans (by rw [Finset.card_range])
  have hhigh_card :
      (high.card : ℝ) ≤ (64 * K / Real.log 2) * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 := by
    rcases le_or_gt (nthPrime N) (2 ^ 48) with hle | hgt
    · have hempty : high = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have hlt : nthPrime k < nthPrime N :=
          (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hk.1
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · set L : ℕ := Nat.log 2 (nthPrime N / 2 ^ 48)
      have hqN_ne : nthPrime N / 2 ^ 48 ≠ 0 := (Nat.div_pos hgt.le (by positivity)).ne'
      let shell : ℕ → Finset ℕ := fun j ↦
        Finset.filter
          (fun k ↦
            ((2 ^ 48 * 2 ^ j : ℕ) : ℝ) ≤ (nthPrime k : ℝ) ∧
              (nthPrime k : ℝ) < 2 * ((2 ^ 48 * 2 ^ j : ℕ) : ℝ) ∧ ¬ AndricaAt k)
          (Finset.range N)
      have hhigh_sub : high ⊆ (Finset.range (L + 1)).biUnion shell := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hkN, hk_ge, hnot⟩
        have hk_lt_N : nthPrime k < nthPrime N :=
          (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hkN
        set qk : ℕ := nthPrime k / 2 ^ 48
        have hqk_ne : qk ≠ 0 := (Nat.div_pos hk_ge (by positivity)).ne'
        set j : ℕ := Nat.log 2 qk
        have hj_le_L : j ≤ L :=
          Nat.le_log_of_pow_le (by norm_num)
            ((Nat.pow_log_le_self 2 hqk_ne).trans (Nat.div_le_div_right hk_lt_N.le))
        have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
        have hqk_lt_pow : qk < 2 ^ (j + 1) :=
          (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
        have hlow_nat : 2 ^ 48 * 2 ^ j ≤ nthPrime k :=
          (Nat.mul_le_mul_left (2 ^ 48) hpow_le_qk).trans (Nat.mul_div_le (nthPrime k) (2 ^ 48))
        have hhigh_nat : nthPrime k < 2 * (2 ^ 48 * 2 ^ j) := by
          have hrem : nthPrime k < 2 ^ 48 * (qk + 1) := by
            have hdiv := Nat.div_add_mod (nthPrime k) (2 ^ 48)
            have hmod := Nat.mod_lt (nthPrime k) (by positivity : 0 < 2 ^ 48)
            change 2 ^ 48 * qk + nthPrime k % 2 ^ 48 = nthPrime k at hdiv
            linarith
          have hmul : 2 ^ 48 * (qk + 1) ≤ 2 ^ 48 * (2 ^ (j + 1)) :=
            Nat.mul_le_mul_left (2 ^ 48) hqk_lt_pow
          have hpow : 2 ^ 48 * (2 ^ (j + 1)) = 2 * (2 ^ 48 * 2 ^ j) := by
            rw [pow_succ']
            ring
          linarith
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_L), ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_, ?_, hnot⟩
        · exact_mod_cast hlow_nat
        · exact_mod_cast hhigh_nat
      have hcard_le : (high.card : ℝ) ≤ ∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hhigh_sub).trans Finset.card_biUnion_le
      have hshell_bound :
          ∀ j ∈ Finset.range (L + 1),
            ((shell j).card : ℝ) ≤ 64 * K * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by
        intro j hj
        have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        set X : ℝ := ((2 ^ 48 * 2 ^ j : ℕ) : ℝ)
        have hX_ge : (2 : ℝ) ^ (48 : ℕ) ≤ X := by
          have hX_eq : X = (2 : ℝ) ^ (48 : ℕ) * (2 : ℝ) ^ j := by
            dsimp [X]
            push_cast
            norm_num
          rw [hX_eq]
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        have hshell_le := card_not_andricaAt_shell_le_of_symSecondDiff_L2 hK hL2 hX_ge N
        have hX_le_N : X ≤ (nthPrime N : ℝ) := by
          have hpow_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hjL
          have hL_le : 2 ^ L ≤ nthPrime N / 2 ^ 48 := Nat.pow_log_le_self 2 hqN_ne
          have hnat : 2 ^ 48 * 2 ^ j ≤ nthPrime N :=
            (Nat.mul_le_mul_left (2 ^ 48) (hpow_le.trans hL_le)).trans
              (Nat.mul_div_le (nthPrime N) (2 ^ 48))
          have hX_eq : X = ((2 ^ 48 * 2 ^ j : ℕ) : ℝ) := rfl
          rw [hX_eq]
          exact_mod_cast hnat
        have hX_pos : 0 < X := by
          have : (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) := by positivity
          linarith
        have hlog_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
          linarith)
        have hlog_le : Real.log X ≤ Real.log (2 * (nthPrime N : ℝ)) :=
          Real.log_le_log hX_pos (by linarith)
        have hpow_le : (Real.log X) ^ 4 ≤ (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by
          gcongr
        have hshell_eq :
            shell j =
              Finset.filter
                (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧ ¬ AndricaAt k)
                (Finset.range N) := rfl
        rw [hshell_eq]
        exact hshell_le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have hsum_le :
          (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ)) ≤
            ((L + 1 : ℕ) : ℝ) * (64 * K * (Real.log (2 * (nthPrime N : ℝ))) ^ 4) := by
        calc (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ))
          ≤ ∑ _j ∈ Finset.range (L + 1), 64 * K * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 :=
            Finset.sum_le_sum hshell_bound
        _ = ((L + 1 : ℕ) : ℝ) * (64 * K * (Real.log (2 * (nthPrime N : ℝ))) ^ 4) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hL_bound :
          ((L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (nthPrime N : ℝ)) / Real.log 2 := by
        have h2L : 2 ^ L ≤ nthPrime N :=
          (Nat.pow_log_le_self 2 hqN_ne).trans (Nat.div_le_self (nthPrime N) (2 ^ 48))
        have h2L1_nat : 2 ^ (L + 1) ≤ 2 * nthPrime N := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 h2L
        have h2L1_real : (2 : ℝ) ^ (L + 1) ≤ 2 * (nthPrime N : ℝ) := by exact_mod_cast h2L1_nat
        have hlog_mul : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrime N : ℝ)) :=
          Real.le_log_of_pow_le (by norm_num) h2L1_real
        exact (le_div_iff₀ hlog2_pos).mpr hlog_mul
      have hcoef_nonneg : 0 ≤ 64 * K * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by positivity
      calc (high.card : ℝ)
        ≤ ((L + 1 : ℕ) : ℝ) * (64 * K * (Real.log (2 * (nthPrime N : ℝ))) ^ 4) :=
          hcard_le.trans hsum_le
      _ ≤ (Real.log (2 * (nthPrime N : ℝ)) / Real.log 2) *
            (64 * K * (Real.log (2 * (nthPrime N : ℝ))) ^ 4) :=
          mul_le_mul_of_nonneg_right hL_bound hcoef_nonneg
      _ = (64 * K / Real.log 2) * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 := by ring
  have htotal :
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        (low.card : ℝ) + (high.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le low high)
  calc ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ)
    ≤ (low.card : ℝ) + (high.card : ℝ) := htotal
  _ ≤ (2 : ℝ) ^ (48 : ℕ) + (64 * K / Real.log 2) * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 :=
      add_le_add hlow_card hhigh_card
  _ ≤ (2 : ℝ) ^ (48 : ℕ) * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 +
        (64 * K / Real.log 2) * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 :=
      add_le_add (le_mul_of_one_le_right (by positivity) hlog2N_pow5_ge_one) le_rfl
  _ = ((2 : ℝ) ^ (48 : ℕ) + 64 * K / Real.log 2) * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 := by
      rw [← add_mul]


open Classical in
/-- **T40d' (Zero-Bridge Dyadic Shell `O(log⁴ X)` Exception Sparsity Under Solved GRH)**:
Wires `exists_symSecondDiff_L2_bound_of_grh` (`Andrica/GaussianPlancherel.lean`) directly into
`card_not_andricaAt_shell_le_of_symSecondDiff_L2`, bounding Andrica counterexamples in every dyadic
shell `[X, 2X)` (`X ≥ 2 ^ 48`) by `C * (log X)^4` with zero unproved bridge predicates. -/
theorem exists_card_not_andricaAt_shell_le_log_pow_four_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (N : ℕ), (2 : ℝ) ^ (48 : ℕ) ≤ X →
      ((Finset.filter
          (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧ ¬ AndricaAt k)
          (Finset.range N)).card : ℝ) ≤
        C * (Real.log X) ^ 4 := by
  obtain ⟨K, hK, hL2⟩ := exists_symSecondDiff_L2_bound_of_grh
  have hEq : symSecondDiffPsiOneErr' = symSecondDiffPsiOneErr := rfl
  rw [← hEq] at hL2
  exact ⟨64 * K, by positivity, fun X N hX ↦
    card_not_andricaAt_shell_le_of_symSecondDiff_L2 hK hL2 hX N⟩

open Classical in
/-- **T40e (Zero-Bridge Global All-`N` `O(log⁵ p_N)` Exception Sparsity Under Solved GRH)**:
Wires `exists_symSecondDiff_L2_bound_of_grh` (`Andrica/GaussianPlancherel.lean`) directly into
`card_not_andricaAt_range_le_log_pow_five_of_symSecondDiff_L2` (`symSecondDiffPsiOneErr' = symSecondDiffPsiOneErr`
by `rfl`), proving polylogarithmic counterexample sparsity across all `N : ℕ` with **zero** unproved
bridge predicates! -/
theorem exists_card_not_andricaAt_range_le_log_pow_five_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrime N : ℝ))) ^ 5 := by
  obtain ⟨K, hK, hL2⟩ := exists_symSecondDiff_L2_bound_of_grh
  have hEq : symSecondDiffPsiOneErr' = symSecondDiffPsiOneErr := rfl
  rw [← hEq] at hL2
  exact card_not_andricaAt_range_le_log_pow_five_of_symSecondDiff_L2 hK hL2

end Andrica
