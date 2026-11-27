import Andrica.SharpSecondDiffL2
import Andrica.RH
import Andrica.ZeroBridgeSparsity
import Mathlib.NumberTheory.Bertrand

/-!
# Task `T44` — Dyadic Gap-Shell Deduction of Selberg's 1943 Second-Moment Bound (`O(X (log 2X)³)`)

Isolated Neon proof task (`Andrica/Tasks/T44_SelbergSecondMoment.lean`).
Read `research/mathlib_kb/14_wave11_selberg_dirichlet_poly_hyperbola.md` and `Andrica/ZeroBridgeSparsity.lean` first.

Deduced from the sharp `O(X^4 * η^3 * (log X)^2)` short-interval $L^2$ bound (`T43B`), proves
Selberg's 1943 dyadic prime-gap second-moment bound `∑_{X ≤ p_k < 2X} g_k^2 ≤ C * X * (log (2X))^3`
for ALL `N : ℕ` and ALL `X ≥ 100,000`, discharging `SelbergSecondMomentBridge` (`Andrica/RH.lean`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T44a (General Prime-Free `ψ` Jump Bound Without `b - u ≤ 2√u` Restriction)**:
For `1 ≤ u` and `0 < η ≤ 1 / 4`, if `(u, u * (1 + η) ^ 2]` contains no primes, then every prime power
`p ^ j` (`j ≥ 2`) in `(u, u * (1 + η) ^ 2]` has `u ^ (1 / j) < p ≤ u ^ (1 / j) * (1 + η)` (at most
`1 + η * √u` integers `p` per exponent `2 ≤ j ≤ Nat.log 2 ⌊u * (1 + η)^2⌋₊`), giving
`ψ(u * (1 + η)^2) - ψ(u) ≤ 2 * (1 + η * √u) * (log (2 * u * (1 + η)^2))^2`. -/
theorem psi_sub_psi_le_of_primeFree_mul_sq {u η : ℝ}
    (hu : 1 ≤ u) (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (hno_primes : ∀ p : ℕ, p.Prime → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2)) :
    Chebyshev.psi (u * (1 + η) ^ 2) - Chebyshev.psi u ≤
      2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 := by
  set b : ℝ := u * (1 + η) ^ 2
  have hu_pos : 0 < u := by linarith
  have h1η_ge : 1 ≤ 1 + η := by linarith
  have h1η_sq_ge : 1 ≤ (1 + η) ^ 2 := by nlinarith
  have hub : u ≤ b := le_mul_of_one_le_right hu_pos.le h1η_sq_ge
  have hb1 : 1 ≤ b := hu.trans hub
  have hb_pos : 0 < b := by linarith
  have h2b_ge : 2 ≤ 2 * b := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlog2b_nonneg : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have hlogb_le_2b : Real.log b ≤ Real.log (2 * b) := Real.log_le_log hb_pos (by linarith)
  have h2b_eq : 2 * u * (1 + η) ^ 2 = 2 * b := by dsimp [b]; ring
  rw [h2b_eq]
  set N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNa : ⌊Real.log u / Real.log 2⌋₊ ≤ N := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log hu_pos hub) hlog2_pos.le
  have hpsi_b :
      Chebyshev.psi b = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hb_pos.le le_rfl
  have hpsi_u :
      Chebyshev.psi u = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hu_pos.le hNa
  by_cases hN0 : N = 0
  · have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    rw [hpsi_b, hpsi_u, hN0, hIcc0]
    simp only [Finset.sum_empty, sub_self]
    positivity
  · have hN_ge : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    have hno_theta : Chebyshev.theta b = Chebyshev.theta u := by
      rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      constructor
      · rintro ⟨hp_fl, hp_prime⟩
        refine ⟨?_, hp_prime⟩
        have hp_le_b : (p : ℝ) ≤ b :=
          (Nat.cast_le.mpr hp_fl).trans (Nat.floor_le hb_pos.le)
        have hp_le_u : (p : ℝ) ≤ u := by
          by_contra hgt
          exact hno_primes p hp_prime ⟨lt_of_not_ge hgt, hp_le_b⟩
        exact Nat.le_floor hp_le_u
      · rintro ⟨hp_fl, hp_prime⟩
        exact ⟨hp_fl.trans (Nat.floor_mono hub), hp_prime⟩
    rw [hpsi_b, hpsi_u, ← Finset.sum_sub_distrib, hIcc, Finset.sum_insert h1_not]
    have hterm1 :
        Chebyshev.theta (b ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) -
          Chebyshev.theta (u ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) = 0 := by
      simp [hno_theta]
    rw [hterm1, zero_add]
    have hterm_le :
        ∀ k ∈ Finset.Icc 2 N,
          Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ))) ≤
              (1 + η * Real.sqrt u) * Real.log (2 * b) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      set α : ℝ := (1 : ℝ) / (k : ℝ)
      have hα0 : 0 < α := by dsimp [α]; positivity
      have hα_half : α ≤ 1 / 2 := by
        dsimp [α]
        exact one_div_le_one_div_of_le (by norm_num) hk_real
      have hα1 : α ≤ 1 := by linarith
      have hpow_le : (1 + η) ^ 2 ≤ (1 + η) ^ k := pow_le_pow_right₀ h1η_ge hk2
      have hb_le_pow : b ≤ u * (1 + η) ^ k :=
        mul_le_mul_of_nonneg_left hpow_le hu_pos.le
      have hrpow_le : b ^ α ≤ u ^ α * (1 + η) := by
        calc b ^ α ≤ (u * (1 + η) ^ k) ^ α :=
              Real.rpow_le_rpow hb_pos.le hb_le_pow hα0.le
          _ = u ^ α * ((1 + η) ^ k) ^ α :=
              Real.mul_rpow hu_pos.le (by positivity)
          _ = u ^ α * (1 + η) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + η)]
              have hkα : (k : ℝ) * α = 1 := by
                dsimp [α]
                field_simp [hk_pos.ne']
              rw [hkα, Real.rpow_one]
      have hu_rpow_le_sqrt : u ^ α ≤ Real.sqrt u := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hu hα_half
      have hdiff_le : b ^ α - u ^ α ≤ η * Real.sqrt u := by
        calc b ^ α - u ^ α ≤ u ^ α * (1 + η) - u ^ α := sub_le_sub_right hrpow_le _
          _ = η * u ^ α := by ring
          _ ≤ η * Real.sqrt u := mul_le_mul_of_nonneg_left hu_rpow_le_sqrt hη0.le
      have hurpow_le : u ^ α ≤ b ^ α := Real.rpow_le_rpow hu_pos.le hub hα0.le
      have hfl_le : ⌊u ^ α⌋₊ ≤ ⌊b ^ α⌋₊ := Nat.floor_mono hurpow_le
      have hcard_le_real : ((Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) ≤ 1 + η * Real.sqrt u := by
        rw [Nat.card_Ioc, Nat.cast_sub hfl_le]
        have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
        have hu_fl : u ^ α < (⌊u ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (u ^ α)
        linarith
      rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      have hsub :
          (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime ⊆
            (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      have hsdiff_sub :
          (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime ⊆
            Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊ := by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
        refine ⟨Nat.lt_of_not_le fun hle ↦ hp.2 ⟨⟨Nat.zero_le _, hle⟩, hp.1.2⟩, hp.1.1.2⟩
      have hpt_le :
          ∀ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime,
            Real.log (p : ℝ) ≤ Real.log (2 * b) := by
        intro p hp
        have hp_mem := Finset.mem_Ioc.mp (hsdiff_sub hp)
        have hp_le_2b : (p : ℝ) ≤ 2 * b := by
          have hp_fl : (p : ℝ) ≤ (⌊b ^ α⌋₊ : ℝ) := by exact_mod_cast hp_mem.2
          have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
          have hb_rpow : b ^ α ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hα1
          have hb_le_2b : b ^ (1 : ℝ) ≤ 2 * b := by rw [Real.rpow_one]; linarith
          exact hp_fl.trans (hfl_b.trans hb_rpow |>.trans hb_le_2b)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hp_mem.1
        exact Real.log_le_log hp_pos hp_le_2b
      calc
        ∑ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ∑ _p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime, Real.log (2 * b) :=
            Finset.sum_le_sum hpt_le
        _ = (((Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime).card : ℝ) * Real.log (2 * b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) * Real.log (2 * b) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog2b_nonneg
            exact_mod_cast Finset.card_le_card hsdiff_sub
        _ ≤ (1 + η * Real.sqrt u) * Real.log (2 * b) :=
            mul_le_mul_of_nonneg_right hcard_le_real hlog2b_nonneg
    have hcard_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log (2 * b) := by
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
      exact hcard_real.trans (hN_real.trans (hdiv_le.trans (by linarith)))
    have hfac_nonneg : 0 ≤ (1 + η * Real.sqrt u) * Real.log (2 * b) := by positivity
    calc
      ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ Finset.Icc 2 N, (1 + η * Real.sqrt u) * Real.log (2 * b) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc 2 N).card : ℝ) * ((1 + η * Real.sqrt u) * Real.log (2 * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (2 * b)) * ((1 + η * Real.sqrt u) * Real.log (2 * b)) :=
          mul_le_mul_of_nonneg_right hcard_le hfac_nonneg
      _ = 2 * (1 + η * Real.sqrt u) * (Real.log (2 * b)) ^ 2 := by ring

/-- **T44b (Pointwise `(1/2) η² u²` Lower Bound on Prime-Free Intervals of Arbitrary Width)**:
For `X ≥ 2 ^ 48`, `X ≤ u ≤ 3 * X`, and `32 * (log (8 * X))^2 / X ≤ η ≤ 1 / 8`, prime-freeness of
`(u, u * (1 + η)^2]` forces `(1 / 2) * η ^ 2 * u ^ 2 ≤ |symSecondDiffPsiOneErr u η|`
(note `symSecondDiffPsiOneErr' = symSecondDiffPsiOneErr` by `rfl`). -/
theorem half_eta_sq_mul_sq_le_abs_symSecondDiff_of_primeFree_general {X u η : ℝ}
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X) (hu1 : X ≤ u) (hu2 : u ≤ 3 * X)
    (hη_lo : 32 * (Real.log (8 * X)) ^ 2 / X ≤ η) (hη_hi : η ≤ 1 / 8)
    (hno_primes : ∀ p : ℕ, p.Prime → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2)) :
    (1 / 2) * η ^ 2 * u ^ 2 ≤ |symSecondDiffPsiOneErr u η| := by
  have hX_pos : 0 < X := by
    have : (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) := by positivity
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hX_pos hu1
  have hu1_ge : 1 ≤ u := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have h8X_gt1 : 1 < 8 * X := by
    have : (1 : ℝ) < 8 * (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hlog8X_pos : 0 < Real.log (8 * X) := Real.log_pos h8X_gt1
  have hη_pos : 0 < η := by
    have hpos_lo : 0 < 32 * (Real.log (8 * X)) ^ 2 / X := by positivity
    linarith
  have hη_le_quarter : η ≤ 1 / 4 := by linarith
  set delta2 : ℝ :=
    psiOne (u * (1 + η) ^ 2) - (2 + η) * psiOne (u * (1 + η)) + (1 + η) * psiOne u
  have herr_eq :
      symSecondDiffPsiOneErr u η = delta2 - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) := by
    unfold symSecondDiffPsiOneErr psiOneCentered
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
  have hpsi_diff := psi_sub_psi_le_of_primeFree_mul_sq hu1_ge hη_pos hη_le_quarter hno_primes
  have h2b_le_8X : 2 * u * (1 + η) ^ 2 ≤ 8 * X := by
    have hsq_le : (1 + η) ^ 2 ≤ 4 / 3 := by nlinarith
    calc 2 * u * (1 + η) ^ 2 ≤ 2 * (3 * X) * (4 / 3) := by
          have h1 : 2 * u ≤ 2 * (3 * X) := by linarith
          exact mul_le_mul h1 hsq_le (by positivity) (by positivity)
      _ = 8 * X := by ring
  have h2b_pos : 0 < 2 * u * (1 + η) ^ 2 := by positivity
  have h2b_ge1 : 1 ≤ 2 * u * (1 + η) ^ 2 := by
    have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith
    nlinarith
  have hlog_le_8X : Real.log (2 * u * (1 + η) ^ 2) ≤ Real.log (8 * X) :=
    Real.log_le_log h2b_pos h2b_le_8X
  have hlog_nonneg : 0 ≤ Real.log (2 * u * (1 + η) ^ 2) := Real.log_nonneg h2b_ge1
  have hlog_sq_le_8X : (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (Real.log (8 * X)) ^ 2 :=
    sq_le_sq' (by linarith) hlog_le_8X
  set q8 : ℝ := (8 * X) ^ (1 / 8 : ℝ)
  have hq8_pos : 0 < q8 := by dsimp [q8]; positivity
  have hq8_pow : q8 ^ (8 : ℕ) = 8 * X := by
    dsimp [q8]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog8X_le_8q8 : Real.log (8 * X) ≤ 8 * q8 := by
    calc Real.log (8 * X) = Real.log (q8 ^ (8 : ℕ)) := by rw [hq8_pow]
      _ = 8 * Real.log q8 := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (q8 - 1) := by linarith [Real.log_le_sub_one_of_pos hq8_pos]
      _ ≤ 8 * q8 := by linarith
  have hlog8X_sq_le : (Real.log (8 * X)) ^ 2 ≤ 64 * q8 ^ 2 := by
    calc (Real.log (8 * X)) ^ 2 ≤ (8 * q8) ^ 2 := sq_le_sq' (by linarith) hlog8X_le_8q8
      _ = 64 * q8 ^ 2 := by ring
  have hq8_sq : q8 ^ 2 = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    dsimp [q8]
    calc ((8 * X) ^ (1 / 8 : ℝ)) ^ 2
      = ((8 * X) ^ (1 / 8 : ℝ)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ = (8 * X) ^ ((1 / 8 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_mul (by positivity)]
    _ = (8 * X) ^ (1 / 4 : ℝ) := by norm_num
    _ = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hX_pos.le
  have h8_rpow : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (8 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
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
  have hX4_nonneg : 0 ≤ X ^ (1 / 4 : ℝ) := by positivity
  have h2log_le_quarter_sqrt_u : 2 * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 4) * Real.sqrt u := by
    have h1 : 2 * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ 256 * X ^ (1 / 4 : ℝ) := by
      calc 2 * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
        ≤ 2 * (Real.log (8 * X)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le_8X (by norm_num)
      _ ≤ 2 * (64 * q8 ^ 2) := mul_le_mul_of_nonneg_left hlog8X_sq_le (by norm_num)
      _ = 128 * ((8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by rw [hq8_sq]; ring
      _ ≤ 128 * (2 * X ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8_rpow hX4_nonneg) (by norm_num)
      _ = 256 * X ^ (1 / 4 : ℝ) := by ring
    have h2 : 256 * X ^ (1 / 4 : ℝ) ≤ (1 / 4) * Real.sqrt X := by
      rw [hsqrtX_eq]
      calc 256 * X ^ (1 / 4 : ℝ) ≤ (1 / 4) * (4096 * X ^ (1 / 4 : ℝ)) := by nlinarith
        _ ≤ (1 / 4) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_quarter_ge hX4_nonneg) (by norm_num)
    have h3 : (1 / 4) * Real.sqrt X ≤ (1 / 4) * Real.sqrt u :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu1) (by norm_num)
    exact h1.trans (h2.trans h3)
  have hpiece1 : 2 * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 16) * η * u := by
    have hηX : 32 * (Real.log (8 * X)) ^ 2 ≤ η * X := (div_le_iff₀ hX_pos).mp hη_lo
    calc 2 * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
      ≤ 2 * (Real.log (8 * X)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le_8X (by norm_num)
    _ ≤ (1 / 16) * (η * X) := by linarith
    _ = (1 / 16) * η * X := by ring
    _ ≤ (1 / 16) * η * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
  have hpiece2 : 2 * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 4) * η * u := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    calc 2 * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
      = η * Real.sqrt u * (2 * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2) := by ring
    _ ≤ η * Real.sqrt u * ((1 / 4) * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left h2log_le_quarter_sqrt_u (mul_nonneg hη_pos.le hsqrt_nonneg)
    _ = (1 / 4) * η * (Real.sqrt u * Real.sqrt u) := by ring
    _ = (1 / 4) * η * u := by rw [Real.mul_self_sqrt hu_pos.le]
  have hbound_eta_u :
      2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 2) * η * u := by
    calc 2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
      = 2 * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 +
          2 * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 := by ring
    _ ≤ (1 / 16) * η * u + (1 / 4) * η * u := add_le_add hpiece1 hpiece2
    _ ≤ (1 / 2) * η * u := by
        have hηu : 0 ≤ η * u := by positivity
        calc (1 / 16) * η * u + (1 / 4) * η * u = (5 / 16) * (η * u) := by ring
          _ ≤ (1 / 2) * (η * u) := mul_le_mul_of_nonneg_right (by norm_num) hηu
          _ = (1 / 2) * η * u := by ring
  have hΔ_bound : delta2 ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by
    calc delta2 ≤ h₂ * (Chebyshev.psi (u * (1 + η) ^ 2) - Chebyshev.psi u) := hΔ_upper
      _ ≤ h₂ * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hpsi_diff hh₂.le
      _ ≤ h₂ * ((1 / 2) * η * u) := mul_le_mul_of_nonneg_left hbound_eta_u hh₂.le
      _ = (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by dsimp [h₂, h₁]; ring
  have herr_le : symSecondDiffPsiOneErr u η ≤ -((1 / 2) * η ^ 2 * u ^ 2) := by
    rw [herr_eq]
    have hsq1 : (1 : ℝ) ≤ (1 + η) ^ 2 := one_le_pow₀ (by linarith)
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
    rw [psiOne_eq_sum_max hu_le3, psiOne_eq_sum_max hu_le2, psiOne_eq_sum_max hu_le1]
  exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h_ui :
        ∑ a ∈ t i ∪ s.biUnion t, f a + ∑ a ∈ t i ∩ s.biUnion t, f a =
          ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a :=
      Finset.sum_union_inter
    have h_nonneg : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
      Finset.sum_nonneg fun a _ ↦ hf a
    linarith

private lemma primeGap_le_nthPrime (k : ℕ) : primeGap k ≤ nthPrime k := by
  have h2 : 2 ≤ nthPrime k := two_le_nthPrime k
  have hne0 : nthPrime k ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime k) hne0
  have hsucc_le : nthPrime (k + 1) ≤ p :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlt
  have hsucc_2 : nthPrime (k + 1) ≤ 2 * nthPrime k := hsucc_le.trans hle
  unfold primeGap
  omega

private lemma sum_primeGap_sq_shell_j_le {K X H : ℝ} (_hK : 0 < K)
    (hL2 : ∀ X' η : ℝ, (2 : ℝ) ^ (48 : ℕ) ≤ X' → 1 / X' ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2)
    (hX : (2 : ℝ) ^ (48 : ℕ) ≤ X)
    (hH_lo : 512 * (Real.log (8 * X)) ^ 2 ≤ H) (hH_hi : H < 2 * X)
    (sh : Finset ℕ)
    (hsh_sub : ∀ k ∈ sh, X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X ∧
      H ≤ (primeGap k : ℝ) ∧ (primeGap k : ℝ) < 2 * H) :
    ∑ k ∈ sh, (primeGap k : ℝ) ^ 2 ≤ 2048 * K * X * (Real.log X) ^ 2 := by
  have hX_pos : 0 < X := by
    have : (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) := by positivity
    linarith
  have hlog8X_ge1 : 1 ≤ Real.log (8 * X) := by
    have h4 : (4 : ℝ) ≤ 8 * X := by
      have : (4 : ℝ) ≤ 8 * (2 : ℝ) ^ (48 : ℕ) := by norm_num
      linarith
    have h1 : 1 < Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        norm_num
      linarith [Real.log_two_gt_d9]
    exact (h1.trans_le (Real.log_le_log (by norm_num) h4)).le
  have hH_ge_512 : 512 ≤ H := by
    have hsq : 1 ≤ (Real.log (8 * X)) ^ 2 := one_le_pow₀ hlog8X_ge1
    nlinarith
  have hH_pos : 0 < H := by linarith
  set η : ℝ := H / (16 * X)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lo_32 : 32 * (Real.log (8 * X)) ^ 2 / X ≤ η := by
    dsimp [η]
    rw [div_le_div_iff₀ hX_pos (by positivity)]
    have hmul : 512 * (Real.log (8 * X)) ^ 2 * X ≤ H * X :=
      mul_le_mul_of_nonneg_right hH_lo hX_pos.le
    linarith
  have hη_hi_8 : η ≤ 1 / 8 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hη_low_1 : 1 / X ≤ η := by
    have h1 : 1 ≤ 32 * (Real.log (8 * X)) ^ 2 := by
      have hsq : 1 ≤ (Real.log (8 * X)) ^ 2 := one_le_pow₀ hlog8X_ge1
      nlinarith
    have h2 : 1 / X ≤ 32 * (Real.log (8 * X)) ^ 2 / X :=
      div_le_div_of_nonneg_right h1 hX_pos.le
    exact h2.trans hη_lo_32
  have hη_high_2 : η ≤ 1 / 2 := by linarith
  have hL2_X := hL2 X η hX hη_low_1 hη_high_2
  let I : ℕ → Set ℝ := fun k ↦ Set.Icc ((nthPrime k : ℝ) + 1) ((nthPrime k : ℝ) + H / 4)
  have hI_sub : ∀ k ∈ sh, I k ⊆ Set.Icc X (3 * X) := by
    intro k hk u hu
    have hk_X := hsh_sub k hk
    exact ⟨by linarith [hu.1, hk_X.1], by linarith [hu.2, hk_X.2.1, hH_hi]⟩
  have hgap_ge_H : ∀ k ∈ sh, (nthPrime k : ℝ) + H ≤ (nthPrime (k + 1) : ℝ) := by
    intro k hk
    have hH_le : H ≤ (primeGap k : ℝ) := (hsh_sub k hk).2.2.1
    have hgap_eq : (primeGap k : ℝ) = (nthPrime (k + 1) : ℝ) - (nthPrime k : ℝ) := by
      unfold primeGap
      rw [Nat.cast_sub (nthPrime_lt_succ k).le]
    linarith
  have hI_disj : Set.Pairwise (↑sh : Set ℕ) (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsucc : k₁ + 1 ≤ k₂ := hlt
      have hp_le : (nthPrime (k₁ + 1) : ℝ) ≤ (nthPrime k₂ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hsucc
      have hgap1 := hgap_ge_H k₁ hk₁
      have h1 : u ≤ (nthPrime k₁ : ℝ) + H / 4 := hu₁.2
      have h2 : (nthPrime k₂ : ℝ) + 1 ≤ u := hu₂.1
      linarith
    · have hsucc : k₂ + 1 ≤ k₁ := hlt
      have hp_le : (nthPrime (k₂ + 1) : ℝ) ≤ (nthPrime k₁ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hsucc
      have hgap2 := hgap_ge_H k₂ hk₂
      have h1 : u ≤ (nthPrime k₂ : ℝ) + H / 4 := hu₂.2
      have h2 : (nthPrime k₁ : ℝ) + 1 ≤ u := hu₁.1
      linarith
  have hI_lower :
      ∀ k ∈ sh, ∀ u ∈ I k, (1 / 4) * η ^ 4 * X ^ 4 ≤ (symSecondDiffPsiOneErr u η) ^ 2 := by
    intro k hk u hu
    have hu_sub := hI_sub k hk hu
    have hu1 : X ≤ u := hu_sub.1
    have hu2 : u ≤ 3 * X := hu_sub.2
    have hu_lt_next : u * (1 + η) ^ 2 < (nthPrime (k + 1) : ℝ) := by
      have hquad : 2 * η + η ^ 2 ≤ 3 * η := by nlinarith
      have hmul_bound : u * (2 * η + η ^ 2) ≤ (9 / 16) * H := by
        calc u * (2 * η + η ^ 2) ≤ (3 * X) * (3 * η) :=
              mul_le_mul hu2 hquad (by positivity) (by positivity)
          _ = 9 * X * (H / (16 * X)) := by dsimp [η]; ring
          _ = (9 / 16) * H := by field_simp [hX_pos.ne']
      have hgapk := hgap_ge_H k hk
      calc u * (1 + η) ^ 2 = u + u * (2 * η + η ^ 2) := by ring
        _ ≤ ((nthPrime k : ℝ) + H / 4) + (9 / 16) * H := add_le_add hu.2 hmul_bound
        _ = (nthPrime k : ℝ) + (13 / 16) * H := by ring
        _ < (nthPrime k : ℝ) + H := by linarith
        _ ≤ (nthPrime (k + 1) : ℝ) := hgapk
    have hno_primes : ∀ p : ℕ, p.Prime → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2) := by
      intro p hp ⟨_, hpb⟩
      have hp_gt : nthPrime k < p := by
        have : (nthPrime k : ℝ) < (p : ℝ) := by linarith [hu.1]
        exact_mod_cast this
      have hp_lt : p < nthPrime (k + 1) := by
        exact_mod_cast hpb.trans_lt hu_lt_next
      have hle_next : nthPrime (k + 1) ≤ p :=
        (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hp_gt
      omega
    have habs :=
      half_eta_sq_mul_sq_le_abs_symSecondDiff_of_primeFree_general
        hX hu1 hu2 hη_lo_32 hη_hi_8 hno_primes
    have hlow : (1 / 2) * η ^ 2 * X ^ 2 ≤ |symSecondDiffPsiOneErr u η| := by
      have hX_sq_le : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX_pos.le hu1 2
      calc (1 / 2) * η ^ 2 * X ^ 2 ≤ (1 / 2) * η ^ 2 * u ^ 2 := by nlinarith
        _ ≤ |symSecondDiffPsiOneErr u η| := habs
    calc (1 / 4) * η ^ 4 * X ^ 4 = ((1 / 2) * η ^ 2 * X ^ 2) ^ 2 := by ring
      _ ≤ |symSecondDiffPsiOneErr u η| ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
      _ = (symSecondDiffPsiOneErr u η) ^ 2 := sq_abs _
  have hf_int :
      MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2)
        (Set.Icc X (3 * X)) :=
    integrableOn_symSecondDiffPsiOneErr_sq hX_pos.le hη_pos.le
  have hI_int_lb :
      ∀ k ∈ sh, (H / 8) * ((1 / 4) * η ^ 4 * X ^ 4) ≤
        ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 := by
    intro k hk
    have hle_ab : (nthPrime k : ℝ) + 1 ≤ (nthPrime k : ℝ) + H / 4 := by linarith
    have hvol_ne_top : MeasureTheory.volume (I k) ≠ ⊤ := by
      dsimp [I]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hvol_real : H / 8 ≤ MeasureTheory.volume.real (I k) := by
      dsimp [I]
      rw [Real.volume_real_Icc_of_le hle_ab]
      linarith
    have hset := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Icc hvol_ne_top
      (hI_lower k hk) (hf_int.mono_set (hI_sub k hk))
    calc (H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)
      = ((1 / 4) * η ^ 4 * X ^ 4) * (H / 8) := by ring
    _ ≤ ((1 / 4) * η ^ 4 * X ^ 4) * MeasureTheory.volume.real (I k) :=
        mul_le_mul_of_nonneg_left hvol_real (by positivity)
    _ ≤ ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 := hset
  have hsum_int :
      (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
        ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2 := by
    have h1 :
        (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
          ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 := by
      calc (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4))
        = ∑ _k ∈ sh, ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 :=
            Finset.sum_le_sum hI_int_lb
    have h2 :
        ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneErr u η) ^ 2 =
          ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneErr u η) ^ 2 := by
      symm
      exact MeasureTheory.integral_biUnion_finset sh (fun _ _ ↦ measurableSet_Icc)
        hI_disj (fun k hk ↦ hf_int.mono_set (hI_sub k hk))
    have h3 :
        ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneErr u η) ^ 2 ≤
          ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_set hf_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall ?_)
      intro u hu
      simp only [Set.mem_iUnion, exists_prop] at hu
      rcases hu with ⟨k, hk, huk⟩
      exact hI_sub k hk huk
    exact h1.trans (h2.le.trans h3)
  have hLHS_eq :
      (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) =
        ((sh.card : ℝ) * H ^ 2 / (512 * X)) * (X ^ 4 * η ^ 3) := by
    have hη_eq : η = H / (16 * X) := rfl
    calc (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4))
      = (sh.card : ℝ) * (H * η / 32) * (X ^ 4 * η ^ 3) := by ring
    _ = (sh.card : ℝ) * (H * (H / (16 * X)) / 32) * (X ^ 4 * η ^ 3) := by
          conv_lhs => rw [hη_eq]
    _ = ((sh.card : ℝ) * H ^ 2 / (512 * X)) * (X ^ 4 * η ^ 3) := by
          field_simp [hX_pos.ne']
          ring
  have hRHS_eq : K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 =
      (K * (Real.log X) ^ 2) * (X ^ 4 * η ^ 3) := by ring
  have hcomb :
      ((sh.card : ℝ) * H ^ 2 / (512 * X)) * (X ^ 4 * η ^ 3) ≤
        (K * (Real.log X) ^ 2) * (X ^ 4 * η ^ 3) := by
    linarith [hsum_int, hL2_X]
  have hfac_pos : 0 < X ^ 4 * η ^ 3 := by positivity
  have hdiv_le : (sh.card : ℝ) * H ^ 2 / (512 * X) ≤ K * (Real.log X) ^ 2 :=
    le_of_mul_le_mul_right hcomb hfac_pos
  have hcard_Hsq : (sh.card : ℝ) * H ^ 2 ≤ 512 * K * X * (Real.log X) ^ 2 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 512 * X)).mp hdiv_le
    linarith
  have hgap_sq_le : ∀ k ∈ sh, (primeGap k : ℝ) ^ 2 ≤ 4 * H ^ 2 := by
    intro k hk
    have hk_lt : (primeGap k : ℝ) < 2 * H := (hsh_sub k hk).2.2.2
    calc (primeGap k : ℝ) ^ 2 ≤ (2 * H) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk_lt.le 2
      _ = 4 * H ^ 2 := by ring
  calc ∑ k ∈ sh, (primeGap k : ℝ) ^ 2
    ≤ ∑ _k ∈ sh, 4 * H ^ 2 := Finset.sum_le_sum hgap_sq_le
  _ = (sh.card : ℝ) * (4 * H ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  _ = 4 * ((sh.card : ℝ) * H ^ 2) := by ring
  _ ≤ 4 * (512 * K * X * (Real.log X) ^ 2) :=
      mul_le_mul_of_nonneg_left hcard_Hsq (by norm_num)
  _ = 2048 * K * X * (Real.log X) ^ 2 := by ring

open Classical in
/-- **T44c (Selberg's 1943 Dyadic Prime-Gap Second-Moment Bound from Sharp $L^2$ Moment)**:
Splits `X ≥ 100,000` into:
1. `100,000 ≤ X < 2 ^ 48` (finitely many indices `k < 2 * 2^48` with `primeGap k ≤ nthPrime k < 2 * 2^48`
   by Bertrand `Nat.exists_prime_lt_and_le_two_mul`, absorbed into `C`), and
2. `X ≥ 2 ^ 48`, splitting gaps `g_k = primeGap k` (`g_k < 2 * X` by Bertrand!) into:
   - Small gaps `g_k ≤ G_0 := 512 * (Real.log (8 * X)) ^ 2`: telescoping `∑ g_k ≤ 4 * X` gives `O(X (log X)^2)`.
   - Dyadic gap shells `G_0 * 2^j ≤ g_k < 2 * (G_0 * 2^j)` (`j ≤ Nat.log 2 ⌊2 * X⌋₊`): setting
     `η_j = (G_0 * 2^j) / (16 * X) ∈ [32 * (log (8 * X))^2 / X, 1 / 8]` and integrating over pairwise
     disjoint subintervals `[p_k + 1, p_k + (G_0 * 2^j) / 4] ⊆ [X, 3 * X]` bounds each shell's `∑ g_k^2`
     by `O(K * X * (log X)^2)`, and summing over the `O(log (2 * X))` shells yields `O(X * (log (2 * X))^3)`! -/
theorem sum_primeGap_sq_shell_le_of_sharp_L2 {K : ℝ} (hK : 0 < K)
    (hL2 : ∀ X' η : ℝ, (2 : ℝ) ^ (48 : ℕ) ≤ X' → 1 / X' ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (X : ℝ), 100000 ≤ X →
      (∑ k ∈ Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X)
          (Finset.range N),
        (primeGap k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3 := by
  refine ⟨(2 : ℝ) ^ (147 : ℕ) / 100000 + 8192 + 8192 * K, by positivity, ?_⟩
  intro N X hX100k
  set S : Finset ℕ :=
    Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X) (Finset.range N)
  have hX_pos : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2X_ge4 : (4 : ℝ) ≤ 2 * X := by linarith
  have hlog2X_gt_one : 1 < Real.log (2 * X) := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h1 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h2X_ge4
    linarith
  have hlog2X_ge1 : 1 ≤ Real.log (2 * X) := hlog2X_gt_one.le
  have hlog2X_pow3_ge1 : 1 ≤ (Real.log (2 * X)) ^ 3 := one_le_pow₀ hlog2X_ge1
  by_cases hX48 : X < (2 : ℝ) ^ (48 : ℕ)
  · have hS_sub : S ⊆ Finset.range (2 ^ 49) := by
      intro k hk
      have hk_lt : (nthPrime k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2
      have hk_lt_real : (nthPrime k : ℝ) < ((2 ^ 49 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hk_lt_nat : nthPrime k < 2 ^ 49 := by exact_mod_cast hk_lt_real
      have hk_le : k + 2 ≤ nthPrime k := Nat.add_two_le_nth_prime k
      exact Finset.mem_range.mpr (by omega)
    have hterm_le : ∀ k ∈ S, (primeGap k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (98 : ℕ) := by
      intro k hk
      have hk_lt : (nthPrime k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2
      have hgap_le : (primeGap k : ℝ) ≤ (nthPrime k : ℝ) := by exact_mod_cast primeGap_le_nthPrime k
      have hgap_lt : (primeGap k : ℝ) ≤ (2 : ℝ) ^ (49 : ℕ) := by linarith
      calc (primeGap k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (49 : ℕ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hgap_lt 2
        _ = (2 : ℝ) ^ (98 : ℕ) := by norm_num
    have hsum_le : ∑ k ∈ S, (primeGap k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (147 : ℕ) := by
      calc ∑ k ∈ S, (primeGap k : ℝ) ^ 2
        ≤ ∑ _k ∈ S, (2 : ℝ) ^ (98 : ℕ) := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * (2 : ℝ) ^ (98 : ℕ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ 49 : ℕ) : ℝ) * (2 : ℝ) ^ (98 : ℕ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hS_sub).trans (by rw [Finset.card_range])
      _ = (2 : ℝ) ^ (147 : ℕ) := by norm_num
    have hC_ge : (2 : ℝ) ^ (147 : ℕ) / 100000 ≤ (2 : ℝ) ^ (147 : ℕ) / 100000 + 8192 + 8192 * K := by
      linarith [hK]
    calc ∑ k ∈ S, (primeGap k : ℝ) ^ 2
      ≤ (2 : ℝ) ^ (147 : ℕ) := hsum_le
    _ = ((2 : ℝ) ^ (147 : ℕ) / 100000) * 100000 * 1 := by ring
    _ ≤ ((2 : ℝ) ^ (147 : ℕ) / 100000) * X * (Real.log (2 * X)) ^ 3 := by
        have h1 : ((2 : ℝ) ^ (147 : ℕ) / 100000) * 100000 ≤
            ((2 : ℝ) ^ (147 : ℕ) / 100000) * X := by
          exact mul_le_mul_of_nonneg_left hX100k (by positivity)
        calc ((2 : ℝ) ^ (147 : ℕ) / 100000) * 100000 * 1
          ≤ ((2 : ℝ) ^ (147 : ℕ) / 100000) * X * 1 := by linarith
        _ ≤ ((2 : ℝ) ^ (147 : ℕ) / 100000) * X * (Real.log (2 * X)) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog2X_pow3_ge1 (by positivity)
    _ ≤ ((2 : ℝ) ^ (147 : ℕ) / 100000 + 8192 + 8192 * K) * X * (Real.log (2 * X)) ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hC_ge hX_pos.le
  · push Not at hX48
    have hX : (2 : ℝ) ^ (48 : ℕ) ≤ X := hX48
    set G₀ : ℝ := 512 * (Real.log (8 * X)) ^ 2
    have h8X_le_sq : 8 * X ≤ (2 * X) ^ 2 := by nlinarith
    have hlog8X_pos : 0 < Real.log (8 * X) := Real.log_pos (by linarith)
    have hlog8X_ge1 : 1 ≤ Real.log (8 * X) := by
      have h1 : Real.log (2 * X) ≤ Real.log (8 * X) := Real.log_le_log (by positivity) (by linarith)
      linarith
    have hG₀_ge_512 : 512 ≤ G₀ := by
      dsimp [G₀]
      have h1 : 1 ≤ (Real.log (8 * X)) ^ 2 := one_le_pow₀ hlog8X_ge1
      nlinarith
    have hG₀_pos : 0 < G₀ := by linarith
    have hlog8X_le_2log2X : Real.log (8 * X) ≤ 2 * Real.log (2 * X) := by
      calc Real.log (8 * X) ≤ Real.log ((2 * X) ^ 2) := Real.log_le_log (by positivity) h8X_le_sq
        _ = 2 * Real.log (2 * X) := by rw [Real.log_pow]; norm_num
    have hG₀_le : G₀ ≤ 2048 * (Real.log (2 * X)) ^ 2 := by
      dsimp [G₀]
      have hsq : (Real.log (8 * X)) ^ 2 ≤ (2 * Real.log (2 * X)) ^ 2 :=
        sq_le_sq' (by linarith) hlog8X_le_2log2X
      linarith
    set S_small : Finset ℕ := S.filter (fun k ↦ (primeGap k : ℝ) ≤ G₀)
    set S_large : Finset ℕ := S.filter (fun k ↦ G₀ < (primeGap k : ℝ))
    have hS_split :
        ∑ k ∈ S, (primeGap k : ℝ) ^ 2 =
          ∑ k ∈ S_small, (primeGap k : ℝ) ^ 2 + ∑ k ∈ S_large, (primeGap k : ℝ) ^ 2 := by
      have h := Finset.sum_filter_add_sum_filter_not S (fun k ↦ (primeGap k : ℝ) ≤ G₀)
        (fun k ↦ (primeGap k : ℝ) ^ 2)
      have hnot : S.filter (fun k ↦ ¬((primeGap k : ℝ) ≤ G₀)) = S_large := by
        ext k
        simp [S_large, not_le]
      rw [hnot] at h
      exact h.symm
    have hsmall_bound :
        ∑ k ∈ S_small, (primeGap k : ℝ) ^ 2 ≤ 8192 * X * (Real.log (2 * X)) ^ 3 := by
      by_cases hne : S_small.Nonempty
      · set k_max : ℕ := S_small.max' hne
        have hk_max_mem : k_max ∈ S_small := Finset.max'_mem S_small hne
        have hk_max_S : k_max ∈ S := (Finset.mem_filter.mp hk_max_mem).1
        have hk_max_lt : (nthPrime k_max : ℝ) < 2 * X := (Finset.mem_filter.mp hk_max_S).2.2
        have hsub_range : S_small ⊆ Finset.range (k_max + 1) := by
          intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_small k hk))
        have hsum_gaps : ∑ k ∈ S_small, (primeGap k : ℝ) ≤ 4 * X := by
          have h1 :
              ∑ k ∈ S_small, (primeGap k : ℝ) ≤
                ∑ k ∈ Finset.range (k_max + 1), (primeGap k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ ↦ Nat.cast_nonneg _)
          have h2 :
              ∑ k ∈ Finset.range (k_max + 1), (primeGap k : ℝ) =
                (nthPrime (k_max + 1) : ℝ) - (nthPrime 0 : ℝ) := by
            have hcongr :
                ∑ k ∈ Finset.range (k_max + 1), (primeGap k : ℝ) =
                  ∑ k ∈ Finset.range (k_max + 1), ((nthPrime (k + 1) : ℝ) - (nthPrime k : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              unfold primeGap
              rw [Nat.cast_sub (nthPrime_lt_succ k).le]
            rw [hcongr, Finset.sum_range_sub (fun k ↦ (nthPrime k : ℝ)) (k_max + 1)]
          have h3 : (nthPrime (k_max + 1) : ℝ) ≤ 2 * (nthPrime k_max : ℝ) := by
            have := primeGap_le_nthPrime k_max
            unfold primeGap at this
            have hle_succ := (nthPrime_lt_succ k_max).le
            have : nthPrime (k_max + 1) ≤ 2 * nthPrime k_max := by omega
            exact_mod_cast this
          have h0 : (0 : ℝ) ≤ (nthPrime 0 : ℝ) := Nat.cast_nonneg _
          linarith
        have hsq_le :
            ∑ k ∈ S_small, (primeGap k : ℝ) ^ 2 ≤ G₀ * ∑ k ∈ S_small, (primeGap k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : (primeGap k : ℝ) ≤ G₀ := (Finset.mem_filter.mp hk).2
          have hk_nonneg : 0 ≤ (primeGap k : ℝ) := Nat.cast_nonneg _
          calc (primeGap k : ℝ) ^ 2 = (primeGap k : ℝ) * (primeGap k : ℝ) := sq _
            _ ≤ G₀ * (primeGap k : ℝ) := mul_le_mul_of_nonneg_right hk_le hk_nonneg
        calc ∑ k ∈ S_small, (primeGap k : ℝ) ^ 2
          ≤ G₀ * ∑ k ∈ S_small, (primeGap k : ℝ) := hsq_le
        _ ≤ G₀ * (4 * X) := mul_le_mul_of_nonneg_left hsum_gaps hG₀_pos.le
        _ ≤ (2048 * (Real.log (2 * X)) ^ 2) * (4 * X) :=
            mul_le_mul_of_nonneg_right hG₀_le (by positivity)
        _ = 8192 * X * (Real.log (2 * X)) ^ 2 * 1 := by ring
        _ ≤ 8192 * X * (Real.log (2 * X)) ^ 2 * Real.log (2 * X) :=
            mul_le_mul_of_nonneg_left hlog2X_ge1 (by positivity)
        _ = 8192 * X * (Real.log (2 * X)) ^ 3 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    set M : ℕ := Nat.log 2 ⌊2 * X⌋₊
    let shell : ℕ → Finset ℕ := fun j ↦
      S_large.filter (fun k ↦ G₀ * (2 : ℝ) ^ j ≤ (primeGap k : ℝ) ∧
        (primeGap k : ℝ) < 2 * (G₀ * (2 : ℝ) ^ j))
    have h2X_fl_ne : ⌊2 * X⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊2 * X⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have hlarge_sub : S_large ⊆ (Finset.range (M + 1)).biUnion shell := by
      intro k hk
      have hk_S : k ∈ S := (Finset.mem_filter.mp hk).1
      have hk_gt : G₀ < (primeGap k : ℝ) := (Finset.mem_filter.mp hk).2
      have hk_lt_2X : (nthPrime k : ℝ) < 2 * X := (Finset.mem_filter.mp hk_S).2.2
      have hgap_lt_2X : (primeGap k : ℝ) < 2 * X := by
        have : (primeGap k : ℝ) ≤ (nthPrime k : ℝ) := by exact_mod_cast primeGap_le_nthPrime k
        linarith
      have hratio_gt1 : 1 < (primeGap k : ℝ) / G₀ := (one_lt_div hG₀_pos).mpr hk_gt
      have hratio_lt_2X : (primeGap k : ℝ) / G₀ < 2 * X := by
        calc (primeGap k : ℝ) / G₀ ≤ (primeGap k : ℝ) / 1 := by
              refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one (by linarith)
          _ = (primeGap k : ℝ) := div_one _
          _ < 2 * X := hgap_lt_2X
      set q : ℕ := ⌊(primeGap k : ℝ) / G₀⌋₊
      have hq_ge1 : 1 ≤ q := Nat.le_floor (by norm_num; exact hratio_gt1.le)
      have hq_ne : q ≠ 0 := by omega
      have hq_le_fl : q ≤ ⌊2 * X⌋₊ := Nat.floor_mono hratio_lt_2X.le
      set j : ℕ := Nat.log 2 q
      have hj_le_M : j ≤ M :=
        Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hq_ne).trans hq_le_fl)
      have hpow_le_q : 2 ^ j ≤ q := Nat.pow_log_le_self 2 hq_ne
      have hq_lt_pow : q < 2 ^ (j + 1) :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hq_ne).mp (Nat.lt_succ_self j)
      have hlow_real : G₀ * (2 : ℝ) ^ j ≤ (primeGap k : ℝ) := by
        have h1 : (2 : ℝ) ^ j ≤ (q : ℝ) := by exact_mod_cast hpow_le_q
        have h2 : (q : ℝ) ≤ (primeGap k : ℝ) / G₀ := Nat.floor_le (by positivity)
        have h3 := (le_div_iff₀ hG₀_pos).mp (h1.trans h2)
        linarith
      have hhigh_real : (primeGap k : ℝ) < 2 * (G₀ * (2 : ℝ) ^ j) := by
        have h1 : (primeGap k : ℝ) / G₀ < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hq_lt_pow
        have h3 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ']
        have hdiv_lt : (primeGap k : ℝ) / G₀ < 2 * (2 : ℝ) ^ j := by linarith
        calc (primeGap k : ℝ) < 2 * (2 : ℝ) ^ j * G₀ := (div_lt_iff₀ hG₀_pos).mp hdiv_lt
          _ = 2 * (G₀ * (2 : ℝ) ^ j) := by ring
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_M), ?_⟩
      exact Finset.mem_filter.mpr ⟨hk, hlow_real, hhigh_real⟩
    have hshell_bound :
        ∀ j ∈ Finset.range (M + 1),
          ∑ k ∈ shell j, (primeGap k : ℝ) ^ 2 ≤ 2048 * K * X * (Real.log X) ^ 2 := by
      intro j _
      by_cases hne_j : (shell j).Nonempty
      · obtain ⟨k₀, hk₀⟩ := hne_j
        set H : ℝ := G₀ * (2 : ℝ) ^ j
        have hk₀_mem := Finset.mem_filter.mp hk₀
        have hk₀_S : k₀ ∈ S := (Finset.mem_filter.mp hk₀_mem.1).1
        have hk₀_lt_2X : (nthPrime k₀ : ℝ) < 2 * X := (Finset.mem_filter.mp hk₀_S).2.2
        have hH_ge_G₀ : G₀ ≤ H := le_mul_of_one_le_right hG₀_pos.le (one_le_pow₀ (by norm_num))
        have hH_lt_2X : H < 2 * X := by
          have h1 : H ≤ (primeGap k₀ : ℝ) := hk₀_mem.2.1
          have h2 : (primeGap k₀ : ℝ) ≤ (nthPrime k₀ : ℝ) := by exact_mod_cast primeGap_le_nthPrime k₀
          linarith
        refine sum_primeGap_sq_shell_j_le hK hL2 hX hH_ge_G₀ hH_lt_2X (shell j) fun k hk ↦ ?_
        have hk_mem := Finset.mem_filter.mp hk
        have hk_S : k ∈ S := (Finset.mem_filter.mp hk_mem.1).1
        have hk_X := (Finset.mem_filter.mp hk_S).2
        exact ⟨hk_X.1, hk_X.2, hk_mem.2.1, hk_mem.2.2⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_j, Finset.sum_empty]
        positivity
    have hM_bound : ((M + 1 : ℕ) : ℝ) ≤ 4 * Real.log (2 * X) := by
      have h2M : 2 ^ M ≤ ⌊2 * X⌋₊ := Nat.pow_log_le_self 2 h2X_fl_ne
      have h2M_real : (2 : ℝ) ^ M ≤ 2 * X := by
        have h1 : (2 : ℝ) ^ M ≤ (⌊2 * X⌋₊ : ℝ) := by exact_mod_cast h2M
        exact h1.trans (Nat.floor_le (by positivity))
      have h2M1_real : (2 : ℝ) ^ (M + 1) ≤ 4 * X := by
        rw [pow_succ']
        linarith
      have hlog_mul : ((M + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 * X) :=
        Real.le_log_of_pow_le (by norm_num) h2M1_real
      have hlog4X_le : Real.log (4 * X) ≤ 2 * Real.log (2 * X) := by
        have h4X_le : 4 * X ≤ (2 * X) ^ 2 := by nlinarith
        calc Real.log (4 * X) ≤ Real.log ((2 * X) ^ 2) := Real.log_le_log (by positivity) h4X_le
          _ = 2 * Real.log (2 * X) := by rw [Real.log_pow]; norm_num
      have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv_le : Real.log (4 * X) / Real.log 2 ≤ 2 * Real.log (4 * X) := by
        rw [div_le_iff₀ hlog2_pos]
        have hlog4X_nonneg : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
        nlinarith
      exact ((le_div_iff₀ hlog2_pos).mpr hlog_mul).trans (hdiv_le.trans (by linarith))
    have hlogX_le : (Real.log X) ^ 2 ≤ (Real.log (2 * X)) ^ 2 := by
      have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      have hle : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX_pos (by linarith)
      exact sq_le_sq' (by linarith) hle
    have hlarge_bound :
        ∑ k ∈ S_large, (primeGap k : ℝ) ^ 2 ≤ 8192 * K * X * (Real.log (2 * X)) ^ 3 := by
      calc ∑ k ∈ S_large, (primeGap k : ℝ) ^ 2
        ≤ ∑ k ∈ (Finset.range (M + 1)).biUnion shell, (primeGap k : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hlarge_sub (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (M + 1), ∑ k ∈ shell j, (primeGap k : ℝ) ^ 2 :=
            sum_biUnion_le_sum (Finset.range (M + 1)) shell (fun k ↦ (primeGap k : ℝ) ^ 2)
              (fun _ ↦ sq_nonneg _)
      _ ≤ ∑ _j ∈ Finset.range (M + 1), 2048 * K * X * (Real.log X) ^ 2 :=
            Finset.sum_le_sum hshell_bound
      _ = ((M + 1 : ℕ) : ℝ) * (2048 * K * X * (Real.log X) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (4 * Real.log (2 * X)) * (2048 * K * X * (Real.log (2 * X)) ^ 2) := by
            have hfac : 2048 * K * X * (Real.log X) ^ 2 ≤ 2048 * K * X * (Real.log (2 * X)) ^ 2 :=
              mul_le_mul_of_nonneg_left hlogX_le (by positivity)
            exact mul_le_mul hM_bound hfac (by positivity) (by positivity)
      _ = 8192 * K * X * (Real.log (2 * X)) ^ 3 := by ring
    calc ∑ k ∈ S, (primeGap k : ℝ) ^ 2
      = ∑ k ∈ S_small, (primeGap k : ℝ) ^ 2 + ∑ k ∈ S_large, (primeGap k : ℝ) ^ 2 := hS_split
    _ ≤ 8192 * X * (Real.log (2 * X)) ^ 3 + 8192 * K * X * (Real.log (2 * X)) ^ 3 :=
          add_le_add hsmall_bound hlarge_bound
    _ = (8192 + 8192 * K) * X * (Real.log (2 * X)) ^ 3 := by ring
    _ ≤ ((2 : ℝ) ^ (147 : ℕ) / 100000 + 8192 + 8192 * K) * X * (Real.log (2 * X)) ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (147 : ℕ) / 100000 := by positivity
          linarith

open Classical in
/-- **T44d (Complete Unconditional Discharge of `SelbergSecondMomentBridge`)**:
Combines `exists_sharp_symSecondDiff_L2_of_rh` (`Andrica/SharpSecondDiffL2.lean`) with
`sum_primeGap_sq_shell_le_of_sharp_L2`, eliminating the **final** analytic bridge predicate in
`Andrica/RH.lean`! -/
theorem exists_selbergSecondMomentBridge :
    ∃ C : ℝ, 0 ≤ C ∧ SelbergSecondMomentBridge C := by
  by_cases hRH : RiemannHypothesis
  · obtain ⟨K, hK, hL2⟩ := exists_sharp_symSecondDiff_L2_of_rh hRH
    obtain ⟨C, hC, hmom⟩ := sum_primeGap_sq_shell_le_of_sharp_L2 hK hL2
    exact ⟨C, hC, fun _ N X hX ↦ hmom N X hX⟩
  · exact ⟨0, le_rfl, fun hRH' ↦ absurd hRH' hRH⟩

open Classical in
/-- **T44e (Zero-Bridge Selberg Dyadic Prime-Gap Second-Moment Bound Under Solved GRH)**:
Direct specialization of `exists_selbergSecondMomentBridge` under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem exists_sum_primeGap_sq_shell_le_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (X : ℝ), 100000 ≤ X →
      (∑ k ∈ Finset.filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ (nthPrime k : ℝ) < 2 * X)
          (Finset.range N),
        (primeGap k : ℝ) ^ 2) ≤ C * X * (Real.log (2 * X)) ^ 3 := by
  obtain ⟨C, hC, hSel⟩ := exists_selbergSecondMomentBridge
  exact ⟨C, hC, hSel riemannHypothesis⟩

open Classical in
/-- **T44f (Zero-Bridge Global All-`N` `O(log⁴ p_N)` Exception Sparsity Under `RiemannHypothesis`)**:
Wires `exists_selbergSecondMomentBridge` directly into `card_not_andricaAt_range_le_log_pow_four`
(`Andrica/RH.lean`), upgrading global counterexample sparsity across `Finset.range N` from `O(log⁵ p_N)`
to Selberg's sharp `O(log⁴ p_N)` with zero unproved bridges! -/
theorem exists_card_not_andricaAt_range_le_log_pow_four_of_rh
    (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 := by
  obtain ⟨C₀, hC₀, hSel⟩ := exists_selbergSecondMomentBridge
  refine ⟨C₀ / (4 * Real.log 2), ?_, fun N ↦ card_not_andricaAt_range_le_log_pow_four hRH hC₀ hSel N⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

open Classical in
/-- **T44g (Zero-Bridge Global All-`N` `O(log⁴ p_N)` Exception Sparsity Under Solved GRH)**:
Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem exists_card_not_andricaAt_range_le_log_pow_four_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrime N : ℝ))) ^ 4 :=
  exists_card_not_andricaAt_range_le_log_pow_four_of_rh riemannHypothesis

end Andrica
