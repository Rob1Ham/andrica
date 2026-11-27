import Andrica.SixEleventhsCofactorGateway
import Andrica.NineSixteenthsCofactorGateway

/-!
# Track A — Uniform-`K₁` Zero-Collar `Wheel-210` (`d ≥ 11`, `gcd(d, 210) = 1`) `(9 / 10) * H` Floor-Free Chebyshev Gateway (`T119`, Gateway `3P⁵`)

Choosing the uniform hyperbola split `K₁(n) := Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ θ)` (`with D₁(n) := nthPrime n / K₁(n)`)
across all `16` divisors `g ∣ 210` makes `(p_n / g) / K₁ = (p_n / K₁) / g = D₁ / g`, so `g * e ≤ D₁` holds identically
with zero collar (`Collar = ∅`, zero Brun–Titchmarsh needed), eliminating 100% of multiples of `2, 3, 5, 7`
from `Finset.Icc 2 D₁` while keeping the `(9 / 10) * H = 0.90 H` gateway threshold at both `θ = 6 / 11` and `θ = 9 / 16`.
-/

namespace Andrica

/-- **T119.1 (Exact `210`-Divisor Möbius Orthogonality Identity)**:
For every `1 ≤ d`, `∑_{g ∣ 210, g ∣ d} μ(g) = 1` if `Nat.Coprime d 210` and `0` otherwise. -/
theorem sum_moebius_divisors_210_dvd_eq {d : ℕ} (hd : 1 ≤ d) :
    (∑ g ∈ ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d),
      (ArithmeticFunction.moebius g : ℝ)) =
      if Nat.Coprime d 210 then 1 else 0 := by
  set c := Nat.gcd d 210
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_left 210 (by omega : 0 < d)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hfilt : ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d) = c.divisors := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hg210, _⟩, hgd⟩
      exact ⟨Nat.dvd_gcd hgd hg210, hc_ne⟩
    · rintro ⟨hgc, _⟩
      exact ⟨⟨dvd_trans hgc (Nat.gcd_dvd_right d 210), by decide⟩,
        dvd_trans hgc (Nat.gcd_dvd_left d 210)⟩
  rw [hfilt]
  have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f c)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at h
  exact h

private lemma psi_Ioc_sub_t119 {a b : ℕ} (hab : a ≤ b) :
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

private lemma abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t119
    {θ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    {L U K a : ℕ} (ha1 : 1 ≤ a)
    (hL_ge1 : 1 ≤ L) (hLU : L ≤ U) (hU_le : U ≤ 2 * L)
    (hK_pos : 0 < K) (hH_lt_K : U - L < K) (ha_le_LK : a ≤ L / K)
    {C_H : ℝ} (hC_H_ge1 : 1 ≤ C_H) (hH_le : ((U - L : ℕ) : ℝ) ≤ C_H * Real.sqrt (L : ℝ))
    (hK_le_rpow : (K : ℝ) ≤ (L : ℝ) ^ θ) :
    |(∑ d ∈ Finset.Icc a (U / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) -
          ((U - L : ℕ) : ℝ) / (d : ℝ))) -
      (∑ d ∈ Finset.Icc a (L / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ))))| ≤
      (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - (1 - θ) / 2 : ℝ) := by
  set H := U - L
  set η : ℝ := (1 - θ) / 2
  have hη_eq : η = (1 - θ) / 2 := rfl
  have hη_pos : 0 < η := by linarith only [hθ_hi, hη_eq]
  have hη_lt : η < 1 / 4 := by linarith only [hθ_lo, hη_eq]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1_le : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hU_eq : U = L + H := by omega
  have hL_div_le_U_div : L / K ≤ U / K := Nat.div_le_div_right hLU
  have hU_div_le : U / K ≤ L / K + 1 := by
    have hL_lt : L < K * (L / K + 1) := Nat.lt_mul_div_succ L hK_pos
    have hU_lt : U < (L / K + 2) * K := by
      have : U < L + K := by omega
      nlinarith
    have hdiv_lt : U / K < L / K + 2 := (Nat.div_lt_iff_lt_mul hK_pos).mpr hU_lt
    omega
  have hcongr :
      (∑ d ∈ Finset.Icc a (L / K),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K (L / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) =
      (∑ d ∈ Finset.Icc a (L / K),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((L : ℝ) / (d : ℝ)))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hK_le_Ld : K ≤ L / d := by
      have hdK : d * K ≤ L := (Nat.le_div_iff_mul_le hK_pos).mp hd.2
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
    rw [max_eq_right hK_le_Ld]
    exact psi_div_natCast_sub_eq_chebyshevPsiRemainder_diff (by omega : 1 ≤ d) hLU
  have hsplit : U / K = L / K ∨ U / K = L / K + 1 := by omega
  rcases hsplit with heq | hsucc
  · rw [heq, hcongr, sub_self, abs_zero]
    positivity
  · set dstar := L / K + 1
    have hIcc_eq : Finset.Icc a (U / K) = insert dstar (Finset.Icc a (L / K)) := by
      rw [hsucc]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdstar_not_mem : dstar ∉ Finset.Icc a (L / K) := by
      simp only [Finset.mem_Icc, dstar]
      omega
    rw [hIcc_eq, Finset.sum_insert hdstar_not_mem, hcongr, add_sub_cancel_right]
    set M := max K (L / dstar)
    have hdstar_pos : 0 < dstar := by omega
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith)
    have hL_le_Ud : L / dstar ≤ U / dstar := Nat.div_le_div_right hLU
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hL_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (L / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub_t119 hM_le_Ud).symm
    have hpsi_nonneg : 0 ≤ Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) := by
      rw [hpsi_eq]
      exact Finset.sum_nonneg fun k _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hlog_U : Real.log (U : ℝ) ≤ (2 / η) * (L : ℝ) ^ η := by
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hU_le_R : (U : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hU_le
      have h1 : Real.log (U : ℝ) ≤ Real.log (2 * (L : ℝ)) := Real.log_le_log hU_pos hU_le_R
      have h2 : Real.log (2 * (L : ℝ)) = (1 / η) * Real.log ((2 * (L : ℝ)) ^ η) := by
        rw [Real.log_rpow (by positivity)]
        field_simp [hη_pos.ne']
      have h3 : Real.log ((2 * (L : ℝ)) ^ η) ≤ (2 * (L : ℝ)) ^ η :=
        Real.log_le_self (by positivity)
      have h4 : (2 * (L : ℝ)) ^ η = (2 : ℝ) ^ η * (L : ℝ) ^ η :=
        Real.mul_rpow (by norm_num) hL_pos.le
      have h5 : (2 : ℝ) ^ η ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hη_lt] : η ≤ 1)
      have h6 : (1 / η) * ((2 * (L : ℝ)) ^ η) ≤ (2 / η) * (L : ℝ) ^ η := by
        rw [h4]
        have hLη_nn : 0 ≤ (L : ℝ) ^ η := Real.rpow_nonneg hL_pos.le η
        have h1η_nn : 0 ≤ 1 / η := by positivity
        calc (1 / η) * ((2 : ℝ) ^ η * (L : ℝ) ^ η)
            ≤ (1 / η) * (2 * (L : ℝ) ^ η) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hLη_nn) h1η_nn
          _ = (2 / η) * (L : ℝ) ^ η := by ring
      have h1η_nn : 0 ≤ 1 / η := by positivity
      linarith only [h1, h2, h6, mul_le_mul_of_nonneg_left h3 h1η_nn]
    have hdstar_ge : (L : ℝ) ^ (1 - θ : ℝ) ≤ (dstar : ℝ) := by
      have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
      have hL_lt_Kd_R : (L : ℝ) < (K : ℝ) * (dstar : ℝ) := by exact_mod_cast hL_lt_Kd
      have h1 : (L : ℝ) / (K : ℝ) < (dstar : ℝ) := (div_lt_iff₀ hK_pos_R).mpr (by linarith only [hL_lt_Kd_R])
      have h2 : (L : ℝ) ^ (1 - θ : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
        have ha : (L : ℝ) / (L : ℝ) ^ θ ≤ (L : ℝ) / (K : ℝ) :=
          div_le_div_of_nonneg_left hL_pos.le hK_pos_R hK_le_rpow
        have hb : (L : ℝ) / (L : ℝ) ^ θ = (L : ℝ) ^ (1 - θ : ℝ) := by
          rw [show (L : ℝ) / (L : ℝ) ^ θ =
              (L : ℝ) ^ (1 : ℝ) / (L : ℝ) ^ θ by rw [Real.rpow_one],
            ← Real.rpow_sub hL_pos]
        linarith only [ha, hb]
      linarith only [h1, h2]
    have hH_div_dstar : (H : ℝ) / (dstar : ℝ) ≤ C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ) := by
      have hL_exp_pos : (0 : ℝ) < (L : ℝ) ^ (1 - θ : ℝ) := Real.rpow_pos_of_pos hL_pos _
      have h1 : (H : ℝ) / (dstar : ℝ) ≤ (C_H * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (1 - θ : ℝ) :=
        div_le_div₀ (by positivity) hH_le hL_exp_pos hdstar_ge
      have h2 : (C_H * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (1 - θ : ℝ) =
          C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hL_pos]
        congr 2
        ring
      linarith only [h1, h2]
    have hcount_le : ((U / dstar - M : ℕ) : ℝ) ≤ (H : ℝ) / (dstar : ℝ) := by
      have hmul_le : (U / dstar - K) * dstar ≤ H := by
        have h1 : (U / dstar - K) * dstar = (U / dstar) * dstar - K * dstar :=
          Nat.sub_mul (U / dstar) K dstar
        have h2 : (U / dstar) * dstar ≤ U := Nat.div_mul_le_self U dstar
        have hL_lt_Kd : L < K * dstar := Nat.lt_mul_div_succ L hK_pos
        omega
      have hsub_le : U / dstar - M ≤ U / dstar - K := Nat.sub_le_sub_left hK_le_M _
      have hmul_le_R : ((U / dstar - M : ℕ) : ℝ) * (dstar : ℝ) ≤ (H : ℝ) := by
        have h_nat : (U / dstar - M) * dstar ≤ H :=
          le_trans (Nat.mul_le_mul_right dstar hsub_le) hmul_le
        exact_mod_cast h_nat
      have hdstar_pos_R : (0 : ℝ) < (dstar : ℝ) := by exact_mod_cast hdstar_pos
      exact (le_div_iff₀ hdstar_pos_R).mpr hmul_le_R
    have hcoef_eq : (4 * C_H / (1 - θ)) = (2 * C_H) / η := by
      dsimp only [η]
      field_simp [(by linarith only [hθ_hi] : (1 - θ : ℝ) ≠ 0)]
      ring
    have hexp_eq : (θ - 1 / 2 : ℝ) + η = 1 / 2 - η := by
      dsimp only [η]
      ring
    have hpsi_le : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) ≤
        (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) := by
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
          (C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ)) * ((2 / η) * (L : ℝ) ^ η) := by
        refine mul_le_mul (le_trans hcount_le hH_div_dstar) hlog_U ?_ (by positivity)
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
      have h2 : (C_H * (L : ℝ) ^ (θ - 1 / 2 : ℝ)) * ((2 / η) * (L : ℝ) ^ η) =
          (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) := by
        rw [hcoef_eq, ← hexp_eq, Real.rpow_add hL_pos]
        ring
      linarith only [hsum_le, h1, h2]
    have hpow_le : (L : ℝ) ^ (θ - 1 / 2 : ℝ) ≤ (L : ℝ) ^ (1 / 2 - η : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1_le (by linarith only [hθ_hi, hη_eq])
    have hC_H_le : C_H ≤ 4 * C_H / (1 - θ) := by
      have h4_le : 1 ≤ 4 / (1 - θ) := by
        rw [one_le_div (by linarith only [hθ_hi])]
        linarith only [hθ_lo, hθ_hi]
      calc C_H = C_H * 1 := (mul_one C_H).symm
        _ ≤ C_H * (4 / (1 - θ)) := mul_le_mul_of_nonneg_left h4_le (by positivity)
        _ = 4 * C_H / (1 - θ) := by ring
    have hH_div_le : (H : ℝ) / (dstar : ℝ) ≤ (4 * C_H / (1 - θ)) * (L : ℝ) ^ (1 / 2 - η : ℝ) :=
      hH_div_dstar.trans (mul_le_mul hC_H_le hpow_le (by positivity) (by positivity))
    have hH_div_nonneg : 0 ≤ (H : ℝ) / (dstar : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith only [hpsi_nonneg, hpsi_le, hH_div_le, hH_div_nonneg]

/-- **T119.2 (Two-Sided Uniform-`K₁` Scaled Chebyshev Remainder Vanishing Law Across `g ≤ 210`)**:
For any `1 / 2 < θ < 1`, `0 < δ < 1 / 2`, `1 ≤ g ≤ 210`, and `ε > 0`, a universal single-endpoint `X^(1/2 - δ)`
sawtooth bound up to `X^θ` implies `|∑_{e=1}^{D₁ / g} (Δψ(U_n / (g e)) - Δψ(p_n / (g e)))| ≤ ε * H` eventually. -/
theorem exists_scaled_interval_chebyshevPsiRemainder_abs_sum_le_of_single
    {θ δ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    (hδ_pos : 0 < δ) (hδ_hi : δ < 1 / 2)
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (1 / 2 - δ : ℝ))
    {g : ℕ} (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |∑ e ∈ Finset.Icc 1
          ((nthPrime n / Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ θ)) / g),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
        ε * (andricaSpan n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := hsingle
  have hmert_tend :=
    Metric.tendsto_atTop.mp tendsto_sum_vonMangoldt_div_sub_log_neg_eulerMascheroni
      (ε / 24 : ℝ) (by positivity)
  obtain ⟨D_m, hD_m⟩ := hmert_tend
  set D₀ : ℕ := max D_m (max 16 (Nat.ceil (24 / ε) + 2))
  have hMert_abs : ∀ K' D' : ℕ, D₀ ≤ K' → D₀ ≤ D' →
      |(∑ k ∈ Finset.Icc 2 K', ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 1 D', (1 : ℝ) / (d : ℝ)) -
        (Real.log (K' : ℝ) + Real.log (D' : ℝ))| ≤ ε / 12 := by
    intro K' D' hK' hD'
    have hK'_ge_Dm : D_m ≤ K' := le_trans (le_max_left _ _) hK'
    have hD'_ge_ceil : Nat.ceil (24 / ε) + 2 ≤ D' :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD'
    have hD'_ge1 : 1 ≤ D' := by omega
    have h1 := hD_m K' hK'_ge_Dm
    rw [Real.dist_eq] at h1
    have h2 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hD'_ge1
    have hD'_pos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast (by omega : 0 < D')
    have hceil_le : (24 / ε : ℝ) ≤ (D' : ℝ) := by
      have h24 : (24 / ε : ℝ) ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
      have hD'_cast : ((Nat.ceil (24 / ε) : ℕ) : ℝ) ≤ (D' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (24 / ε) ≤ D')
      linarith only [h24, hD'_cast]
    have hinv_le : 1 / (D' : ℝ) ≤ ε / 24 := by
      have h24_eq : 1 / (ε / 24) = 24 / ε := by ring
      exact (one_div_le hD'_pos (by positivity)).mpr (by linarith only [hceil_le, h24_eq])
    have h1' := abs_lt.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hinv_le]
  set η : ℝ := (1 - θ) / 2
  have hη_eq : η = (1 - θ) / 2 := rfl
  have hη_pos : 0 < η := by linarith only [hθ_hi, hη_eq]
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hL210_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hp_atTop (210 * B + 210)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := hM n hn
    have h2 : (nthPrime n : ℝ) ≤ 210 * ((nthPrime n / 210 : ℕ) : ℝ) + 209 := by
      have : nthPrime n ≤ 210 * (nthPrime n / 210) + 209 := by omega
      exact_mod_cast this
    linarith only [h1, h2]
  have hL210_θ_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ)).comp hL210_atTop
  have hL210_1θ_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_hi] : 0 < 1 - θ)).comp hL210_atTop
  have hL210_θhalf_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (θ - 1 / 2 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ - 1 / 2)).comp hL210_atTop
  have hL210_η_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ η)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp hL210_atTop
  have hp_38_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 8 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hp_atTop
  have hp_delta_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ δ)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ_pos).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      ((420 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ∧
      (D₀ : ℝ) + 1 ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ ∧
      (D₀ : ℝ) + 1 ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) ∧
      (100 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (θ - 1 / 2 : ℝ)) ∧
      ((400 : ℝ) / (ε * (1 - θ)) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ η ∧
      32 / ε + 12 / ε ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) ∧
      12 * C / ε ≤ (nthPrime n : ℝ) ^ δ ∧
      8500 / ε + 25 ≤ Real.sqrt (nthPrime n : ℝ)) := by
    have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (nthPrime n : ℝ))
        Filter.atTop Filter.atTop := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_atTop
    exact ((hL210_atTop.eventually_ge_atTop 420).and
      ((hL210_θ_atTop.eventually_ge_atTop ((D₀ : ℝ) + 1)).and
        ((hL210_1θ_atTop.eventually_ge_atTop ((D₀ : ℝ) + 1)).and
          (hL210_θhalf_atTop.eventually_ge_atTop 100)))).and
      ((hL210_η_atTop.eventually_ge_atTop (400 / (ε * (1 - θ)))).and
        ((hp_38_atTop.eventually_ge_atTop (32 / ε + 12 / ε)).and
          ((hp_delta_atTop.eventually_ge_atTop (12 * C / ε)).and
            (hsqrt_atTop.eventually_ge_atTop (8500 / ε + 25)))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨⟨hL210_420, hL210_θ_ge, hL210_1θ_ge, hL210_θhalf_ge⟩,
    ⟨hL210_η_ge, hp_38_ge, hp_delta_ge, hsqrt_ge⟩⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set L210 := p / 210
  set K₁ := Nat.floor ((L210 : ℝ) ^ θ)
  set D₁ := p / K₁
  set L_g := p / g
  set U_g := U / g
  set H_g := U_g - L_g
  set E_g := L_g / K₁
  set D_g' := U_g / K₁
  have hEg_eq : D₁ / g = E_g := by
    dsimp only [D₁, E_g, L_g]
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hEg_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 2 ≤ p := two_le_nthPrime n
    exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : 2 ≤ p := two_le_nthPrime n
    exact_mod_cast (by omega : 1 ≤ p)
  have hL210_pos : (0 : ℝ) < (L210 : ℝ) := lt_of_lt_of_le (by norm_num) hL210_420
  have hL210_ge1_R : (1 : ℝ) ≤ (L210 : ℝ) := by linarith only [hL210_420]
  have hL210_ge1 : 1 ≤ L210 := by exact_mod_cast hL210_ge1_R
  have hL210_le_Lg : L210 ≤ L_g := by
    dsimp only [L210, L_g]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr
      (le_trans (Nat.mul_le_mul_left L210 hg_hi) (Nat.div_mul_le_self p 210))
  have hL210_le_Lg_R : (L210 : ℝ) ≤ (L_g : ℝ) := by exact_mod_cast hL210_le_Lg
  have hLg_pos : (0 : ℝ) < (L_g : ℝ) := lt_of_lt_of_le hL210_pos hL210_le_Lg_R
  have hLg_ge1 : 1 ≤ L_g := le_trans hL210_ge1 hL210_le_Lg
  have hLg_le_p : L_g ≤ p := Nat.div_le_self p g
  have hLg_le_p_R : (L_g : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLg_le_p
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hLg_le_Ug : L_g ≤ U_g := Nat.div_le_div_right hp_le_U
  have hUg_eq : U_g = L_g + H_g := by omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_bounds.1, Real.sqrt_pos.mpr hp_pos]
  have h25_sqrt : 25 ≤ Real.sqrt (p : ℝ) := by
    linarith only [hsqrt_ge, show (0 : ℝ) < 8500 / ε by positivity]
  have hH_ge_20 : (20 : ℝ) ≤ (H : ℝ) := by linarith only [hH_bounds.1, h25_sqrt]
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by linarith only [hH_bounds.2, h25_sqrt]
  have hHg_diff : |(H_g : ℝ) - (H : ℝ) / (g : ℝ)| ≤ 1 := by
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hp_div : g * L_g ≤ p ∧ p < g * L_g + g :=
      ⟨Nat.mul_div_le p g, Nat.lt_mul_div_succ p (by omega : 0 < g)⟩
    have hU_div : g * U_g ≤ U ∧ U < g * U_g + g :=
      ⟨Nat.mul_div_le U g, Nat.lt_mul_div_succ U (by omega : 0 < g)⟩
    have hg_Hg : g * H_g = g * U_g - g * L_g := Nat.mul_sub g U_g L_g
    have hg_le : g * L_g ≤ g * U_g := Nat.mul_le_mul_left g hLg_le_Ug
    have hnat1 : H ≤ g * H_g + g := by omega
    have hnat2 : g * H_g ≤ H + g := by omega
    have hR1 : (H : ℝ) ≤ (g : ℝ) * (H_g : ℝ) + (g : ℝ) := by exact_mod_cast hnat1
    have hR2 : (g : ℝ) * (H_g : ℝ) ≤ (H : ℝ) + (g : ℝ) := by exact_mod_cast hnat2
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add]
      have hdiv : (H : ℝ) / (g : ℝ) ≤ (H_g : ℝ) + 1 :=
        (div_le_iff₀ hg_pos).mpr (by linarith only [hR1])
      linarith only [hdiv]
    · rw [sub_le_iff_le_add]
      have hdiv1 : (H_g : ℝ) ≤ ((H : ℝ) + (g : ℝ)) / (g : ℝ) :=
        (le_div_iff₀ hg_pos).mpr (by linarith only [hR2])
      have hdiv2 : ((H : ℝ) + (g : ℝ)) / (g : ℝ) = (H : ℝ) / (g : ℝ) + 1 := by
        field_simp [hg_pos.ne']
      linarith only [hdiv1, hdiv2]
  have hHg_le_H1 : H_g ≤ H + 1 := by
    have hR : (H_g : ℝ) ≤ (H : ℝ) / (g : ℝ) + 1 := by linarith only [(abs_le.mp hHg_diff).2]
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_lo
    have hdiv_le : (H : ℝ) / (g : ℝ) ≤ (H : ℝ) := div_le_self hH_pos.le hg_ge1
    have hR' : (H_g : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by push_cast; linarith only [hR, hdiv_le]
    exact Nat.cast_le.mp hR'
  have hHg_le_11_10_H : (H_g : ℝ) ≤ (11 / 10 : ℝ) * (H : ℝ) := by
    have hHg_R : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
    linarith only [hHg_R, hH_ge_20]
  have hK1_ge_D0 : D₀ ≤ K₁ := by
    have hfl := Nat.lt_floor_add_one ((L210 : ℝ) ^ θ)
    have hR : (D₀ : ℝ) < (K₁ : ℝ) := by linarith only [hfl, hL210_θ_ge]
    exact (Nat.cast_lt.mp hR).le
  have hK1_pos : 0 < K₁ := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK1_le_rpow210 : (K₁ : ℝ) ≤ (L210 : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg hL210_pos.le _)
  have hK1_le_rpowLg : (K₁ : ℝ) ≤ (L_g : ℝ) ^ θ :=
    hK1_le_rpow210.trans (Real.rpow_le_rpow hL210_pos.le hL210_le_Lg_R (by linarith only [hθ_lo]))
  have hK1_le_rpowUg : (K₁ : ℝ) ≤ (U_g : ℝ) ^ θ :=
    hK1_le_rpowLg.trans (Real.rpow_le_rpow hLg_pos.le (by exact_mod_cast hLg_le_Ug) (by linarith only [hθ_lo]))
  have hK1_le_L210 : K₁ ≤ L210 := by
    have h1 : (L210 : ℝ) ^ θ ≤ (L210 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL210_ge1_R (by linarith only [hθ_hi] : θ ≤ 1)
    exact_mod_cast hK1_le_rpow210.trans h1
  have hK1_le_Lg : K₁ ≤ L_g := le_trans hK1_le_L210 hL210_le_Lg
  have hEg_ge1 : 1 ≤ E_g := Nat.div_pos hK1_le_Lg hK1_pos
  have hEg_le_p : E_g ≤ p := le_trans (Nat.div_le_self L_g K₁) hLg_le_p
  have hDg'_ge_D0 : D₀ ≤ D_g' := by
    have h1 : (L210 : ℝ) / (K₁ : ℝ) ≤ (U_g : ℝ) / (K₁ : ℝ) :=
      div_le_div_of_nonneg_right (hL210_le_Lg_R.trans (by exact_mod_cast hLg_le_Ug)) hK1_pos_R.le
    have h2 : (L210 : ℝ) ^ (1 - θ : ℝ) ≤ (L210 : ℝ) / (K₁ : ℝ) := by
      have ha : (L210 : ℝ) / (L210 : ℝ) ^ θ ≤ (L210 : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hL210_pos.le hK1_pos_R hK1_le_rpow210
      have hb : (L210 : ℝ) / (L210 : ℝ) ^ θ = (L210 : ℝ) ^ (1 - θ : ℝ) := by
        rw [show (L210 : ℝ) / (L210 : ℝ) ^ θ =
            (L210 : ℝ) ^ (1 : ℝ) / (L210 : ℝ) ^ θ by rw [Real.rpow_one],
          ← Real.rpow_sub hL210_pos]
      linarith only [ha, hb]
    have hUg_lt : U_g < K₁ * (D_g' + 1) := Nat.lt_mul_div_succ U_g hK1_pos
    have hUg_lt_R : (U_g : ℝ) < (K₁ : ℝ) * ((D_g' : ℝ) + 1) := by exact_mod_cast hUg_lt
    have h3 : (U_g : ℝ) / (K₁ : ℝ) < (D_g' : ℝ) + 1 :=
      (div_lt_iff₀ hK1_pos_R).mpr (by linarith only [hUg_lt_R])
    have hR : (D₀ : ℝ) < (D_g' : ℝ) := by linarith only [hL210_1θ_ge, h2, h1, h3]
    exact (Nat.cast_lt.mp hR).le
  have hDg'_pos : (0 : ℝ) < (D_g' : ℝ) := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < D_g')
  have hHg_lt_K1 : H_g < K₁ := by
    have hp_le_420 : (p : ℝ) ≤ 211 * (L210 : ℝ) := by
      have h420 : 420 ≤ L210 := by exact_mod_cast hL210_420
      have hnat : p ≤ 210 * L210 + 209 := by omega
      exact_mod_cast (by omega : p ≤ 211 * L210)
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 15 * Real.sqrt (L210 : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (211 * (L210 : ℝ)) := Real.sqrt_le_sqrt hp_le_420
      have h2 : Real.sqrt (211 * (L210 : ℝ)) = Real.sqrt 211 * Real.sqrt (L210 : ℝ) :=
        Real.sqrt_mul (by norm_num) (L210 : ℝ)
      have h3 : Real.sqrt 211 ≤ 15 := by
        have : (211 : ℝ) ≤ (15 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)] using Real.sqrt_le_sqrt this
      nlinarith only [h1, h2, h3, Real.sqrt_nonneg (L210 : ℝ)]
    have hL210_sqrt_ge20 : 20 ≤ Real.sqrt (L210 : ℝ) := by
      have : (20 : ℝ) ^ 2 ≤ (L210 : ℝ) := by linarith only [hL210_420]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)] using Real.sqrt_le_sqrt this
    have hL210_θ_eq : (L210 : ℝ) ^ θ = (L210 : ℝ) ^ (θ - 1 / 2 : ℝ) * Real.sqrt (L210 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL210_pos]
      congr 1
      ring
    have h100_sqrt : 100 * Real.sqrt (L210 : ℝ) ≤ (L210 : ℝ) ^ θ := by
      rw [hL210_θ_eq]
      exact mul_le_mul_of_nonneg_right hL210_θhalf_ge (Real.sqrt_nonneg _)
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hfl := Nat.lt_floor_add_one ((L210 : ℝ) ^ θ)
    have hR : (H_g : ℝ) < (K₁ : ℝ) := by
      linarith only [hHg_R, hsqrt_p_le, hL210_sqrt_ge20, h100_sqrt, hfl]
    exact Nat.cast_lt.mp hR
  have hUg_le_2Lg : U_g ≤ 2 * L_g := by omega
  have hHg_le_46_sqrt : (H_g : ℝ) ≤ 46 * Real.sqrt (L_g : ℝ) := by
    have hp_le_211 : (p : ℝ) ≤ 211 * (L210 : ℝ) := by
      have h420 : 420 ≤ L210 := by exact_mod_cast hL210_420
      have hnat : p ≤ 210 * L210 + 209 := by omega
      exact_mod_cast (by omega : p ≤ 211 * L210)
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 15 * Real.sqrt (L_g : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (211 * (L210 : ℝ)) := Real.sqrt_le_sqrt hp_le_211
      have h2 : Real.sqrt (211 * (L210 : ℝ)) = Real.sqrt 211 * Real.sqrt (L210 : ℝ) :=
        Real.sqrt_mul (by norm_num) (L210 : ℝ)
      have h3 : Real.sqrt 211 ≤ 15 := by
        have : (211 : ℝ) ≤ (15 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)] using Real.sqrt_le_sqrt this
      have h4 : Real.sqrt (L210 : ℝ) ≤ Real.sqrt (L_g : ℝ) := Real.sqrt_le_sqrt hL210_le_Lg_R
      nlinarith only [h1, h2, h3, h4, Real.sqrt_nonneg (L210 : ℝ)]
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hsqrt_Lg_ge1 : 1 ≤ Real.sqrt (L_g : ℝ) := by
      have : (1 : ℝ) ^ 2 ≤ (L_g : ℝ) := by linarith only [hL210_420, hL210_le_Lg_R]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] using Real.sqrt_le_sqrt this
    linarith only [hHg_R, hsqrt_p_le, hsqrt_Lg_ge1]
  -- Piece 1: Bridge |S_orig - S_scaled| ≤ (ε / 4) * H
  set S_orig := ∑ e ∈ Finset.Icc 1 E_g,
    (chebyshevPsiRemainder ((U : ℝ) / ((g * e : ℕ) : ℝ)) -
      chebyshevPsiRemainder ((p : ℝ) / ((g * e : ℕ) : ℝ)))
  set S_scaled := ∑ e ∈ Finset.Icc 1 E_g,
    (chebyshevPsiRemainder ((U_g : ℝ) / (e : ℝ)) -
      chebyshevPsiRemainder ((L_g : ℝ) / (e : ℝ)))
  have hbridge_abs : |S_orig - S_scaled| ≤ ∑ e ∈ Finset.Icc 1 E_g, (1 : ℝ) / (e : ℝ) := by
    dsimp only [S_orig, S_scaled]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he ↦ ?_)
    rw [Finset.mem_Icc] at he
    have he_pos : 0 < e := by omega
    have he_pos_R : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hψU : Chebyshev.psi ((U : ℝ) / ((g * e : ℕ) : ℝ)) = Chebyshev.psi ((U_g : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [U_g]
      rw [← Nat.div_div_eq_div_mul]
    have hψp : Chebyshev.psi ((p : ℝ) / ((g * e : ℕ) : ℝ)) = Chebyshev.psi ((L_g : ℝ) / (e : ℝ)) := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_div_eq_div]
      congr 1
      dsimp only [L_g]
      rw [← Nat.div_div_eq_div_mul]
    have hdiff_eq :
        (chebyshevPsiRemainder ((U : ℝ) / ((g * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / ((g * e : ℕ) : ℝ))) -
        (chebyshevPsiRemainder ((U_g : ℝ) / (e : ℝ)) -
          chebyshevPsiRemainder ((L_g : ℝ) / (e : ℝ))) =
        ((H_g : ℝ) - (H : ℝ) / (g : ℝ)) / (e : ℝ) := by
      unfold chebyshevPsiRemainder
      rw [hψU, hψp]
      have hUp_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      have hUg_R : (U_g : ℝ) = (L_g : ℝ) + (H_g : ℝ) := by exact_mod_cast hUg_eq
      have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
      push_cast
      rw [hUp_R, hUg_R]
      field_simp [he_pos_R.ne', hg_ne]
      ring
    rw [hdiff_eq, abs_div, abs_of_pos he_pos_R]
    exact div_le_div_of_nonneg_right hHg_diff he_pos_R.le
  have hharm_le : (∑ e ∈ Finset.Icc 1 E_g, (1 : ℝ) / (e : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le hEg_ge1
    have h1_upp := (abs_le.mp h1).2
    have hgamma_le2 : Real.eulerMascheroniConstant ≤ 2 := by
      have hg := abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (le_refl 1)
      have hg_low := (abs_le.mp hg).1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one,
        sub_zero] at hg_low
      linarith only [hg_low]
    have hEg_pos_R : (0 : ℝ) < (E_g : ℝ) := by exact_mod_cast (by omega : 0 < E_g)
    have hinv_le1 : 1 / (E_g : ℝ) ≤ 1 := by
      rw [one_div_le hEg_pos_R (by positivity), one_div_one]
      exact_mod_cast hEg_ge1
    have hlog_Eg_le : Real.log (E_g : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hEg_pos_R (by exact_mod_cast hEg_le_p)
    have hlog_p_le : Real.log (p : ℝ) ≤ 8 * (p : ℝ) ^ (1 / 8 : ℝ) := by
      have hp8_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hA : Real.log (p : ℝ) = 8 * Real.log ((p : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [Real.log_rpow hp_pos]; ring
      have hB := Real.log_le_sub_one_of_pos hp8_pos
      linarith only [hA, hB]
    have hp18_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have h8_le : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hA : 32 / ε ≤ (p : ℝ) ^ (3 / 8 : ℝ) := by
        linarith only [hp_38_ge, show (0 : ℝ) < 12 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (32 / ε) = 8 := by field_simp [hε.ne']; ring
      have hC' : 8 ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := by
        calc (8 : ℝ) = (ε / 4 : ℝ) * (32 / ε) := hB.symm
          _ ≤ (ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
      have hD : 8 * (p : ℝ) ^ (1 / 8 : ℝ) ≤ ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hC' hp18_pos.le
      have hE : ((ε / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) =
          (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
        norm_num
      linarith only [hD, hE]
    have h3_le : 3 ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      have hp38_le_sqrt : (p : ℝ) ^ (3 / 8 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
      have hA : 12 / ε ≤ Real.sqrt (p : ℝ) := by
        linarith only [hp_38_ge, hp38_le_sqrt, show (0 : ℝ) < 32 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (12 / ε) = 3 := by field_simp [hε.ne']; ring
      calc (3 : ℝ) = (ε / 4 : ℝ) * (12 / ε) := hB.symm
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
    have hH_mul : (ε / 4 : ℝ) * (2 * Real.sqrt (p : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity)
    linarith only [h1_upp, hgamma_le2, hinv_le1, hlog_Eg_le, hlog_p_le, h8_le, h3_le, hH_mul]
  -- Piece 2: Boundary |S_hyp - S_scaled| ≤ (ε / 4) * H
  set S_hyp := ∑ d ∈ Finset.Icc 1 D_g',
    ((Chebyshev.psi ((U_g / d : ℕ) : ℝ) -
        Chebyshev.psi ((max K₁ (L_g / d) : ℕ) : ℝ)) -
      (H_g : ℝ) / (d : ℝ))
  have hboundary_abs : |S_hyp - S_scaled| ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t119 hθ_lo hθ_hi (by omega : 1 ≤ 1)
      hLg_ge1 hLg_le_Ug hUg_le_2Lg hK1_pos hHg_lt_K1 hEg_ge1 (by norm_num : (1 : ℝ) ≤ 46)
      hHg_le_46_sqrt hK1_le_rpowLg
    have hLg_rpow_eq : (L_g : ℝ) ^ (1 / 2 - η : ℝ) = Real.sqrt (L_g : ℝ) / (L_g : ℝ) ^ η := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hLg_pos]
    have hsqrt_le : Real.sqrt (L_g : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hLg_le_p_R
    have hL210_η_le : (L210 : ℝ) ^ η ≤ (L_g : ℝ) ^ η :=
      Real.rpow_le_rpow hL210_pos.le hL210_le_Lg_R hη_pos.le
    have hLg_η_pos : 0 < (L_g : ℝ) ^ η := Real.rpow_pos_of_pos hLg_pos η
    have hC_div : (4 * 46 / (1 - θ)) / (L_g : ℝ) ^ η ≤ ε / 2 := by
      rw [div_le_iff₀ hLg_η_pos]
      have h184_le : 4 * (46 : ℝ) / (1 - θ) ≤ 200 / (1 - θ) :=
        div_le_div_of_nonneg_right (by norm_num) (by linarith only [hθ_hi])
      have h200_le : 200 / (1 - θ) ≤ (ε / 2) * (L_g : ℝ) ^ η := by
        calc 200 / (1 - θ)
            = (ε / 2) * (400 / (ε * (1 - θ))) := by
              field_simp [hε.ne', (by linarith only [hθ_hi] : (1 - θ : ℝ) ≠ 0)]
              ring
          _ ≤ (ε / 2) * (L210 : ℝ) ^ η :=
              mul_le_mul_of_nonneg_left hL210_η_ge (by positivity)
          _ ≤ (ε / 2) * (L_g : ℝ) ^ η :=
              mul_le_mul_of_nonneg_left hL210_η_le (by positivity)
      linarith only [h184_le, h200_le]
    have h2 : (4 * 46 / (1 - θ)) * (L_g : ℝ) ^ (1 / 2 - η : ℝ) ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hLg_rpow_eq, mul_div_assoc']
      calc ((4 * 46 / (1 - θ)) * Real.sqrt (L_g : ℝ)) / (L_g : ℝ) ^ η
          = ((4 * 46 / (1 - θ)) / (L_g : ℝ) ^ η) * Real.sqrt (L_g : ℝ) := by ring
        _ ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul hC_div hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h3 : (ε / 2 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 4)
      linarith only [this]
    exact h1.trans (h2.trans h3)
  -- Piece 3: |S_hyp| ≤ (1 / 4 + 11 / 80) * ε * H
  have hhyp := sum_log_Ioc_asymmetric_hyperbola_psi hLg_ge1 hLg_le_Ug hK1_pos
  set F_g := ∑ k ∈ Finset.Icc 2 K₁,
    ArithmeticFunction.vonMangoldt k *
      ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ))
  have hk_sum_eq :
      (∑ k ∈ Finset.Icc 2 K₁,
        ArithmeticFunction.vonMangoldt k * (((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ))) =
      (H_g : ℝ) * (∑ k ∈ Finset.Icc 2 K₁, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - F_g := by
    have hterm : ∀ k ∈ Finset.Icc 2 K₁,
        ArithmeticFunction.vonMangoldt k * (((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ)) =
          (H_g : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            ArithmeticFunction.vonMangoldt k *
              ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hUg_dm : (k : ℝ) * ((U_g / k : ℕ) : ℝ) + ((U_g % k : ℕ) : ℝ) = (U_g : ℝ) := by
        exact_mod_cast Nat.div_add_mod U_g k
      have hLg_dm : (k : ℝ) * ((L_g / k : ℕ) : ℝ) + ((L_g % k : ℕ) : ℝ) = (L_g : ℝ) := by
        exact_mod_cast Nat.div_add_mod L_g k
      have hUgLg : (U_g : ℝ) - (L_g : ℝ) = (H_g : ℝ) := by exact_mod_cast (by omega : U_g - L_g = H_g)
      have hdiff : ((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ) =
          (H_g : ℝ) / (k : ℝ) - ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ)) := by
        field_simp [hk_ne]
        linarith only [hUg_dm, hLg_dm, hUgLg]
      rw [hdiff]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hS_hyp_eq :
      S_hyp =
        ((∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ)) +
        (H_g : ℝ) * (Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K₁, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))) +
        F_g := by
    have hsplit_sum :
        S_hyp =
        (∑ d ∈ Finset.Icc 1 D_g',
          (Chebyshev.psi ((U_g / d : ℕ) : ℝ) - Chebyshev.psi ((max K₁ (L_g / d) : ℕ) : ℝ))) -
        (H_g : ℝ) * (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)) := by
      dsimp only [S_hyp]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith only [hsplit_sum, hhyp, hk_sum_eq]
  -- Term 3a: |(∑ log m) - H_g * log U_g| ≤ (ε / 8) * H
  have hlog_Ioc_abs :
      |(∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ)| ≤
        (ε / 8 : ℝ) * (H : ℝ) := by
    have hUg_pos : (0 : ℝ) < (U_g : ℝ) := by exact_mod_cast (by omega : 0 < U_g)
    have hsum_upp :
        (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) ≤ (H_g : ℝ) * Real.log (U_g : ℝ) := by
      have h1 : (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) ≤
          ∑ _m ∈ Finset.Ioc L_g U_g, Real.log (U_g : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact Real.log_le_log hm_pos (by exact_mod_cast hm.2)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
      exact h1
    have hsum_low :
        (H_g : ℝ) * Real.log (L_g : ℝ) ≤ (∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) := by
      have h1 : (∑ _m ∈ Finset.Ioc L_g U_g, Real.log (L_g : ℝ)) ≤
          ∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        exact Real.log_le_log hLg_pos (by exact_mod_cast hm.1.le)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at h1
      exact h1
    have hlog_diff : Real.log (U_g : ℝ) - Real.log (L_g : ℝ) ≤ (H_g : ℝ) / (L_g : ℝ) := by
      rw [← Real.log_div hUg_pos.ne' hLg_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hUg_pos hLg_pos)
      have hUg_R : (U_g : ℝ) - (L_g : ℝ) = (H_g : ℝ) := by exact_mod_cast (by omega : U_g - L_g = H_g)
      have h2 : (U_g : ℝ) / (L_g : ℝ) - 1 = (H_g : ℝ) / (L_g : ℝ) := by
        field_simp [hLg_pos.ne']
        linarith only [hUg_R]
      linarith only [h1, h2]
    have hHg_nn : (0 : ℝ) ≤ (H_g : ℝ) := Nat.cast_nonneg _
    have hprod_le : (H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ)) ≤ 2116 := by
      have hsq : (H_g : ℝ) ^ 2 ≤ 2116 * (L_g : ℝ) := by
        calc (H_g : ℝ) ^ 2 ≤ (46 * Real.sqrt (L_g : ℝ)) ^ 2 := by gcongr
          _ = 2116 * (Real.sqrt (L_g : ℝ)) ^ 2 := by ring
          _ = 2116 * (L_g : ℝ) := by rw [Real.sq_sqrt hLg_pos.le]
      calc (H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ))
          ≤ (H_g : ℝ) * ((H_g : ℝ) / (L_g : ℝ)) := mul_le_mul_of_nonneg_left hlog_diff hHg_nn
        _ = (H_g : ℝ) ^ 2 / (L_g : ℝ) := by ring
        _ ≤ (2116 * (L_g : ℝ)) / (L_g : ℝ) := div_le_div_of_nonneg_right hsq hLg_pos.le
        _ = 2116 := by field_simp [hLg_pos.ne']
    have h2116_le : (2116 : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
      have hA : 8500 / ε ≤ Real.sqrt (p : ℝ) := by linarith only [hsqrt_ge, show (0 : ℝ) < 25 by norm_num]
      have hB : 2116 ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
        calc (2116 : ℝ) ≤ 2125 := by norm_num
          _ = (ε / 4 : ℝ) * (8500 / ε) := by field_simp [hε.ne']; ring
          _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
      have hC' : (ε / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
        have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 8)
        linarith only [this]
      linarith only [hB, hC']
    have h_low_sub : (H_g : ℝ) * Real.log (L_g : ℝ) - (H_g : ℝ) * Real.log (U_g : ℝ) =
        -((H_g : ℝ) * (Real.log (U_g : ℝ) - Real.log (L_g : ℝ))) := by ring
    rw [abs_le]
    constructor
    · linarith only [hsum_low, h_low_sub, hprod_le, h2116_le]
    · linarith only [hsum_upp, mul_nonneg hε.le hH_pos.le]
  -- Term 3b: |H_g * (log U_g - ...)| ≤ (11 / 80) * ε * H
  have hlogUg_diff : |Real.log (U_g : ℝ) - (Real.log (K₁ : ℝ) + Real.log (D_g' : ℝ))| ≤ ε / 24 := by
    have hUg_pos : (0 : ℝ) < (U_g : ℝ) := by exact_mod_cast (by omega : 0 < U_g)
    have hUg_ge : (K₁ : ℝ) * (D_g' : ℝ) ≤ (U_g : ℝ) := by
      exact_mod_cast Nat.mul_div_le U_g K₁
    have hUg_lt : (U_g : ℝ) < (K₁ : ℝ) * ((D_g' : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ U_g hK1_pos
    have hlow : Real.log (K₁ : ℝ) + Real.log (D_g' : ℝ) ≤ Real.log (U_g : ℝ) := by
      rw [← Real.log_mul hK1_pos_R.ne' hDg'_pos.ne']
      exact Real.log_le_log (mul_pos hK1_pos_R hDg'_pos) hUg_ge
    have h1 : Real.log (U_g : ℝ) ≤ Real.log ((K₁ : ℝ) * ((D_g' : ℝ) + 1)) :=
      Real.log_le_log hUg_pos hUg_lt.le
    have h2 : Real.log ((K₁ : ℝ) * ((D_g' : ℝ) + 1)) =
        Real.log (K₁ : ℝ) + Real.log ((D_g' : ℝ) + 1) :=
      Real.log_mul hK1_pos_R.ne' (by positivity)
    have h3 : Real.log ((D_g' : ℝ) + 1) - Real.log (D_g' : ℝ) ≤ 1 / (D_g' : ℝ) := by
      rw [← Real.log_div (by positivity) hDg'_pos.ne']
      have hl := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (D_g' : ℝ) + 1) hDg'_pos)
      have hdiv : ((D_g' : ℝ) + 1) / (D_g' : ℝ) - 1 = 1 / (D_g' : ℝ) := by
        field_simp [hDg'_pos.ne']
        ring
      linarith only [hl, hdiv]
    have hD_g'_ge_ceil : Nat.ceil (24 / ε) + 2 ≤ D_g' :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDg'_ge_D0
    have hceil_le : (24 / ε : ℝ) ≤ (D_g' : ℝ) := by
      have h24 : (24 / ε : ℝ) ≤ (Nat.ceil (24 / ε) : ℝ) := Nat.le_ceil _
      have hDg'_cast : ((Nat.ceil (24 / ε) : ℕ) : ℝ) ≤ (D_g' : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (24 / ε) ≤ D_g')
      linarith only [h24, hDg'_cast]
    have hinv_le : 1 / (D_g' : ℝ) ≤ ε / 24 :=
      (one_div_le hDg'_pos (by positivity)).mpr (by linarith only [hceil_le, show 1 / (ε / 24) = 24 / ε by ring])
    rw [abs_le]
    constructor <;> linarith only [hlow, h1, h2, h3, hinv_le, hε]
  have hmain_abs :
      |(H_g : ℝ) * (Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K₁, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ))))| ≤
        (11 / 80 : ℝ) * ε * (H : ℝ) := by
    have hm := hMert_abs K₁ D_g' hK1_ge_D0 hDg'_ge_D0
    have hcoeff :
        |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K₁, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))| ≤ ε / 8 := by
      rw [abs_le] at hlogUg_diff hm ⊢
      constructor <;> linarith only [hlogUg_diff.1, hlogUg_diff.2, hm.1, hm.2]
    have hHg_nn : (0 : ℝ) ≤ (H_g : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hHg_nn]
    calc (H_g : ℝ) * |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K₁, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))|
        ≤ ((11 / 10 : ℝ) * (H : ℝ)) * (ε / 8) :=
          mul_le_mul hHg_le_11_10_H hcoeff (abs_nonneg _) (by positivity)
      _ = (11 / 80 : ℝ) * ε * (H : ℝ) := by ring
  -- Term 3c: |F_g| ≤ (ε / 8) * H
  have hFg_abs : |F_g| ≤ (ε / 8 : ℝ) * (H : ℝ) := by
    have heq :
        F_g =
          (∑ k ∈ Finset.Icc 2 K₁,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
          (∑ k ∈ Finset.Icc 2 K₁,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)) := by
      dsimp only [F_g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
      ring
    have hbd_U := hC U_g (by omega) K₁ hK1_le_rpowUg
    have hbd_L := hC L_g hLg_ge1 K₁ hK1_le_rpowLg
    have hUg_rpow : (U_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
      have h1 : (U_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (2 * (L_g : ℝ)) ^ (1 / 2 - δ : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hUg_le_2Lg) (by linarith only [hδ_hi])
      have h2 : (2 * (L_g : ℝ)) ^ (1 / 2 - δ : ℝ) =
          (2 : ℝ) ^ (1 / 2 - δ : ℝ) * (L_g : ℝ) ^ (1 / 2 - δ : ℝ) :=
        Real.mul_rpow (by norm_num) hLg_pos.le
      have h3 : (2 : ℝ) ^ (1 / 2 - δ : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith only [hδ_pos] : 1 / 2 - δ ≤ 1)
      have h4 : (L_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
        Real.rpow_le_rpow hLg_pos.le hLg_le_p_R (by linarith only [hδ_hi])
      calc (U_g : ℝ) ^ (1 / 2 - δ : ℝ)
          ≤ (2 : ℝ) ^ (1 / 2 - δ : ℝ) * (L_g : ℝ) ^ (1 / 2 - δ : ℝ) := by linarith only [h1, h2]
        _ ≤ 2 * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
            mul_le_mul h3 h4 (Real.rpow_nonneg hLg_pos.le _) (by norm_num)
    have hLg_rpow : (L_g : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
      Real.rpow_le_rpow hLg_pos.le hLg_le_p_R (by linarith only [hδ_hi])
    have hFg_le_3C : |F_g| ≤ 3 * C * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
      rw [heq]
      calc |(∑ k ∈ Finset.Icc 2 K₁,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
            (∑ k ∈ Finset.Icc 2 K₁,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2))|
          ≤ |∑ k ∈ Finset.Icc 2 K₁,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)| +
            |∑ k ∈ Finset.Icc 2 K₁,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)| :=
            abs_sub _ _
        _ ≤ C * (U_g : ℝ) ^ (1 / 2 - δ : ℝ) + C * (L_g : ℝ) ^ (1 / 2 - δ : ℝ) :=
            add_le_add hbd_U hbd_L
        _ ≤ C * (2 * (p : ℝ) ^ (1 / 2 - δ : ℝ)) + C * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
            gcongr
        _ = 3 * C * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by ring
    have hp_rpow_eq : (p : ℝ) ^ (1 / 2 - δ : ℝ) = Real.sqrt (p : ℝ) / (p : ℝ) ^ δ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hp_pos]
    have hp_delta_pos : 0 < (p : ℝ) ^ δ := Real.rpow_pos_of_pos hp_pos δ
    have h3C_div : 3 * C / (p : ℝ) ^ δ ≤ ε / 4 := by
      rw [div_le_iff₀ hp_delta_pos]
      calc 3 * C = (ε / 4) * (12 * C / ε) := by field_simp [hε.ne']; ring
        _ ≤ (ε / 4) * (p : ℝ) ^ δ := mul_le_mul_of_nonneg_left hp_delta_ge (by positivity)
    have hfinal1 : 3 * C * (p : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hp_rpow_eq, mul_div_assoc']
      calc (3 * C * Real.sqrt (p : ℝ)) / (p : ℝ) ^ δ
          = (3 * C / (p : ℝ) ^ δ) * Real.sqrt (p : ℝ) := by ring
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right h3C_div (Real.sqrt_nonneg _)
    have hfinal2 : (ε / 4 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 8 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 8)
      linarith only [this]
    exact hFg_le_3C.trans (hfinal1.trans hfinal2)
  have hS_hyp_abs : |S_hyp| ≤ (1 / 4 : ℝ) * ε * (H : ℝ) + (11 / 80 : ℝ) * ε * (H : ℝ) := by
    rw [hS_hyp_eq]
    have htri1 := abs_add_three
      ((∑ m ∈ Finset.Ioc L_g U_g, Real.log (m : ℝ)) - (H_g : ℝ) * Real.log (U_g : ℝ))
      ((H_g : ℝ) * (Real.log (U_g : ℝ) -
        ((∑ k ∈ Finset.Icc 2 K₁, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))))
      F_g
    linarith only [htri1, hlog_Ioc_abs, hmain_abs, hFg_abs]
  have hS_orig_tri : |S_orig| ≤ |S_orig - S_scaled| + |S_hyp - S_scaled| + |S_hyp| := by
    have h1 : S_orig = (S_orig - S_scaled) - (S_hyp - S_scaled) + S_hyp := by ring
    calc |S_orig| = |(S_orig - S_scaled) - (S_hyp - S_scaled) + S_hyp| := by conv_lhs => rw [h1]
      _ ≤ |(S_orig - S_scaled) - (S_hyp - S_scaled)| + |S_hyp| := abs_add_le _ _
      _ ≤ (|S_orig - S_scaled| + |S_hyp - S_scaled|) + |S_hyp| := by
          gcongr; exact abs_sub _ _
      _ = |S_orig - S_scaled| + |S_hyp - S_scaled| + |S_hyp| := by ring
  have hεH_nn : 0 ≤ ε * (H : ℝ) := mul_nonneg hε.le hH_pos.le
  linarith only [hS_orig_tri, hbridge_abs, hharm_le, hboundary_abs, hS_hyp_abs, hεH_nn,
    show (ε / 4 : ℝ) * (H : ℝ) + (ε / 4 : ℝ) * (H : ℝ) +
        ((1 / 4 : ℝ) * ε * (H : ℝ) + (11 / 80 : ℝ) * ε * (H : ℝ)) =
      (71 / 80 : ℝ) * (ε * (H : ℝ)) by ring]

/-- **T119.3 (General Parameterized Zero-Collar `Wheel-210` `(9 / 10) * H` Floor-Free Chebyshev Gateway `3P⁵`)**:
Eliminates 100% of multiples of `2, 3, 5, 7` (`leaving d ≥ 11, gcd(d, 210) = 1`) with zero collar loss and zero Brun–Titchmarsh. -/
theorem exists_wheel210_zeroCollar_chebyshev_gateway_of_single
    {θ δ : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    (hδ_pos : 0 < δ) (hδ_hi : δ < 1 / 2)
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (1 / 2 - δ : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 11
          (nthPrime n / Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ θ))).filter
            (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hsingle
  let K : ℕ → ℕ := fun n ↦ Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ θ)
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hL210_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hp_atTop (210 * B + 210)
    refine ⟨M, fun n hn ↦ ?_⟩
    have h1 := hM n hn
    have h2 : (nthPrime n : ℝ) ≤ 210 * ((nthPrime n / 210 : ℕ) : ℝ) + 209 := by
      have : nthPrime n ≤ 210 * (nthPrime n / 210) + 209 := by omega
      exact_mod_cast this
    linarith only [h1, h2]
  have hK_top : Filter.Tendsto K Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ)).comp hL210_atTop)
  have hD_top : Filter.Tendsto (fun n ↦ counterexampleUpper n / K n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have h_rpow_1θ : Filter.Tendsto (fun n ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith only [hθ_hi] : 0 < 1 - θ)).comp hL210_atTop
    have hev : ∀ᶠ n in Filter.atTop,
        (2 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ∧
        (B : ℝ) + 1 ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) :=
      (hL210_atTop.eventually_ge_atTop 2).and (h_rpow_1θ.eventually_ge_atTop ((B : ℝ) + 1))
    refine hev.mono fun n hn ↦ ?_
    rcases hn with ⟨hL210_2, hL210_1θ⟩
    have hL210_pos : (0 : ℝ) < ((nthPrime n / 210 : ℕ) : ℝ) := by linarith only [hL210_2]
    have hK_ge1_R : (1 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ :=
      Real.one_le_rpow (by linarith only [hL210_2]) (by linarith only [hθ_lo])
    have hK_pos : 0 < K n := Nat.floor_pos.mpr hK_ge1_R
    have hK_pos_R : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hK_pos
    have hK_le_rpow : (K n : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ :=
      Nat.floor_le (Real.rpow_nonneg hL210_pos.le _)
    have hL210_le_U : nthPrime n / 210 ≤ counterexampleUpper n := by
      have hU := counterexampleUpper_eq n
      have := Nat.div_le_self (nthPrime n) 210
      omega
    have hlt_mul : counterexampleUpper n < K n * (counterexampleUpper n / K n + 1) :=
      Nat.lt_mul_div_succ (counterexampleUpper n) hK_pos
    have hlt_R : ((nthPrime n / 210 : ℕ) : ℝ) <
        (K n : ℝ) * ((counterexampleUpper n / K n : ℕ) : ℝ) + (K n : ℝ) := by
      have h1 : ((nthPrime n / 210 : ℕ) : ℝ) ≤ (counterexampleUpper n : ℝ) := by
        exact_mod_cast hL210_le_U
      have h2 : (counterexampleUpper n : ℝ) < (K n : ℝ) * (((counterexampleUpper n / K n + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hlt_mul
      push_cast at h2
      linarith only [h1, h2]
    have hdiv_lt : ((nthPrime n / 210 : ℕ) : ℝ) / (K n : ℝ) <
        ((counterexampleUpper n / K n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hK_pos_R]
      linarith only [hlt_R]
    have h1θ_le_div : ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) ≤
        ((nthPrime n / 210 : ℕ) : ℝ) / (K n : ℝ) := by
      have h1 : ((nthPrime n / 210 : ℕ) : ℝ) / ((nthPrime n / 210 : ℕ) : ℝ) ^ θ ≤
          ((nthPrime n / 210 : ℕ) : ℝ) / (K n : ℝ) :=
        div_le_div_of_nonneg_left hL210_pos.le hK_pos_R hK_le_rpow
      have h2 : ((nthPrime n / 210 : ℕ) : ℝ) / ((nthPrime n / 210 : ℕ) : ℝ) ^ θ =
          ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) := by
        rw [show ((nthPrime n / 210 : ℕ) : ℝ) / ((nthPrime n / 210 : ℕ) : ℝ) ^ θ =
            ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 : ℝ) / ((nthPrime n / 210 : ℕ) : ℝ) ^ θ by
              rw [Real.rpow_one],
          ← Real.rpow_sub hL210_pos]
      linarith only [h1, h2]
    have hB_lt : (B : ℝ) < ((counterexampleUpper n / K n : ℕ) : ℝ) + 1 := by
      linarith only [hL210_1θ, h1θ_le_div, hdiv_lt]
    have hB_lt_nat : B < counterexampleUpper n / K n + 1 := by exact_mod_cast hB_lt
    omega
  have hK_le : ∀ᶠ n in Filter.atTop, K n ≤ nthPrime n := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hp1 : (1 : ℝ) ≤ (nthPrime n : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (two_le_nthPrime n))
    have hL210_le_p_R : ((nthPrime n / 210 : ℕ) : ℝ) ≤ (nthPrime n : ℝ) := by
      exact_mod_cast Nat.div_le_self (nthPrime n) 210
    have h1 : (K n : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ θ :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 : ((nthPrime n / 210 : ℕ) : ℝ) ^ θ ≤ (nthPrime n : ℝ) ^ θ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hL210_le_p_R (by linarith only [hθ_lo])
    have h3 : (nthPrime n : ℝ) ^ θ ≤ (nthPrime n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hθ_hi] : θ ≤ 1)
    exact_mod_cast (h1.trans (h2.trans h3))
  have hfrac : ∃ C : ℝ, ∀ n : ℕ,
      |andricaVonMangoldtFracSumUpTo n (K n)| ≤ C * (nthPrime n : ℝ) ^ (1 / 2 - δ : ℝ) := by
    refine ⟨3 * C₀ + 42, fun n ↦ ?_⟩
    set p := nthPrime n
    set U := counterexampleUpper n
    have hp2 : 2 ≤ p := two_le_nthPrime n
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hK_le_p_rpow : (K n : ℝ) ≤ (p : ℝ) ^ θ := by
      have h1 : (K n : ℝ) ≤ ((p / 210 : ℕ) : ℝ) ^ θ :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h2 : ((p / 210 : ℕ) : ℝ) ^ θ ≤ (p : ℝ) ^ θ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self p 210)
          (by linarith only [hθ_lo])
      exact h1.trans h2
    have hU_eq : U = p + andricaSpan n := by
      change counterexampleUpper n = nthPrime n + andricaSpan n
      rw [counterexampleUpper_eq]
      unfold andricaSpan
      omega
    have hp_le_U : p ≤ U := by omega
    have hU_ge1 : 1 ≤ U := by omega
    have hK_le_U_rpow : (K n : ℝ) ≤ (U : ℝ) ^ θ :=
      hK_le_p_rpow.trans (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hp_le_U)
        (by linarith only [hθ_lo]))
    have hbd_U := hC₀ U hU_ge1 (K n) hK_le_U_rpow
    have hbd_p := hC₀ p (by omega) (K n) hK_le_p_rpow
    have heq :
        andricaVonMangoldtFracSumUpTo n (K n) =
          (∑ k ∈ Finset.Icc 2 (K n),
            ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
          (∑ k ∈ Finset.Icc 2 (K n),
            ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2)) := by
      unfold andricaVonMangoldtFracSumUpTo
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
      ring
    have hU_le_3p : U ≤ 3 * p := by
      have hU_eq' : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
      have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
        Nat.floor_le (by positivity)
      have hsqrt_le : 2 * Real.sqrt (p : ℝ) + 1 ≤ 2 * (p : ℝ) := by
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ (2 * (p : ℝ) - 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hp_pos.le]
          nlinarith only [hp2R]
        nlinarith only [hsq, Real.sqrt_nonneg (p : ℝ), hp2R]
      have hU_R : (U : ℝ) = (p : ℝ) + 1 + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hU_eq'
      exact_mod_cast (by linarith only [hU_R, hfl, hsqrt_le] : (U : ℝ) ≤ 3 * (p : ℝ))
    have hU_rpow : (U : ℝ) ^ (1 / 2 - δ : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
      have h1 : (U : ℝ) ^ (1 / 2 - δ : ℝ) ≤ (3 * (p : ℝ)) ^ (1 / 2 - δ : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hU_le_3p) (by linarith only [hδ_hi])
      have h2 : (3 * (p : ℝ)) ^ (1 / 2 - δ : ℝ) =
          (3 : ℝ) ^ (1 / 2 - δ : ℝ) * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
        Real.mul_rpow (by norm_num) hp_pos.le
      have h3 : (3 : ℝ) ^ (1 / 2 - δ : ℝ) ≤ 2 := by
        have h3_1 : (3 : ℝ) ^ (1 / 2 - δ : ℝ) ≤ Real.sqrt 3 := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ_pos])
        have h3_2 : Real.sqrt 3 ≤ 2 := by
          have : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
          simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt this
        linarith only [h3_1, h3_2]
      calc (U : ℝ) ^ (1 / 2 - δ : ℝ)
          ≤ (3 : ℝ) ^ (1 / 2 - δ : ℝ) * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by linarith only [h1, h2]
        _ ≤ 2 * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hp_pos.le _)
    have h3C : |andricaVonMangoldtFracSumUpTo n (K n)| ≤ 3 * C₀ * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
      rw [heq]
      calc |(∑ k ∈ Finset.Icc 2 (K n),
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)) -
            (∑ k ∈ Finset.Icc 2 (K n),
              ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2))|
          ≤ |∑ k ∈ Finset.Icc 2 (K n),
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U : ℝ) / (k : ℝ)) - 1 / 2)| +
            |∑ k ∈ Finset.Icc 2 (K n),
              ArithmeticFunction.vonMangoldt k * (Int.fract ((p : ℝ) / (k : ℝ)) - 1 / 2)| :=
            abs_sub _ _
        _ ≤ C₀ * (U : ℝ) ^ (1 / 2 - δ : ℝ) + C₀ * (p : ℝ) ^ (1 / 2 - δ : ℝ) :=
            add_le_add hbd_U hbd_p
        _ ≤ C₀ * (2 * (p : ℝ) ^ (1 / 2 - δ : ℝ)) + C₀ * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by
            gcongr
        _ = 3 * C₀ * (p : ℝ) ^ (1 / 2 - δ : ℝ) := by ring
    exact h3C.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hp_pos.le _))
  obtain ⟨N₁, hN₁⟩ := exists_asymmetric_centered_cofactor_gateway_of_frac_littleO
    K hδ_pos hK_top hD_top hK_le hfrac
  set η : ℝ := (1 - θ) / 2
  have hη_eq : η = (1 - θ) / 2 := rfl
  have hη_pos : 0 < η := by linarith only [hθ_hi, hη_eq]
  have hp_η_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp hp_atTop
  have hL210_θhalf_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (θ - 1 / 2 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_lo] : 0 < θ - 1 / 2)).comp hL210_atTop
  have hL210_1θ_atTop : Filter.Tendsto (fun n : ℕ ↦ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_hi] : 0 < 1 - θ)).comp hL210_atTop
  have hev_bd : ∀ᶠ n in Filter.atTop,
      (420 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ∧
      (100 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (θ - 1 / 2 : ℝ) ∧
      (3 : ℝ) ≤ ((nthPrime n / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) ∧
      (240 : ℝ) / (1 - θ) ≤ (nthPrime n : ℝ) ^ η :=
    (hL210_atTop.eventually_ge_atTop 420).and
      ((hL210_θhalf_atTop.eventually_ge_atTop 100).and
        ((hL210_1θ_atTop.eventually_ge_atTop 3).and
          (hp_η_atTop.eventually_ge_atTop (240 / (1 - θ)))))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_bd
  have hev_g : ∀ᶠ n in Filter.atTop,
      ∀ g ∈ (210 : ℕ).divisors.erase 1,
        |∑ e ∈ Finset.Icc 1 ((nthPrime n / K n) / g),
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
          (1 / 640 : ℝ) * (andricaSpan n : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro g hg
    have hg_mem : g ∈ (210 : ℕ).divisors := Finset.mem_of_mem_erase hg
    have hg_lo : 1 ≤ g := Nat.pos_of_mem_divisors hg_mem
    have hg_hi : g ≤ 210 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hg_mem)
    obtain ⟨Ng, hNg⟩ := exists_scaled_interval_chebyshevPsiRemainder_abs_sum_le_of_single
      hθ_lo hθ_hi hδ_pos hδ_hi ⟨C₀, hC₀_pos, hC₀⟩ hg_lo hg_hi (by norm_num : (0 : ℝ) < 1 / 640)
    exact Filter.eventually_atTop.mpr ⟨Ng, hNg⟩
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev_g
  refine ⟨max N₁ (max N₂ N₃), fun n hn hwheel ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases hN₂ n hn₂ with ⟨hL210_420, hL210_θhalf, hL210_1θ, hp_η⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := K n
  set D₁ := p / K₁
  set f : ℕ → ℝ := fun d ↦
    chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ))
  -- Step 1: Exact zero-collar Möbius identity
  have hmob_id :
      (∑ d ∈ Finset.Icc 2 D₁, f d) +
        ∑ g ∈ (210 : ℕ).divisors.erase 1,
          (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e)) =
        ∑ d ∈ (Finset.Icc 11 D₁).filter (fun d ↦ Nat.Coprime d 210), f d := by
    have hinner : ∀ g ∈ (210 : ℕ).divisors.erase 1,
        (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e)) =
          ∑ d ∈ Finset.Icc 2 D₁, if g ∣ d then f d else 0 := by
      intro g hg
      have hg_ne1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hg)
      have hg2 : 2 ≤ g := by omega
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ ↦ g * e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro e he
        rw [Finset.mem_Icc] at he
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right g e⟩
        exact le_trans (Nat.mul_le_mul_left g he.2) (Nat.mul_div_le D₁ g)
      · intro e₁ _ e₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hg_pos heq
      · intro d hd
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd with ⟨⟨hd2, hdD⟩, hgd⟩
        refine ⟨d / g, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hdD⟩, Nat.mul_div_cancel' hgd⟩
        have hg_le_d : g ≤ d := Nat.le_of_dvd (by omega) hgd
        exact Nat.div_pos hg_le_d hg_pos
    have h1_term :
        (∑ d ∈ Finset.Icc 2 D₁, f d) =
          (ArithmeticFunction.moebius 1 : ℝ) *
            (∑ d ∈ Finset.Icc 2 D₁, if 1 ∣ d then f d else 0) := by
      rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [one_dvd, ↓reduceIte]
    have hsum_erase :
        (∑ d ∈ Finset.Icc 2 D₁, f d) +
          ∑ g ∈ (210 : ℕ).divisors.erase 1,
            (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e)) =
          ∑ g ∈ (210 : ℕ).divisors,
            (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 2 D₁, if g ∣ d then f d else 0) := by
      have h2 :
          (∑ g ∈ (210 : ℕ).divisors.erase 1,
            (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e))) =
          ∑ g ∈ (210 : ℕ).divisors.erase 1,
            (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 2 D₁, if g ∣ d then f d else 0) :=
        Finset.sum_congr rfl fun g hg ↦ by rw [hinner g hg]
      rw [h1_term, h2]
      exact Finset.add_sum_erase (210 : ℕ).divisors
        (fun g ↦ (ArithmeticFunction.moebius g : ℝ) *
          (∑ d ∈ Finset.Icc 2 D₁, if g ∣ d then f d else 0))
        (Nat.one_mem_divisors.mpr (by decide))
    rw [hsum_erase]
    have hswap :
        (∑ g ∈ (210 : ℕ).divisors,
          (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 2 D₁, if g ∣ d then f d else 0)) =
        ∑ d ∈ Finset.Icc 2 D₁,
          (∑ g ∈ ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d),
            (ArithmeticFunction.moebius g : ℝ)) * f d := by
      have h1 :
          (∑ g ∈ (210 : ℕ).divisors,
            (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 2 D₁, if g ∣ d then f d else 0)) =
          ∑ g ∈ (210 : ℕ).divisors, ∑ d ∈ Finset.Icc 2 D₁,
            (if g ∣ d then (ArithmeticFunction.moebius g : ℝ) * f d else 0) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
    rw [hswap]
    have heval :
        (∑ d ∈ Finset.Icc 2 D₁,
          (∑ g ∈ ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d),
            (ArithmeticFunction.moebius g : ℝ)) * f d) =
        ∑ d ∈ (Finset.Icc 2 D₁).filter (fun d ↦ Nat.Coprime d 210), f d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      rw [sum_moebius_divisors_210_dvd_eq (by omega)]
      split_ifs <;> ring
    rw [heval]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd2, hdD⟩, hcop⟩
      refine ⟨⟨?_, hdD⟩, hcop⟩
      by_contra hlt11
      have hd_le10 : d ≤ 10 := by omega
      interval_cases d <;> exact absurd hcop (by decide)
    · rintro ⟨⟨hd11, hdD⟩, hcop⟩
      exact ⟨⟨by omega, hdD⟩, hcop⟩
  -- Step 2: Bound the g > 1 sum by (1 / 40) * H
  have hg_sum_abs :
      |∑ g ∈ (210 : ℕ).divisors.erase 1,
        (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e))| ≤
        (1 / 40 : ℝ) * (H : ℝ) := by
    have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
    have h1 :
        |∑ g ∈ (210 : ℕ).divisors.erase 1,
          (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e))| ≤
        ∑ g ∈ (210 : ℕ).divisors.erase 1,
          |(ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 :
        (∑ g ∈ (210 : ℕ).divisors.erase 1,
          |(ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e))|) ≤
        ∑ _g ∈ (210 : ℕ).divisors.erase 1, (1 / 640 : ℝ) * (H : ℝ) := by
      refine Finset.sum_le_sum fun g hg ↦ ?_
      rw [abs_mul]
      have hμ : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
        have : |ArithmeticFunction.moebius g| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        exact_mod_cast this
      have hf := hN₃ n hn₃ g hg
      calc |(ArithmeticFunction.moebius g : ℝ)| * |∑ e ∈ Finset.Icc 1 (D₁ / g), f (g * e)|
          ≤ 1 * ((1 / 640 : ℝ) * (H : ℝ)) :=
            mul_le_mul hμ hf (abs_nonneg _) (by norm_num)
        _ = (1 / 640 : ℝ) * (H : ℝ) := one_mul _
    have hcard : ((210 : ℕ).divisors.erase 1).card = 15 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    linarith only [h1, h2, hH_nn]
  have hIcc2_D1_le : (∑ d ∈ Finset.Icc 2 D₁, f d) ≤ (37 / 40 : ℝ) * (H : ℝ) := by
    have hlow := (abs_le.mp hg_sum_abs).1
    linarith only [hmob_id, hwheel, hlow]
  -- Step 3: Bridge Icc 2 (U / K₁) vs Icc 2 D₁
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hL210_ge420 : 420 ≤ p / 210 := by exact_mod_cast hL210_420
  have hL210_pos : (0 : ℝ) < ((p / 210 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p / 210)
  have hp_ge_420_nat : 420 ≤ p := by
    have := Nat.mul_div_le p 210
    omega
  have hp_ge_420 : (420 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge_420_nat
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hsqrt_ge20 : 20 ≤ Real.sqrt (p : ℝ) := by
      have : (20 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp_ge_420]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)] using Real.sqrt_le_sqrt this
    linarith only [hH_bounds.2, hsqrt_ge20]
  have hK1_pos : 0 < K₁ := by
    have hge1 : (1 : ℝ) ≤ ((p / 210 : ℕ) : ℝ) ^ θ :=
      Real.one_le_rpow (by linarith only [hL210_420]) (by linarith only [hθ_lo])
    exact Nat.floor_pos.mpr hge1
  have hK1_le_rpow210 : (K₁ : ℝ) ≤ ((p / 210 : ℕ) : ℝ) ^ θ :=
    Nat.floor_le (Real.rpow_nonneg hL210_pos.le _)
  have hK1_le_rpowp : (K₁ : ℝ) ≤ (p : ℝ) ^ θ :=
    hK1_le_rpow210.trans (Real.rpow_le_rpow hL210_pos.le (by exact_mod_cast Nat.div_le_self p 210)
      (by linarith only [hθ_lo]))
  have hH_lt_K1 : H < K₁ := by
    have hp_le_211 : (p : ℝ) ≤ 211 * ((p / 210 : ℕ) : ℝ) := by
      have : p ≤ 210 * (p / 210) + 209 := by omega
      exact_mod_cast (by omega : p ≤ 211 * (p / 210))
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 15 * Real.sqrt ((p / 210 : ℕ) : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (211 * ((p / 210 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hp_le_211
      have h2 : Real.sqrt (211 * ((p / 210 : ℕ) : ℝ)) = Real.sqrt 211 * Real.sqrt ((p / 210 : ℕ) : ℝ) :=
        Real.sqrt_mul (by norm_num) _
      have h3 : Real.sqrt 211 ≤ 15 := by
        have : (211 : ℝ) ≤ (15 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)] using Real.sqrt_le_sqrt this
      nlinarith only [h1, h2, h3, Real.sqrt_nonneg ((p / 210 : ℕ) : ℝ)]
    have hL210_sqrt_ge20 : 20 ≤ Real.sqrt ((p / 210 : ℕ) : ℝ) := by
      have : (20 : ℝ) ^ 2 ≤ ((p / 210 : ℕ) : ℝ) := by linarith only [hL210_420]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)] using Real.sqrt_le_sqrt this
    have hL210_θ_eq : ((p / 210 : ℕ) : ℝ) ^ θ =
        ((p / 210 : ℕ) : ℝ) ^ (θ - 1 / 2 : ℝ) * Real.sqrt ((p / 210 : ℕ) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL210_pos]
      congr 1
      ring
    have h100_sqrt : 100 * Real.sqrt ((p / 210 : ℕ) : ℝ) ≤ ((p / 210 : ℕ) : ℝ) ^ θ := by
      rw [hL210_θ_eq]
      exact mul_le_mul_of_nonneg_right hL210_θhalf (Real.sqrt_nonneg _)
    have hfl := Nat.lt_floor_add_one (((p / 210 : ℕ) : ℝ) ^ θ)
    have hR : (H : ℝ) < (K₁ : ℝ) := by
      linarith only [hH_le_3sqrt, hsqrt_p_le, hL210_sqrt_ge20, h100_sqrt, hfl]
    exact Nat.cast_lt.mp hR
  have hK1_le_p : K₁ ≤ p := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have : (p : ℝ) ^ θ ≤ (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hθ_hi] : θ ≤ 1)
    exact_mod_cast hK1_le_rpowp.trans this
  have hU_le_2p : U ≤ 2 * p := by
    have hH_le_p : H ≤ p := le_trans hH_lt_K1.le hK1_le_p
    omega
  have h2_le_D1 : 2 ≤ D₁ := by
    have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
    have h1 : ((p / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) ≤ ((p / 210 : ℕ) : ℝ) / (K₁ : ℝ) := by
      have ha : ((p / 210 : ℕ) : ℝ) / ((p / 210 : ℕ) : ℝ) ^ θ ≤ ((p / 210 : ℕ) : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hL210_pos.le hK1_pos_R hK1_le_rpow210
      have hb : ((p / 210 : ℕ) : ℝ) / ((p / 210 : ℕ) : ℝ) ^ θ = ((p / 210 : ℕ) : ℝ) ^ (1 - θ : ℝ) := by
        rw [show ((p / 210 : ℕ) : ℝ) / ((p / 210 : ℕ) : ℝ) ^ θ =
            ((p / 210 : ℕ) : ℝ) ^ (1 : ℝ) / ((p / 210 : ℕ) : ℝ) ^ θ by rw [Real.rpow_one],
          ← Real.rpow_sub hL210_pos]
      linarith only [ha, hb]
    have h3 : (3 : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) := by
      have h2 : (3 : ℝ) ≤ ((p / 210 : ℕ) : ℝ) / (K₁ : ℝ) := by linarith only [hL210_1θ, h1]
      have h3' : (3 : ℝ) * (K₁ : ℝ) ≤ ((p / 210 : ℕ) : ℝ) := (le_div_iff₀ hK1_pos_R).mp h2
      have h4 : ((p / 210 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.div_le_self p 210
      linarith only [h3', h4]
    have h3_nat : 3 * K₁ ≤ p := by exact_mod_cast h3
    have h3_le : 3 ≤ D₁ := (Nat.le_div_iff_mul_le hK1_pos).mpr (by linarith only [h3_nat])
    omega
  have hbd_cof := abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t119 hθ_lo hθ_hi (by decide : 1 ≤ 2)
    (by omega : 1 ≤ p) hp_le_U hU_le_2p hK1_pos
    (by rw [show U - p = H from by omega]; exact hH_lt_K1) h2_le_D1
    (by norm_num : (1 : ℝ) ≤ 3)
    (by rw [show U - p = H from by omega]; exact hH_le_3sqrt) hK1_le_rpowp
  have h12_le : (4 * 3 / (1 - θ)) * (p : ℝ) ^ (1 / 2 - η : ℝ) ≤ (1 / 40 : ℝ) * (H : ℝ) := by
    have hp_rpow_eq : (p : ℝ) ^ (1 / 2 - η : ℝ) = Real.sqrt (p : ℝ) / (p : ℝ) ^ η := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hp_pos]
    have hp_η_pos : 0 < (p : ℝ) ^ η := Real.rpow_pos_of_pos hp_pos η
    have hdiv : (4 * 3 / (1 - θ)) / (p : ℝ) ^ η ≤ 1 / 20 := by
      rw [div_le_iff₀ hp_η_pos]
      calc (4 * (3 : ℝ) / (1 - θ)) = (1 / 20 : ℝ) * (240 / (1 - θ)) := by
            field_simp [(by linarith only [hθ_hi] : (1 - θ : ℝ) ≠ 0)]; ring
        _ ≤ (1 / 20 : ℝ) * (p : ℝ) ^ η := mul_le_mul_of_nonneg_left hp_η (by norm_num)
    have h1 : (4 * 3 / (1 - θ)) * (p : ℝ) ^ (1 / 2 - η : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hp_rpow_eq, mul_div_assoc']
      calc ((4 * 3 / (1 - θ)) * Real.sqrt (p : ℝ)) / (p : ℝ) ^ η
          = ((4 * 3 / (1 - θ)) / (p : ℝ) ^ η) * Real.sqrt (p : ℝ) := by ring
        _ ≤ (1 / 20 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    have h2 : (1 / 20 : ℝ) * Real.sqrt (p : ℝ) ≤ (1 / 40 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by norm_num : (0 : ℝ) ≤ 1 / 40)
      linarith only [this]
    exact h1.trans h2
  have hcof_le :
      (∑ d ∈ Finset.Icc 2 (U / K n),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (K n) (p / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (H : ℝ) := by
    have hupp := (abs_le.mp hbd_cof).2
    have hU_sub : U - p = H := by omega
    rw [hU_sub] at hupp
    linarith only [hupp, h12_le, hIcc2_D1_le]
  exact hN₁ n hn₁ hcof_le

/-- **T119.4 (Unconditional `θ = 6 / 11` Zero-Collar `Wheel-210` `(9 / 10) * H` Floor-Free Chebyshev Gateway — Zero-Hypothesis Form)**:
Immediate unconditional specialization at `θ = 6 / 11` via `SixEleventhsCofactorGateway` (`T117.4`). -/
theorem exists_unconditional_wheel210_six_elevenths_zeroCollar_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 11
          (nthPrime n / Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ (6 / 11 : ℝ)))).filter
            (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  have hsingle :
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (6 / 11 : ℝ) →
          |∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
            C * (X : ℝ) ^ (1 / 2 - (1 / 1848 : ℝ) : ℝ) := by
    have hexp : (1 / 2 - (1 / 1848 : ℝ) : ℝ) = 923 / 1848 := by norm_num
    rw [hexp]
    exact exists_abs_sum_vonMangoldt_fract_six_elevenths
  exact exists_wheel210_zeroCollar_chebyshev_gateway_of_single
    (θ := 6 / 11) (δ := 1 / 1848) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsingle

/-- **T119.5 (Unconditional `θ = 9 / 16` Zero-Collar `Wheel-210` `(9 / 10) * H` Floor-Free Chebyshev Gateway `3P⁵` — Zero-Hypothesis Form)**:
Combines `T119.3` with `NineSixteenthsCofactorGateway` (`T118.2`) to eliminate 100% of multiples of `2, 3, 5, 7`
down to `D₁ = p_n / ⌊(p_n / 210)^{9/16}⌋ ≈ p_n^{7/16}` with zero collar and `(9 / 10) * H` threshold. -/
theorem exists_unconditional_wheel210_nine_sixteenths_zeroCollar_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 11
          (nthPrime n / Nat.floor (((nthPrime n / 210 : ℕ) : ℝ) ^ (9 / 16 : ℝ)))).filter
            (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  have hsingle :
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (9 / 16 : ℝ) →
          |∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
            C * (X : ℝ) ^ (1 / 2 - (3 / 2000 : ℝ) : ℝ) := by
    have hexp : (1 / 2 - (3 / 2000 : ℝ) : ℝ) = 997 / 2000 := by norm_num
    rw [hexp]
    exact exists_abs_sum_vonMangoldt_fract_nine_sixteenths
  exact exists_wheel210_zeroCollar_chebyshev_gateway_of_single
    (θ := 9 / 16) (δ := 3 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsingle

end Andrica
