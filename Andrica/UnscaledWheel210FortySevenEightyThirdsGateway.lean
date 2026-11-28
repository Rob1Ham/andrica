import Andrica.UnscaledZeroLossOctaveTaperGateway
import Andrica.SixtyFourHundredThirteenthsCofactorGateway

/-!
# Task `T163` — Zero-Collar `(19 / 20) * H` Odd-Divisor Gateway & Unscaled `K₁ = ⌊p_n^{47/83}⌋` `Wheel-210` Gateways

Isolated Neon proof task (`Andrica/Tasks/T163_UnscaledWheel210FortySevenEightyThirdsGateway.lean`).
Read `Andrica/UnscaledWheel210NineSixteenthsGateway.lean` (`T124`, lines `15–260` and `889–1337`) and
`Andrica/UnscaledZeroLossOctaveTaperGateway.lean` (`T129`, lines `214–260` and `870–1339`) first!

Gate-0 verified with **`0` violations** in `research/scratch/wave35_gate0_t162_t166.py`:
1. `rpow_forty_seven_eighty_thirds_le_div_sixty_four_hundred_thirteenths`:
   Algebraic exponent-slack bridge `(p : ℝ) ^ (47 / 83 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (64 / 113 : ℝ)` across all
   `1 ≤ g ≤ 210` using `64 / 113 - 47 / 83 = 1 / 9379 > 0` (`15` lines, mirroring `T124.1`).
2. `exists_unscaled_oddDivisor_nine_sixteenths_zeroCollar_gateway`:
   **Unconditional Zero-Hypothesis Zero-Collar Odd-Divisor `(19 / 20) * H = 0.95 H` Floor-Free Chebyshev Gateway**:
   Upgrades `T115`'s `(13 / 20) * H = 0.65 H` odd-divisor gateway to `(9 / 10 - ε)` / **`(7 / 8) * H`** (and even
   **`(19 / 20) * H` via `d = 1` + `g = 2` zero-collar split!**):
   Wait: check the exact budget! Under `¬AndricaAt n`, `f 1 = Δψ(U_n) - Δψ(p_n) = -H + o(H)`, while for `g = 1`
   and `g = 2`, BOTH `|∑_{e=1}^{D₁} f e| ≤ ε * H` AND `|∑_{e=1}^{D₁ / 2} f (2 * e)| ≤ ε * H` hold unconditionally
   at `D₁ = p_n / ⌊p_n^{9/16}⌋` (`using T123.2` `exists_abs_sum_vonMangoldt_fract_thirteen_twenty_thirds` inside
   `T124`'s `exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le` at `g = 1` and `g = 2`!)!
   Subtracting `g = 2` from `g = 1` gives `(∑_{e=1}^{D₁} f e) - (∑_{e=1}^{D₁/2} f (2e)) = f 1 + ∑_{d ∈ (Icc 3 D₁).filter Odd} f d`,
   so `|(∑_{d ∈ (Icc 3 D₁).filter Odd} f d) + f 1| ≤ 2 * ε * H`, forcing `∑_{d ∈ (Icc 3 D₁).filter Odd} f d > (19 / 20) * H`
   under `¬AndricaAt n` (`0` collar, `0` Brun–Titchmarsh, `100%` of `H` preserved)!
3. `exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroCollar_gateway_of_sixty_four`:
   Upgrades `T124.2` from `K₁ = ⌊p_n^{9/16}⌋` (`D₁ ≈ p_n^{0.4375}`) to **`K₁ = ⌊p_n^{47/83}⌋` (`D₁ ≈ p_n^{36/83} ≈ p_n^{0.43373}`)**
   given the `64 / 113` single-endpoint sawtooth bound `hsingle` (`use T123.3a` or `47/83 < 64/113` cofactor gateway for `g = 1`).
4. `exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroLoss_octaveTapered_gateway_of_sixty_four`:
   Upgrades `Gateway 3P⁷` (`T129.2`) to **`D₁ = p_n / ⌊p_n^{47/83}⌋`** (`(19 / 20) * H` zero-loss Cesàro octave taper!).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T163.1 (Algebraic Exponent-Slack Bridge `p^{47/83} ≤ (p / g)^{64/113}` Across All `1 ≤ g ≤ 210`)**:
Because `64 / 113 - 47 / 83 = 1 / 9379 > 0`, once `210 * 211 ≤ p` and `211^{64/113} ≤ p^{1/9379}`,
`(p : ℝ) ^ (47 / 83 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (64 / 113 : ℝ)` holds for every `1 ≤ g ≤ 210`. -/
theorem rpow_forty_seven_eighty_thirds_le_div_sixty_four_hundred_thirteenths {p g : ℕ}
    (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210) (hp_nat : 210 * 211 ≤ p)
    (hp_rpow : (211 : ℝ) ^ (64 / 113 : ℝ) ≤ (p : ℝ) ^ (1 / 9379 : ℝ)) :
    (p : ℝ) ^ (47 / 83 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (64 / 113 : ℝ) := by
  have hg_pos : 0 < g := by omega
  have h211_le : 211 ≤ p / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by nlinarith only [hp_nat, hg_hi])
  have hp_lt : p < g * (p / g + 1) := Nat.lt_mul_div_succ p hg_pos
  have hp_le_mul : p ≤ 211 * (p / g) := by nlinarith only [hp_lt, hg_hi, h211_le]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_le_R : (p : ℝ) ≤ 211 * ((p / g : ℕ) : ℝ) := by exact_mod_cast hp_le_mul
  have h1 : (p : ℝ) ^ (64 / 113 : ℝ) ≤ (211 : ℝ) ^ (64 / 113 : ℝ) * ((p / g : ℕ) : ℝ) ^ (64 / 113 : ℝ) := by
    calc (p : ℝ) ^ (64 / 113 : ℝ)
        ≤ (211 * ((p / g : ℕ) : ℝ)) ^ (64 / 113 : ℝ) :=
          Real.rpow_le_rpow hp_pos.le hp_le_R (by norm_num)
      _ = (211 : ℝ) ^ (64 / 113 : ℝ) * ((p / g : ℕ) : ℝ) ^ (64 / 113 : ℝ) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have h2 : (p : ℝ) ^ (64 / 113 : ℝ) = (p : ℝ) ^ (1 / 9379 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ) := by
    rw [← Real.rpow_add hp_pos]
    congr 1
    norm_num
  have h3 : (211 : ℝ) ^ (64 / 113 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ) ≤
      (p : ℝ) ^ (1 / 9379 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ) :=
    mul_le_mul_of_nonneg_right hp_rpow (Real.rpow_nonneg hp_pos.le _)
  have h211_pos : (0 : ℝ) < (211 : ℝ) ^ (64 / 113 : ℝ) := by positivity
  exact le_of_mul_le_mul_left (by linarith only [h1, h2, h3]) h211_pos

private lemma psi_Ioc_sub_t163 {a b : ℕ} (hab : a ≤ b) :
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

private lemma abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t163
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
  have _ := ha1
  have _ := ha_le_LK
  set H := U - L
  set η : ℝ := (1 - θ) / 2
  have hη_eq : η = (1 - θ) / 2 := rfl
  have hη_pos : 0 < η := by linarith only [hθ_hi, hη_eq]
  have hη_lt : η < 1 / 4 := by linarith only [hθ_lo, hη_eq]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1_le : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hL_div_le_U_div : L / K ≤ U / K := Nat.div_le_div_right hLU
  have hU_div_le : U / K ≤ L / K + 1 := by
    have hL_lt : L < K * (L / K + 1) := Nat.lt_mul_div_succ L hK_pos
    have hU_lt : U < (L / K + 2) * K := by
      have hULK : U < L + K := by omega
      nlinarith only [hL_lt, hULK]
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
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith only [hdK])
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
    have hdstar_pos : 0 < dstar := Nat.succ_pos (L / K)
    have hK_le_Ud : K ≤ U / dstar := by
      have h1 : dstar * K ≤ U := by
        rw [← hsucc]
        exact Nat.div_mul_le_self U K
      exact (Nat.le_div_iff_mul_le hdstar_pos).mpr (by linarith only [h1])
    have hL_le_Ud : L / dstar ≤ U / dstar := Nat.div_le_div_right hLU
    have hM_le_Ud : M ≤ U / dstar := max_le hK_le_Ud hL_le_Ud
    have hK_le_M : K ≤ M := le_max_left K (L / dstar)
    have hpsi_eq : Chebyshev.psi ((U / dstar : ℕ) : ℝ) - Chebyshev.psi (M : ℝ) =
        ∑ k ∈ Finset.Ioc M (U / dstar), ArithmeticFunction.vonMangoldt k :=
      (psi_Ioc_sub_t163 hM_le_Ud).symm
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
      have h1 : (L : ℝ) / (K : ℝ) < (dstar : ℝ) :=
        (div_lt_iff₀ hK_pos_R).mpr (by linarith only [hL_lt_Kd_R])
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

private lemma exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K_general
    {α θ β : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α < 1)
    (hθ_lo : 1 / 2 < θ) (hθ_hi : θ < 1)
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    (hα_lt_θ : α < θ)
    (hrpow_slack : ∀ {p g : ℕ}, 1 ≤ g → g ≤ 210 → 210 * 211 ≤ p →
      (211 : ℝ) ^ θ ≤ (p : ℝ) ^ (θ - α) →
      (p : ℝ) ^ α ≤ ((p / g : ℕ) : ℝ) ^ θ)
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ θ →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ β)
    {g : ℕ} (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ K : ℕ,
      (1 / 3 : ℝ) * ((nthPrime n : ℝ) ^ α) ≤ (K : ℝ) →
      (K : ℝ) ≤ ((nthPrime n : ℝ) ^ α) →
      |∑ e ∈ Finset.Icc 1 ((nthPrime n / K) / g),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
        ε * (andricaSpan n : ℝ) := by
  obtain ⟨C, _hC_pos, hC⟩ := hsingle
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
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_slack_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (θ - α))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_lt_θ])).comp hp_atTop
  have hp_α_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ α)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_lo])).comp hp_atTop
  have hp_1mα_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 - α))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_hi])).comp hp_atTop
  have hp_αmhalf_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (α - 1 / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hα_lo])).comp hp_atTop
  have hp_θ_half_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ ((1 - θ) / 2))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hθ_hi])).comp hp_atTop
  have hp_3_8_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 8 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hp_atTop
  have hp_err_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 2 - β))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith only [hβ_lt])).comp hp_atTop
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (nthPrime n : ℝ))
      Filter.atTop Filter.atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      ((210 * 211 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (211 : ℝ) ^ θ ≤ (nthPrime n : ℝ) ^ (θ - α) ∧
      3 * (D₀ : ℝ) ≤ (nthPrime n : ℝ) ^ α ∧
      211 * ((D₀ : ℝ) + 1) ≤ (nthPrime n : ℝ) ^ (1 - α)) ∧
      ((100 : ℝ) ≤ (nthPrime n : ℝ) ^ (α - 1 / 2) ∧
      (400 : ℝ) / (ε * (1 - θ)) * (211 : ℝ) ≤ (nthPrime n : ℝ) ^ ((1 - θ) / 2) ∧
      32 / ε + 12 / ε ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) ∧
      12 * C / ε ≤ (nthPrime n : ℝ) ^ (1 / 2 - β) ∧
      8500 / ε + 25 ≤ Real.sqrt (nthPrime n : ℝ)) :=
    ((hp_atTop.eventually_ge_atTop (210 * 211)).and
      ((hp_slack_atTop.eventually_ge_atTop ((211 : ℝ) ^ θ)).and
        ((hp_α_atTop.eventually_ge_atTop (3 * (D₀ : ℝ))).and
          (hp_1mα_atTop.eventually_ge_atTop (211 * ((D₀ : ℝ) + 1)))))).and
      ((hp_αmhalf_atTop.eventually_ge_atTop 100).and
        ((hp_θ_half_atTop.eventually_ge_atTop ((400 : ℝ) / (ε * (1 - θ)) * 211)).and
          ((hp_3_8_atTop.eventually_ge_atTop (32 / ε + 12 / ε)).and
            ((hp_err_atTop.eventually_ge_atTop (12 * C / ε)).and
              (hsqrt_atTop.eventually_ge_atTop (8500 / ε + 25))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn K hK_lo hK_hi ↦ ?_⟩
  rcases hN₀ n hn with ⟨⟨hp_210_211, hp_slack, hp_α, hp_1mα⟩,
    ⟨hp_αmhalf, hp_θ_half, hp_3_8, hp_err, hsqrt_ge⟩⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set D := p / K
  set L_g := p / g
  set U_g := U / g
  set H_g := U_g - L_g
  set E_g := L_g / K
  set D_g' := U_g / K
  have hEg_eq : D / g = E_g := by
    dsimp only [D, E_g, L_g]
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hEg_eq]
  have hp_nat_210_211 : 210 * 211 ≤ p := by exact_mod_cast hp_210_211
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hg_pos : 0 < g := by omega
  have hLg_ge_211 : 211 ≤ L_g :=
    (Nat.le_div_iff_mul_le hg_pos).mpr (by nlinarith only [hp_nat_210_211, hg_hi])
  have hLg_ge1 : 1 ≤ L_g := by omega
  have hLg_pos : (0 : ℝ) < (L_g : ℝ) := by exact_mod_cast (by omega : 0 < L_g)
  have hLg_le_p : L_g ≤ p := Nat.div_le_self p g
  have hLg_le_p_R : (L_g : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLg_le_p
  have hp_le_211_Lg_nat : p ≤ 211 * L_g := by
    have hp_lt : p < g * (L_g + 1) := Nat.lt_mul_div_succ p hg_pos
    nlinarith only [hp_lt, hg_hi, hLg_ge_211]
  have hp_le_211_Lg : (p : ℝ) ≤ 211 * (L_g : ℝ) := by exact_mod_cast hp_le_211_Lg_nat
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
    have hg_pos_R : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hp_div : g * L_g ≤ p ∧ p < g * L_g + g :=
      ⟨Nat.mul_div_le p g, Nat.lt_mul_div_succ p hg_pos⟩
    have hU_div : g * U_g ≤ U ∧ U < g * U_g + g :=
      ⟨Nat.mul_div_le U g, Nat.lt_mul_div_succ U hg_pos⟩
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
        (div_le_iff₀ hg_pos_R).mpr (by linarith only [hR1])
      linarith only [hdiv]
    · rw [sub_le_iff_le_add]
      have hdiv1 : (H_g : ℝ) ≤ ((H : ℝ) + (g : ℝ)) / (g : ℝ) :=
        (le_div_iff₀ hg_pos_R).mpr (by linarith only [hR2])
      have hdiv2 : ((H : ℝ) + (g : ℝ)) / (g : ℝ) = (H : ℝ) / (g : ℝ) + 1 := by
        field_simp [hg_pos_R.ne']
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
  have hK_ge_D0 : D₀ ≤ K := by
    have hR : (D₀ : ℝ) ≤ (K : ℝ) := by linarith only [hp_α, hK_lo]
    exact Nat.cast_le.mp hR
  have hK_pos : 0 < K := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_le_rpowLg : (K : ℝ) ≤ (L_g : ℝ) ^ θ :=
    hK_hi.trans (hrpow_slack hg_lo hg_hi hp_nat_210_211 hp_slack)
  have hK_le_rpowUg : (K : ℝ) ≤ (U_g : ℝ) ^ θ :=
    hK_le_rpowLg.trans (Real.rpow_le_rpow hLg_pos.le (by exact_mod_cast hLg_le_Ug) (by linarith only [hθ_lo]))
  have hEg_ge_D0 : D₀ ≤ E_g := by
    have h1 : ((p : ℝ) / 211) / (K : ℝ) ≤ (L_g : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hp_le_211_Lg]) hK_pos_R.le
    have h2 : (p : ℝ) ^ (1 - α) / 211 ≤ ((p : ℝ) / 211) / (K : ℝ) := by
      have ha : (p : ℝ) / (p : ℝ) ^ α ≤ (p : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK_pos_R hK_hi
      have hb : (p : ℝ) / (p : ℝ) ^ α = (p : ℝ) ^ (1 - α) := by
        rw [show (p : ℝ) / (p : ℝ) ^ α =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ α by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
      have hc : (p : ℝ) ^ (1 - α) / 211 ≤ ((p : ℝ) / (K : ℝ)) / 211 :=
        div_le_div_of_nonneg_right (by linarith only [ha, hb]) (by norm_num)
      linarith only [hc, show ((p : ℝ) / 211) / (K : ℝ) = ((p : ℝ) / (K : ℝ)) / 211 by ring]
    have h3 : (D₀ : ℝ) + 1 ≤ (L_g : ℝ) / (K : ℝ) := by linarith only [hp_1mα, h1, h2]
    have hLg_lt : L_g < K * (E_g + 1) := Nat.lt_mul_div_succ L_g hK_pos
    have hLg_lt_R : (L_g : ℝ) < (K : ℝ) * ((E_g : ℝ) + 1) := by exact_mod_cast hLg_lt
    have h4 : (L_g : ℝ) / (K : ℝ) < (E_g : ℝ) + 1 :=
      (div_lt_iff₀ hK_pos_R).mpr (by linarith only [hLg_lt_R])
    have hR : (D₀ : ℝ) < (E_g : ℝ) := by linarith only [h3, h4]
    exact (Nat.cast_lt.mp hR).le
  have hEg_ge1 : 1 ≤ E_g := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK_le_Lg : K ≤ L_g := by
    have hmul : K * 1 ≤ K * E_g := Nat.mul_le_mul_left K hEg_ge1
    rw [mul_one] at hmul
    exact hmul.trans (Nat.mul_div_le L_g K)
  have hEg_le_p : E_g ≤ p := le_trans (Nat.div_le_self L_g K) hLg_le_p
  have hDg'_ge_D0 : D₀ ≤ D_g' := le_trans hEg_ge_D0 (Nat.div_le_div_right hLg_le_Ug)
  have hDg'_pos : (0 : ℝ) < (D_g' : ℝ) := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < D_g')
  have hHg_lt_K : H_g < K := by
    have hp_α_eq : (p : ℝ) ^ α = (p : ℝ) ^ (α - 1 / 2) * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
      congr 1
      ring
    have h100_sqrt : 100 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ α := by
      rw [hp_α_eq]
      exact mul_le_mul_of_nonneg_right hp_αmhalf (Real.sqrt_nonneg _)
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hR : (H_g : ℝ) < (K : ℝ) := by
      linarith only [hHg_R, h25_sqrt, h100_sqrt, hK_lo]
    exact Nat.cast_lt.mp hR
  have hUg_le_2Lg : U_g ≤ 2 * L_g := by omega
  have hHg_le_46_sqrt : (H_g : ℝ) ≤ 46 * Real.sqrt (L_g : ℝ) := by
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 15 * Real.sqrt (L_g : ℝ) := by
      have h1 : Real.sqrt (p : ℝ) ≤ Real.sqrt (211 * (L_g : ℝ)) := Real.sqrt_le_sqrt hp_le_211_Lg
      have h2 : Real.sqrt (211 * (L_g : ℝ)) = Real.sqrt 211 * Real.sqrt (L_g : ℝ) :=
        Real.sqrt_mul (by norm_num) (L_g : ℝ)
      have h3 : Real.sqrt 211 ≤ 15 := by
        have : (211 : ℝ) ≤ (15 : ℝ) ^ 2 := by norm_num
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)] using Real.sqrt_le_sqrt this
      nlinarith only [h1, h2, h3, Real.sqrt_nonneg (L_g : ℝ)]
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hsqrt_Lg_ge1 : 1 ≤ Real.sqrt (L_g : ℝ) := by
      have : (1 : ℝ) ^ 2 ≤ (L_g : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_g)
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] using Real.sqrt_le_sqrt this
    linarith only [hHg_R, hsqrt_p_le, hsqrt_Lg_ge1]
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
        linarith only [hp_3_8, show (0 : ℝ) < 12 / ε by positivity]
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
        linarith only [hp_3_8, hp38_le_sqrt, show (0 : ℝ) < 32 / ε by positivity]
      have hB : (ε / 4 : ℝ) * (12 / ε) = 3 := by field_simp [hε.ne']; ring
      calc (3 : ℝ) = (ε / 4 : ℝ) * (12 / ε) := hB.symm
        _ ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left hA (by positivity)
    have hH_mul : (ε / 4 : ℝ) * (2 * Real.sqrt (p : ℝ)) ≤ (ε / 4 : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity)
    linarith only [h1_upp, hgamma_le2, hinv_le1, hlog_Eg_le, hlog_p_le, h8_le, h3_le, hH_mul]
  set S_hyp := ∑ d ∈ Finset.Icc 1 D_g',
    ((Chebyshev.psi ((U_g / d : ℕ) : ℝ) -
        Chebyshev.psi ((max K (L_g / d) : ℕ) : ℝ)) -
      (H_g : ℝ) / (d : ℝ))
  have hboundary_abs : |S_hyp - S_scaled| ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t163
      hθ_lo hθ_hi (by omega : 1 ≤ 1)
      hLg_ge1 hLg_le_Ug hUg_le_2Lg hK_pos hHg_lt_K hEg_ge1 (by norm_num : (1 : ℝ) ≤ 46)
      hHg_le_46_sqrt hK_le_rpowLg
    have hLg_rpow_eq : (L_g : ℝ) ^ (1 / 2 - (1 - θ) / 2 : ℝ) =
        Real.sqrt (L_g : ℝ) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hLg_pos]
    have hsqrt_le : Real.sqrt (L_g : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hLg_le_p_R
    have hp_div_le : (p : ℝ) / 211 ≤ (L_g : ℝ) := by linarith only [hp_le_211_Lg]
    have hLg_η_ge : ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) ≤ (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_div_le (by linarith only [hθ_hi])
    have hp_η_div_eq : ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) =
        (p : ℝ) ^ ((1 - θ) / 2 : ℝ) / (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) :=
      Real.div_rpow hp_pos.le (by norm_num) _
    have h211_η_le : (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤ 211 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 211)
        (by linarith only [hθ_lo, hθ_hi] : (1 - θ) / 2 ≤ 1)
    have h211_η_pos : (0 : ℝ) < (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) := by positivity
    have hLg_η_pos : 0 < (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) := Real.rpow_pos_of_pos hLg_pos _
    have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_hi]
    have hC_div : (4 * 46 / (1 - θ)) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hLg_η_pos]
      have h184_le : 4 * (46 : ℝ) / (1 - θ) ≤ 200 / (1 - θ) :=
        div_le_div_of_nonneg_right (by norm_num) h1mθ_pos.le
      have h200_le : 200 / (1 - θ) ≤ (ε / 2) * (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) := by
        have ha : (400 / (ε * (1 - θ))) * (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤ (p : ℝ) ^ ((1 - θ) / 2 : ℝ) := by
          have hb : (400 / (ε * (1 - θ))) * (211 : ℝ) ^ ((1 - θ) / 2 : ℝ) ≤
              (400 / (ε * (1 - θ))) * 211 :=
            mul_le_mul_of_nonneg_left h211_η_le (by positivity)
          exact hb.trans hp_θ_half
        have hc : 400 / (ε * (1 - θ)) ≤ ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) := by
          rw [hp_η_div_eq, le_div_iff₀ h211_η_pos]
          exact ha
        calc 200 / (1 - θ)
            = (ε / 2) * (400 / (ε * (1 - θ))) := by
              field_simp [hε.ne', h1mθ_pos.ne']
              ring
          _ ≤ (ε / 2) * ((p : ℝ) / 211) ^ ((1 - θ) / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ ≤ (ε / 2) * (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hLg_η_ge (by positivity)
      linarith only [h184_le, h200_le]
    have h2 : (4 * 46 / (1 - θ)) * (L_g : ℝ) ^ (1 / 2 - (1 - θ) / 2 : ℝ) ≤
        (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hLg_rpow_eq, mul_div_assoc']
      calc ((4 * 46 / (1 - θ)) * Real.sqrt (L_g : ℝ)) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ)
          = ((4 * 46 / (1 - θ)) / (L_g : ℝ) ^ ((1 - θ) / 2 : ℝ)) * Real.sqrt (L_g : ℝ) := by ring
        _ ≤ (ε / 2 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul hC_div hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h3 : (ε / 2 : ℝ) * Real.sqrt (p : ℝ) ≤ (ε / 4 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by positivity : 0 ≤ ε / 4)
      linarith only [this]
    exact h1.trans (h2.trans h3)
  have hhyp := sum_log_Ioc_asymmetric_hyperbola_psi hLg_ge1 hLg_le_Ug hK_pos
  set F_g := ∑ k ∈ Finset.Icc 2 K,
    ArithmeticFunction.vonMangoldt k *
      ((((U_g % k : ℕ) : ℝ) - ((L_g % k : ℕ) : ℝ)) / (k : ℝ))
  have hk_sum_eq :
      (∑ k ∈ Finset.Icc 2 K,
        ArithmeticFunction.vonMangoldt k * (((U_g / k : ℕ) : ℝ) - ((L_g / k : ℕ) : ℝ))) =
      (H_g : ℝ) * (∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) - F_g := by
    have hterm : ∀ k ∈ Finset.Icc 2 K,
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
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))) +
        F_g := by
    have hsplit_sum :
        S_hyp =
        (∑ d ∈ Finset.Icc 1 D_g',
          (Chebyshev.psi ((U_g / d : ℕ) : ℝ) - Chebyshev.psi ((max K (L_g / d) : ℕ) : ℝ))) -
        (H_g : ℝ) * (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)) := by
      dsimp only [S_hyp]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith only [hsplit_sum, hhyp, hk_sum_eq]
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
  have hlogUg_diff : |Real.log (U_g : ℝ) - (Real.log (K : ℝ) + Real.log (D_g' : ℝ))| ≤ ε / 24 := by
    have hUg_pos : (0 : ℝ) < (U_g : ℝ) := by exact_mod_cast (by omega : 0 < U_g)
    have hUg_ge : (K : ℝ) * (D_g' : ℝ) ≤ (U_g : ℝ) := by
      exact_mod_cast Nat.mul_div_le U_g K
    have hUg_lt : (U_g : ℝ) < (K : ℝ) * ((D_g' : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ U_g hK_pos
    have hlow : Real.log (K : ℝ) + Real.log (D_g' : ℝ) ≤ Real.log (U_g : ℝ) := by
      rw [← Real.log_mul hK_pos_R.ne' hDg'_pos.ne']
      exact Real.log_le_log (mul_pos hK_pos_R hDg'_pos) hUg_ge
    have h1 : Real.log (U_g : ℝ) ≤ Real.log ((K : ℝ) * ((D_g' : ℝ) + 1)) :=
      Real.log_le_log hUg_pos hUg_lt.le
    have h2 : Real.log ((K : ℝ) * ((D_g' : ℝ) + 1)) =
        Real.log (K : ℝ) + Real.log ((D_g' : ℝ) + 1) :=
      Real.log_mul hK_pos_R.ne' (by positivity)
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
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ))))| ≤
        (11 / 80 : ℝ) * ε * (H : ℝ) := by
    have hm := hMert_abs K D_g' hK_ge_D0 hDg'_ge_D0
    have hcoeff :
        |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))| ≤ ε / 8 := by
      rw [abs_le] at hlogUg_diff hm ⊢
      constructor <;> linarith only [hlogUg_diff.1, hlogUg_diff.2, hm.1, hm.2]
    have hHg_nn : (0 : ℝ) ≤ (H_g : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hHg_nn]
    calc (H_g : ℝ) * |Real.log (U_g : ℝ) -
          ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 1 D_g', (1 : ℝ) / (d : ℝ)))|
        ≤ ((11 / 10 : ℝ) * (H : ℝ)) * (ε / 8) :=
          mul_le_mul hHg_le_11_10_H hcoeff (abs_nonneg _) (by positivity)
      _ = (11 / 80 : ℝ) * ε * (H : ℝ) := by ring
  have hFg_abs : |F_g| ≤ (ε / 8 : ℝ) * (H : ℝ) := by
    have heq :
        F_g =
          (∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
          (∑ k ∈ Finset.Icc 2 K,
            ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)) := by
      dsimp only [F_g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod]
      ring
    have hbd_U := hC U_g (by omega) K hK_le_rpowUg
    have hbd_L := hC L_g hLg_ge1 K hK_le_rpowLg
    have hUg_rpow : (U_g : ℝ) ^ β ≤ 2 * (p : ℝ) ^ β := by
      have h1 : (U_g : ℝ) ^ β ≤ (2 * (L_g : ℝ)) ^ β :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hUg_le_2Lg) hβ_pos.le
      have h2 : (2 * (L_g : ℝ)) ^ β = (2 : ℝ) ^ β * (L_g : ℝ) ^ β :=
        Real.mul_rpow (by norm_num) hLg_pos.le
      have h3 : (2 : ℝ) ^ β ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith only [hβ_lt] : β ≤ 1)
      have h4 : (L_g : ℝ) ^ β ≤ (p : ℝ) ^ β :=
        Real.rpow_le_rpow hLg_pos.le hLg_le_p_R hβ_pos.le
      calc (U_g : ℝ) ^ β
          ≤ (2 : ℝ) ^ β * (L_g : ℝ) ^ β := by linarith only [h1, h2]
        _ ≤ 2 * (p : ℝ) ^ β :=
            mul_le_mul h3 h4 (Real.rpow_nonneg hLg_pos.le _) (by norm_num)
    have hLg_rpow : (L_g : ℝ) ^ β ≤ (p : ℝ) ^ β :=
      Real.rpow_le_rpow hLg_pos.le hLg_le_p_R hβ_pos.le
    have hFg_le_3C : |F_g| ≤ 3 * C * (p : ℝ) ^ β := by
      rw [heq]
      calc |(∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)) -
            (∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2))|
          ≤ |∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((U_g : ℝ) / (k : ℝ)) - 1 / 2)| +
            |∑ k ∈ Finset.Icc 2 K,
              ArithmeticFunction.vonMangoldt k * (Int.fract ((L_g : ℝ) / (k : ℝ)) - 1 / 2)| :=
            abs_sub _ _
        _ ≤ C * (U_g : ℝ) ^ β + C * (L_g : ℝ) ^ β :=
            add_le_add hbd_U hbd_L
        _ ≤ C * (2 * (p : ℝ) ^ β) + C * (p : ℝ) ^ β := by
            gcongr
        _ = 3 * C * (p : ℝ) ^ β := by ring
    have hp_rpow_eq : (p : ℝ) ^ β = Real.sqrt (p : ℝ) / (p : ℝ) ^ (1 / 2 - β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
      congr 1
      ring
    have hp_delta_pos : 0 < (p : ℝ) ^ (1 / 2 - β) := Real.rpow_pos_of_pos hp_pos _
    have h3C_div : 3 * C / (p : ℝ) ^ (1 / 2 - β) ≤ ε / 4 := by
      rw [div_le_iff₀ hp_delta_pos]
      calc 3 * C = (ε / 4) * (12 * C / ε) := by field_simp [hε.ne']; ring
        _ ≤ (ε / 4) * (p : ℝ) ^ (1 / 2 - β) := mul_le_mul_of_nonneg_left hp_err (by positivity)
    have hfinal1 : 3 * C * (p : ℝ) ^ β ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hp_rpow_eq, mul_div_assoc']
      calc (3 * C * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (1 / 2 - β)
          = (3 * C / (p : ℝ) ^ (1 / 2 - β)) * Real.sqrt (p : ℝ) := by ring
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
        ((∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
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

private lemma exists_chebyshevPsiRemainder_diff_le_neg_of_not_andricaAt_t163 :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ¬ AndricaAt n →
      chebyshevPsiRemainder (counterexampleUpper n : ℝ) -
        chebyshevPsiRemainder (nthPrime n : ℝ) ≤
        -(79 / 80 : ℝ) * (andricaSpan n : ℝ) := by
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp14_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (20480 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 / 4 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 16).and (hp14_atTop.eventually_ge_atTop 20480)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn hnot ↦ ?_⟩
  rcases hN₀ n hn with ⟨hp16, hp14_ge⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge4 : 4 ≤ Real.sqrt (p : ℝ) := by
    have : (4 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp16]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt this
  set η : ℝ := 1 / Real.sqrt (p : ℝ)
  have hη0 : 0 < η := one_div_pos.mpr hsqrt_pos
  have hη_le : η ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsqrt_ge4
  have hmul_sq_eq : (p : ℝ) * (1 + η) ^ 2 = (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    dsimp only [η]
    calc (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ)) ^ 2
        = (Real.sqrt (p : ℝ)) ^ 2 * (1 + 1 / Real.sqrt (p : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hp_pos.le]
      _ = (Real.sqrt (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ))) ^ 2 := by ring
      _ = (Real.sqrt (p : ℝ) + 1) ^ 2 := by
            rw [mul_add, mul_one, mul_one_div_cancel hsqrt_pos.ne']
  have hno_primes : ∀ q : ℕ, q.Prime →
      ¬((p : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (p : ℝ) * (1 + η) ^ 2) := by
    intro q hq ⟨hpq, hq_le⟩
    rw [hmul_sq_eq] at hq_le
    have hpq_nat : p < q := Nat.cast_lt.mp hpq
    have hq_le_U : q ≤ U := Nat.le_floor hq_le
    have hq_mem : q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      exact ⟨hpq_nat, hq_le_U⟩
    exact not_prime_of_mem_counterexampleInterval hnot hq_mem hq
  have hpsi_bd := psi_sub_psi_le_of_primeFree_mul_sq (by linarith only [hp16]) hη0 hη_le hno_primes
  have hU_le_mul_sq : (U : ℝ) ≤ (p : ℝ) * (1 + η) ^ 2 := by
    rw [hmul_sq_eq]
    exact Nat.floor_le (by positivity)
  have hpsi_U_sub_p :
      Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) ≤
        4 * (Real.log (8 * (p : ℝ))) ^ 2 := by
    have hmono : Chebyshev.psi (U : ℝ) ≤ Chebyshev.psi ((p : ℝ) * (1 + η) ^ 2) :=
      Chebyshev.psi_mono hU_le_mul_sq
    have hη_sqrt : η * Real.sqrt (p : ℝ) = 1 := by
      dsimp only [η]
      exact one_div_mul_cancel hsqrt_pos.ne'
    have h2u_le : 2 * (p : ℝ) * (1 + η) ^ 2 ≤ 8 * (p : ℝ) := by
      rw [mul_assoc, hmul_sq_eq]
      have h1_le_sqrt : 1 ≤ Real.sqrt (p : ℝ) := by linarith only [hsqrt_ge4]
      have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
        gcongr
        linarith only [h1_le_sqrt]
      rw [mul_pow, Real.sq_sqrt hp_pos.le] at hsq
      linarith only [hsq]
    have h2u_pos : 0 < 2 * (p : ℝ) * (1 + η) ^ 2 := by positivity
    have h2u_ge1 : 1 ≤ 2 * (p : ℝ) * (1 + η) ^ 2 := by
      have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith only [hη0]
      nlinarith only [hp16, h1]
    have hlog_le : Real.log (2 * (p : ℝ) * (1 + η) ^ 2) ≤ Real.log (8 * (p : ℝ)) :=
      Real.log_le_log h2u_pos h2u_le
    have hlog_sq_le : (Real.log (2 * (p : ℝ) * (1 + η) ^ 2)) ^ 2 ≤ (Real.log (8 * (p : ℝ))) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (2 * (p : ℝ) * (1 + η) ^ 2) := Real.log_nonneg h2u_ge1
      gcongr
    rw [hη_sqrt] at hpsi_bd
    linarith only [hmono, hpsi_bd, hlog_sq_le]
  have hlog8p_sq : 4 * (Real.log (8 * (p : ℝ))) ^ 2 ≤ (1 / 80 : ℝ) * (H : ℝ) := by
    have h8p_pos : 0 < 8 * (p : ℝ) := by positivity
    have h8p18_pos : 0 < (8 * (p : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos h8p_pos _
    have hlog_le : Real.log (8 * (p : ℝ)) ≤ 8 * (8 * (p : ℝ)) ^ (1 / 8 : ℝ) := by
      have hA : Real.log (8 * (p : ℝ)) = 8 * Real.log ((8 * (p : ℝ)) ^ (1 / 8 : ℝ)) := by
        rw [Real.log_rpow h8p_pos]; ring
      have hB := Real.log_le_sub_one_of_pos h8p18_pos
      linarith only [hA, hB]
    have hlog_nn : 0 ≤ Real.log (8 * (p : ℝ)) := Real.log_nonneg (by linarith only [hp16])
    have hsq1 : (Real.log (8 * (p : ℝ))) ^ 2 ≤ (8 * (8 * (p : ℝ)) ^ (1 / 8 : ℝ)) ^ 2 := by
      gcongr
    have hsq2 : (8 * (8 * (p : ℝ)) ^ (1 / 8 : ℝ)) ^ 2 = 64 * (8 * (p : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((8 * (p : ℝ)) ^ (1 / 8 : ℝ)) 2,
        ← Real.rpow_mul h8p_pos.le]
      norm_num
    have h8_14 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have h1 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by norm_num
      rw [h2, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have h8p14 : (8 * (p : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hp_pos.le]
      exact mul_le_mul_of_nonneg_right h8_14 (Real.rpow_nonneg hp_pos.le _)
    have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have h512_le : 512 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 40 : ℝ) * Real.sqrt (p : ℝ) := by
      have h1 : (512 : ℝ) ≤ (1 / 40 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith only [hp14_ge]
      have h2 : 512 * (p : ℝ) ^ (1 / 4 : ℝ) ≤
          ((1 / 40 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hp14_pos.le
      have h3 : ((1 / 40 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) =
          (1 / 40 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
        norm_num
      linarith only [h2, h3]
    have hH_gt : 2 * Real.sqrt (p : ℝ) < (H : ℝ) := by
      have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
      rw [hH_def]
      push_cast
      linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))]
    linarith only [hsq1, hsq2, h8p14, h512_le, hH_gt]
  have hU_eq : U = p + H := by
    dsimp only [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hUp_R : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
  unfold chebyshevPsiRemainder
  linarith only [hpsi_U_sub_p, hlog8p_sq, hUp_R]

/-- **T163.2 (Unconditional Zero-Collar Zero-Loss `(19 / 20) * H` Odd-Divisor Floor-Free Chebyshev Gateway)**:
Eliminates `100%` of the `d = 2` collar loss from `T115` via unscaled `9 / 16 < 13 / 23` (`T123.2`) at `g = 1` and `g = 2`,
proving unconditionally that `∑_{3 ≤ d ≤ D₁, Odd d} (Δψ(U_n / d) - Δψ(p_n / d)) ≤ (19 / 20) * H → AndricaAt n`. -/
theorem exists_unscaled_oddDivisor_nine_sixteenths_zeroCollar_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 3
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ)))).filter Odd,
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  have hsingle := exists_abs_sum_vonMangoldt_fract_thirteen_twenty_thirds
  have hrpow_slack : ∀ {p g : ℕ}, 1 ≤ g → g ≤ 210 → 210 * 211 ≤ p →
      (211 : ℝ) ^ (13 / 23 : ℝ) ≤ (p : ℝ) ^ (13 / 23 - 9 / 16 : ℝ) →
      (p : ℝ) ^ (9 / 16 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ) := by
    intro p g hg_lo hg_hi hp_nat hp_rpow
    rw [show (13 / 23 - 9 / 16 : ℝ) = 1 / 368 by norm_num] at hp_rpow
    exact rpow_nine_sixteenths_le_div_thirteen_twenty_thirds hg_lo hg_hi hp_nat hp_rpow
  obtain ⟨N₁, hN₁⟩ :=
    exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K_general
      (α := 9 / 16) (θ := 13 / 23) (β := 3677 / 7360)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hrpow_slack hsingle (g := 1) (by omega) (by omega)
      (ε := 1 / 80) (by norm_num)
  obtain ⟨N₂, hN₂⟩ :=
    exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K_general
      (α := 9 / 16) (θ := 13 / 23) (β := 3677 / 7360)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hrpow_slack hsingle (g := 2) (by omega) (by omega)
      (ε := 1 / 80) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := exists_chebyshevPsiRemainder_diff_le_neg_of_not_andricaAt_t163
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_9_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (9 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 16)).comp hp_atTop
  have hp_7_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (7 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (9 : ℝ) ≤ (nthPrime n : ℝ) ^ (9 / 16 : ℝ) ∧
      (1 : ℝ) ≤ (nthPrime n : ℝ) ^ (7 / 16 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 16).and
      ((hp_9_16_atTop.eventually_ge_atTop 9).and
        (hp_7_16_atTop.eventually_ge_atTop 1))
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn hodd ↦ ?_⟩
  by_contra hnot
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₄ : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases hN₄ n hn₄ with ⟨hp16, hp_9_16, hp_7_16⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (9 / 16 : ℝ))
  set D₁ := p / K₁
  set f : ℕ → ℝ := fun d ↦
    chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
  have hp_ge1_R : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp16]
  have hK1_pos : 0 < K₁ := Nat.floor_pos.mpr (by linarith only [hp_9_16])
  have hK1_le : (K₁ : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) := Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK1_gt : (p : ℝ) ^ (9 / 16 : ℝ) - 1 < (K₁ : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((p : ℝ) ^ (9 / 16 : ℝ))]
  have hK1_ge_third : (1 / 3 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ) ≤ (K₁ : ℝ) := by
    linarith only [hK1_gt, hp_9_16]
  have hK1_le_p : K₁ ≤ p := by
    have h1 : (p : ℝ) ^ (9 / 16 : ℝ) ≤ (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1_R (by norm_num : (9 / 16 : ℝ) ≤ 1)
    exact_mod_cast hK1_le.trans h1
  have hD1_ge1 : 1 ≤ D₁ := Nat.div_pos hK1_le_p hK1_pos
  have hg1_bd := hN₁ n hn₁ K₁ hK1_ge_third hK1_le
  have hg2_bd := hN₂ n hn₂ K₁ hK1_ge_third hK1_le
  have hg1_simp :
      |∑ e ∈ Finset.Icc 1 D₁, f e| ≤ (1 / 80 : ℝ) * (H : ℝ) := by
    dsimp only [D₁, K₁, p, U, H]
    simpa only [Nat.div_one, one_mul, Nat.cast_mul, Nat.cast_one] using hg1_bd
  have hg2_simp :
      |∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e)| ≤ (1 / 80 : ℝ) * (H : ℝ) := by
    dsimp only [D₁, K₁, p, U, H]
    exact hg2_bd
  have heven_eq :
      (∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e)) =
        ∑ d ∈ (Finset.Icc 1 D₁).filter (fun d ↦ ¬ Odd d), f d := by
    refine Finset.sum_bij (fun e _ ↦ 2 * e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      rw [Finset.mem_Icc] at he
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp [Nat.odd_iff]
    · intro e₁ _ e₂ _ heq
      omega
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨hd1, hdD⟩, hnotodd⟩
      rw [Nat.odd_iff] at hnotodd
      refine ⟨d / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsplit_odd :
      (∑ e ∈ Finset.Icc 1 D₁, f e) - (∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e)) =
        f 1 + ∑ d ∈ (Finset.Icc 3 D₁).filter Odd, f d := by
    rw [heven_eq]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D₁) Odd f).symm
    have hfilt_eq :
        (Finset.Icc 1 D₁).filter Odd = insert 1 ((Finset.Icc 3 D₁).filter Odd) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hd1, hdD⟩, hodd_d⟩
        by_cases hd1_eq : d = 1
        · exact Or.inl hd1_eq
        · right
          have hd2_ne : d ≠ 2 := by
            intro hd2
            rw [hd2] at hodd_d
            exact absurd hodd_d (by decide)
          exact ⟨⟨by omega, hdD⟩, hodd_d⟩
      · rintro (rfl | ⟨⟨hd3, hdD⟩, hodd_d⟩)
        · exact ⟨⟨le_refl 1, hD1_ge1⟩, by decide⟩
        · exact ⟨⟨by omega, hdD⟩, hodd_d⟩
    have h1_not_mem : (1 : ℕ) ∉ (Finset.Icc 3 D₁).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt_eq, Finset.sum_insert h1_not_mem] at hpart
    linarith only [hpart]
  have hcomb_bd :
      |f 1 + ∑ d ∈ (Finset.Icc 3 D₁).filter Odd, f d| ≤ (1 / 40 : ℝ) * (H : ℝ) := by
    rw [← hsplit_odd]
    have htri := abs_sub (∑ e ∈ Finset.Icc 1 D₁, f e) (∑ e ∈ Finset.Icc 1 (D₁ / 2), f (2 * e))
    linarith only [htri, hg1_simp, hg2_simp]
  have hf1_le : f 1 ≤ -(79 / 80 : ℝ) * (H : ℝ) := by
    dsimp only [f, p, U, H]
    simpa only [Nat.cast_one, div_one] using hN₃ n hn₃ hnot
  have hlow := (abs_le.mp hcomb_bd).1
  have hodd' : (∑ d ∈ (Finset.Icc 3 D₁).filter Odd, f d) ≤ (19 / 20 : ℝ) * (H : ℝ) := hodd
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    positivity
  linarith only [hlow, hf1_le, hodd', hH_pos]

private lemma exists_unscaled_wheel210_forty_seven_eighty_thirds_abs_add_chebyshevPsiRemainder_le
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (24999 / 50000 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      ∀ D ∈ Finset.Ico D₁ (2 * D₁),
        |(∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210),
            (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
              chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) +
          (chebyshevPsiRemainder (counterexampleUpper n : ℝ) -
            chebyshevPsiRemainder (nthPrime n : ℝ))| ≤
          ε * (andricaSpan n : ℝ) := by
  have hrpow_slack : ∀ {p g : ℕ}, 1 ≤ g → g ≤ 210 → 210 * 211 ≤ p →
      (211 : ℝ) ^ (64 / 113 : ℝ) ≤ (p : ℝ) ^ (64 / 113 - 47 / 83 : ℝ) →
      (p : ℝ) ^ (47 / 83 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (64 / 113 : ℝ) := by
    intro p g hg_lo hg_hi hp_nat hp_rpow
    rw [show (64 / 113 - 47 / 83 : ℝ) = 1 / 9379 by norm_num] at hp_rpow
    exact rpow_forty_seven_eighty_thirds_le_div_sixty_four_hundred_thirteenths
      hg_lo hg_hi hp_nat hp_rpow
  have hev_g : ∀ᶠ n in Filter.atTop,
      ∀ g ∈ (210 : ℕ).divisors, ∀ K : ℕ,
        (1 / 3 : ℝ) * ((nthPrime n : ℝ) ^ (47 / 83 : ℝ)) ≤ (K : ℝ) →
        (K : ℝ) ≤ ((nthPrime n : ℝ) ^ (47 / 83 : ℝ)) →
        |∑ e ∈ Finset.Icc 1 ((nthPrime n / K) / g),
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
          (ε / 16) * (andricaSpan n : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro g hg
    have hg_lo : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hg_hi : g ≤ 210 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hg)
    obtain ⟨Ng, hNg⟩ :=
      exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le_uniform_K_general
        (α := 47 / 83) (θ := 64 / 113) (β := 24999 / 50000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hrpow_slack hsingle hg_lo hg_hi (by positivity : 0 < ε / 16)
    exact Filter.eventually_atTop.mpr ⟨Ng, hNg⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_g
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_47_83_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 83)).comp hp_atTop
  have hp_11_83_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (11 / 83 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 83)).comp hp_atTop
  have hev_bd : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (9 : ℝ) ≤ (nthPrime n : ℝ) ^ (47 / 83 : ℝ) ∧
      (24 : ℝ) ≤ (nthPrime n : ℝ) ^ (11 / 83 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 16).and
      ((hp_47_83_atTop.eventually_ge_atTop 9).and
        (hp_11_83_atTop.eventually_ge_atTop 24))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_bd
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  dsimp only
  intro D hD
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  rcases hN₂ n hn₂ with ⟨hp_16, hp_47_83, hp_11_83⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (47 / 83 : ℝ))
  change D ∈ Finset.Ico (p / K₁) (2 * (p / K₁)) at hD
  set D₁' := p / K₁
  set f : ℕ → ℝ := fun d ↦
    chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp_16
  have hp_ge1_R : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp_16]
  have hK1_pos : 0 < K₁ := Nat.floor_pos.mpr (by linarith only [hp_47_83])
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK1_le : (K₁ : ℝ) ≤ (p : ℝ) ^ (47 / 83 : ℝ) := Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK1_gt : (p : ℝ) ^ (47 / 83 : ℝ) - 1 < (K₁ : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((p : ℝ) ^ (47 / 83 : ℝ))]
  have hK1_ge_half : (1 / 2 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ) ≤ (K₁ : ℝ) := by
    linarith only [hK1_gt, hp_47_83]
  have hK1_ge_third : (1 / 3 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ) ≤ (K₁ : ℝ) := by
    linarith only [hK1_ge_half, hp_47_83]
  have hK1_le_p : K₁ ≤ p := by
    have h1 : (p : ℝ) ^ (47 / 83 : ℝ) ≤ (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1_R (by norm_num : (47 / 83 : ℝ) ≤ 1)
    exact_mod_cast hK1_le.trans h1
  have hD1_ge1 : 1 ≤ D₁' := Nat.div_pos hK1_le_p hK1_pos
  have h2D1_succ_le_p : (2 * D₁') * (2 * D₁' + 1) ≤ p := by
    have hD1K1_le : (D₁' : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self p K₁
    have hD1_le_div : (D₁' : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) := (le_div_iff₀ hK1_pos_R).mpr hD1K1_le
    have hD1_le_2 : (D₁' : ℝ) ≤ 2 * (p : ℝ) ^ (36 / 83 : ℝ) := by
      have h1 : (p : ℝ) / (K₁ : ℝ) ≤ (p : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ)) :=
        div_le_div_of_nonneg_left hp_pos.le (by positivity) hK1_ge_half
      have h2 : (p : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ)) =
          2 * (p : ℝ) ^ (36 / 83 : ℝ) := by
        rw [show (p : ℝ) / ((1 / 2 : ℝ) * (p : ℝ) ^ (47 / 83 : ℝ)) =
            2 * ((p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (47 / 83 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith only [hD1_le_div, h1, h2]
    have hprod_nat : (2 * D₁') * (2 * D₁' + 1) ≤ 6 * D₁' ^ 2 := by
      nlinarith only [hD1_ge1]
    have hprod_R : ((2 * D₁') * (2 * D₁' + 1) : ℝ) ≤ 6 * (D₁' : ℝ) ^ 2 := by
      exact_mod_cast hprod_nat
    have hsq_le : 6 * (D₁' : ℝ) ^ 2 ≤ 24 * (p : ℝ) ^ (72 / 83 : ℝ) := by
      have h1 : (D₁' : ℝ) ^ 2 ≤ (2 * (p : ℝ) ^ (36 / 83 : ℝ)) ^ 2 := by
        gcongr
      have h2 : (2 * (p : ℝ) ^ (36 / 83 : ℝ)) ^ 2 = 4 * (p : ℝ) ^ (72 / 83 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (36 / 83 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]
        norm_num
      linarith only [h1, h2]
    have hfin_R : 24 * (p : ℝ) ^ (72 / 83 : ℝ) ≤ (p : ℝ) := by
      have hnn : 0 ≤ (p : ℝ) ^ (72 / 83 : ℝ) := Real.rpow_nonneg hp_pos.le _
      have h1 : 24 * (p : ℝ) ^ (72 / 83 : ℝ) ≤ (p : ℝ) ^ (11 / 83 : ℝ) * (p : ℝ) ^ (72 / 83 : ℝ) :=
        mul_le_mul_of_nonneg_right hp_11_83 hnn
      have h2 : (p : ℝ) ^ (11 / 83 : ℝ) * (p : ℝ) ^ (72 / 83 : ℝ) = (p : ℝ) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      linarith only [h1, h2]
    exact_mod_cast hprod_R.trans (hsq_le.trans hfin_R)
  rw [Finset.mem_Ico] at hD
  have hD_ge1 : 1 ≤ D := le_trans hD1_ge1 hD.1
  have hK_ex : ∃ K : ℕ,
      (1 / 3 : ℝ) * ((p : ℝ) ^ (47 / 83 : ℝ)) ≤ (K : ℝ) ∧
      (K : ℝ) ≤ (p : ℝ) ^ (47 / 83 : ℝ) ∧
      p / K = D := by
    by_cases hD_eq : D = D₁'
    · exact ⟨K₁, hK1_ge_third, hK1_le, by rw [hD_eq]⟩
    · have hD_gt : D₁' + 1 ≤ D := by omega
      set KD := p / D
      have hD_pos : 0 < D := by omega
      have hD_pos_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      have hKD_lt_K1 : KD < K₁ := by
        have hp_lt : p < K₁ * (D₁' + 1) := Nat.lt_mul_div_succ p hK1_pos
        have hKD_mul : KD * (D₁' + 1) ≤ KD * D := Nat.mul_le_mul_left KD hD_gt
        have hKD_D : KD * D ≤ p := Nat.div_mul_le_self p D
        nlinarith only [hp_lt, hKD_mul, hKD_D]
      have hKD_hi : (KD : ℝ) ≤ (p : ℝ) ^ (47 / 83 : ℝ) := by
        have : (KD : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hKD_lt_K1.le
        exact this.trans hK1_le
      have hKD_lo : (1 / 3 : ℝ) * ((p : ℝ) ^ (47 / 83 : ℝ)) ≤ (KD : ℝ) := by
        have hD_lt_2D1 : (D : ℝ) < 2 * (D₁' : ℝ) := by exact_mod_cast hD.2
        have hD1K1_le : (D₁' : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self p K₁
        have hDK1_lt_2p : (D : ℝ) * (K₁ : ℝ) < 2 * (p : ℝ) := by
          nlinarith only [hD_lt_2D1, hD1K1_le, hK1_pos_R]
        have hp_lt_DKD : (p : ℝ) < (D : ℝ) * ((KD : ℝ) + 1) := by
          exact_mod_cast Nat.lt_mul_div_succ p hD_pos
        have hmul_lt : (D : ℝ) * (K₁ : ℝ) < (D : ℝ) * (2 * ((KD : ℝ) + 1)) := by
          linarith only [hDK1_lt_2p, hp_lt_DKD]
        have hK1_lt : (K₁ : ℝ) < 2 * ((KD : ℝ) + 1) := lt_of_mul_lt_mul_left hmul_lt hD_pos_R.le
        linarith only [hK1_lt, hK1_gt, hp_47_83]
      have hDD_le : D * (D + 1) ≤ p := by
        have h1 : D * (D + 1) ≤ (2 * D₁') * (2 * D₁' + 1) := by
          have hD_le : D ≤ 2 * D₁' := hD.2.le
          nlinarith only [hD_le]
        exact h1.trans h2D1_succ_le_p
      exact ⟨KD, hKD_lo, hKD_hi, div_div_self_eq_of_mul_succ_le hD_ge1 hDD_le⟩
  rcases hK_ex with ⟨K, hK_lo, hK_hi, hpK_eq⟩
  have hmob_id :
      ∑ g ∈ (210 : ℕ).divisors,
        (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e)) =
      (∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1 := by
    have hinner : ∀ g ∈ (210 : ℕ).divisors,
        (∑ e ∈ Finset.Icc 1 (D / g), f (g * e)) =
          ∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0 := by
      intro g hg
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ ↦ g * e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro e he
        rw [Finset.mem_Icc] at he
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith only [he.1, hg_pos], ?_⟩, dvd_mul_right g e⟩
        exact le_trans (Nat.mul_le_mul_left g he.2) (Nat.mul_div_le D g)
      · intro e₁ _ e₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hg_pos heq
      · intro d hd
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd with ⟨⟨hd1, hdD⟩, hgd⟩
        refine ⟨d / g, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hdD⟩, Nat.mul_div_cancel' hgd⟩
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hg_pos
    have hcongr :
        (∑ g ∈ (210 : ℕ).divisors,
          (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))) =
        ∑ g ∈ (210 : ℕ).divisors,
          (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0) :=
      Finset.sum_congr rfl fun g hg ↦ by rw [hinner g hg]
    rw [hcongr]
    have hswap :
        (∑ g ∈ (210 : ℕ).divisors,
          (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0)) =
        ∑ d ∈ Finset.Icc 1 D,
          (∑ g ∈ ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d),
            (ArithmeticFunction.moebius g : ℝ)) * f d := by
      have h1 :
          (∑ g ∈ (210 : ℕ).divisors,
            (ArithmeticFunction.moebius g : ℝ) * (∑ d ∈ Finset.Icc 1 D, if g ∣ d then f d else 0)) =
          ∑ g ∈ (210 : ℕ).divisors, ∑ d ∈ Finset.Icc 1 D,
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
        (∑ d ∈ Finset.Icc 1 D,
          (∑ g ∈ ((210 : ℕ).divisors).filter (fun g ↦ g ∣ d),
            (ArithmeticFunction.moebius g : ℝ)) * f d) =
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d ↦ Nat.Coprime d 210), f d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      rw [sum_moebius_divisors_210_dvd_eq hd.1]
      split_ifs <;> ring
    rw [heval]
    have hsplit1 :
        (Finset.Icc 1 D).filter (fun d ↦ Nat.Coprime d 210) =
          insert 1 ((Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hd1, hdD⟩, hcop⟩
        by_cases hd_eq1 : d = 1
        · exact Or.inl hd_eq1
        · right
          refine ⟨⟨?_, hdD⟩, hcop⟩
          by_contra hlt11
          have hd2 : 2 ≤ d := by omega
          have hd_le10 : d ≤ 10 := by omega
          interval_cases d <;> exact absurd hcop (by decide)
      · rintro (rfl | ⟨⟨hd11, hdD⟩, hcop⟩)
        · exact ⟨⟨le_refl 1, hD_ge1⟩, Nat.coprime_one_left 210⟩
        · exact ⟨⟨by omega, hdD⟩, hcop⟩
    have h1_not_mem : (1 : ℕ) ∉ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsplit1, Finset.sum_insert h1_not_mem]
    ring
  have hf1_simp : f 1 = chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ) := by
    dsimp only [f]
    simp only [Nat.cast_one, div_one]
  rw [hf1_simp] at hmob_id
  change |(∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) +
      (chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ))| ≤
    ε * (H : ℝ)
  rw [← hmob_id]
  have h1 :
      |∑ g ∈ (210 : ℕ).divisors,
        (ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))| ≤
      ∑ g ∈ (210 : ℕ).divisors,
        |(ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 :
      (∑ g ∈ (210 : ℕ).divisors,
        |(ArithmeticFunction.moebius g : ℝ) * (∑ e ∈ Finset.Icc 1 (D / g), f (g * e))|) ≤
      ∑ _g ∈ (210 : ℕ).divisors, (ε / 16 : ℝ) * (H : ℝ) := by
    refine Finset.sum_le_sum fun g hg ↦ ?_
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
      have : |ArithmeticFunction.moebius g| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      exact_mod_cast this
    have hg_bd := hN₁ n hn₁ g hg K hK_lo hK_hi
    rw [hpK_eq] at hg_bd
    calc |(ArithmeticFunction.moebius g : ℝ)| * |∑ e ∈ Finset.Icc 1 (D / g), f (g * e)|
        ≤ 1 * ((ε / 16 : ℝ) * (H : ℝ)) :=
          mul_le_mul hμ hg_bd (abs_nonneg _) (by positivity)
      _ = (ε / 16 : ℝ) * (H : ℝ) := one_mul _
  have hcard : (210 : ℕ).divisors.card = 16 := by decide
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
  linarith only [h1, h2]

/-- **T163.3 (Unscaled `K₁ = ⌊p_n^{47/83}⌋` (`D₁ ≈ p_n^{36/83}`) Zero-Collar `Wheel-210` `(9 / 10) * H` Gateway)**:
Given `hsingle` (`θ = 64 / 113`), upgrades `T124.2` to `D₁ = p_n / ⌊p_n^{47/83}⌋` (`~ p_n^{0.43373}`) with zero collar. -/
theorem exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroCollar_gateway_of_sixty_four
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (24999 / 50000 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 11
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ)))).filter
            (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ :=
    exists_unscaled_wheel210_forty_seven_eighty_thirds_abs_add_chebyshevPsiRemainder_le
      hsingle (ε := 1 / 80) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_chebyshevPsiRemainder_diff_le_neg_of_not_andricaAt_t163
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_36_83_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (36 / 83 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 36 / 83)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (2 : ℝ) ≤ (nthPrime n : ℝ) ^ (36 / 83 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 16).and (hp_36_83_atTop.eventually_ge_atTop 2)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ (max N₂ N₃), fun n hn hwheel ↦ ?_⟩
  by_contra hnot
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases hN₃ n hn₃ with ⟨hp16, hp_36_83⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (47 / 83 : ℝ))
  set D₁ := p / K₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp16]
  have hK1_pos : 0 < K₁ := Nat.floor_pos.mpr (Real.one_le_rpow hp_ge1 (by norm_num))
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK1_le : (K₁ : ℝ) ≤ (p : ℝ) ^ (47 / 83 : ℝ) := Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK1_le_p : K₁ ≤ p := by
    have h1 : (p : ℝ) ^ (47 / 83 : ℝ) ≤ (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num : (47 / 83 : ℝ) ≤ 1)
    exact_mod_cast hK1_le.trans h1
  have hD1_ge1 : 1 ≤ D₁ := Nat.div_pos hK1_le_p hK1_pos
  have hD1_mem : D₁ ∈ Finset.Ico D₁ (2 * D₁) := Finset.mem_Ico.mpr ⟨le_refl D₁, by omega⟩
  have hS_bd := hN₁ n hn₁ D₁ hD1_mem
  have hS_low := (abs_le.mp hS_bd).1
  dsimp only [D₁, K₁, p] at hS_low
  have hrem_le := hN₂ n hn₂ hnot
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    positivity
  change (0 : ℝ) < (andricaSpan n : ℝ) at hH_pos
  linarith only [hS_low, hrem_le, hwheel, hH_pos]

/-- **T163.4 (Upgraded Endgame Gateway `3P⁷` — Unscaled `D₁ = p_n / ⌊p_n^{47/83}⌋` Zero-Loss `(19 / 20) * H` Octave-Tapered `Wheel-210` Gateway)**:
Given `hsingle` (`θ = 64 / 113`), upgrades `T129.2` to `D₁ = p_n / ⌊p_n^{47/83}⌋` with `100%` Cesàro taper penalty recovery. -/
theorem exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroLoss_octaveTapered_gateway_of_sixty_four
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (64 / 113 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (24999 / 50000 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ :=
    exists_unscaled_wheel210_forty_seven_eighty_thirds_abs_add_chebyshevPsiRemainder_le
      hsingle (ε := 1 / 80) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_chebyshevPsiRemainder_diff_le_neg_of_not_andricaAt_t163
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_47_83_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 47 / 83)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (9 : ℝ) ≤ (nthPrime n : ℝ) ^ (47 / 83 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 16).and (hp_47_83_atTop.eventually_ge_atTop 9)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ (max N₂ N₃), fun n hn htap ↦ ?_⟩
  by_contra hnot
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases hN₃ n hn₃ with ⟨hp16, hp_47_83⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (47 / 83 : ℝ))
  set D₁ := p / K₁
  set f : ℕ → ℝ := fun d ↦
    chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) - chebyshevPsiRemainder ((p : ℝ) / (d : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp16]
  have hK1_pos : 0 < K₁ := Nat.floor_pos.mpr (by linarith only [hp_47_83])
  have hK1_le : (K₁ : ℝ) ≤ (p : ℝ) ^ (47 / 83 : ℝ) := Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK1_le_p : K₁ ≤ p := by
    have h1 : (p : ℝ) ^ (47 / 83 : ℝ) ≤ (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num : (47 / 83 : ℝ) ≤ 1)
    exact_mod_cast hK1_le.trans h1
  have hD1_ge1 : 1 ≤ D₁ := Nat.div_pos hK1_le_p hK1_pos
  have hD1_pos_R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD1_ge1
  have hcesaro :
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d * f d) + f 1 =
        (1 / (D₁ : ℝ)) * ∑ D ∈ Finset.Ico D₁ (2 * D₁),
          ((∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1) := by
    have htap_eq :
        (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d * f d) =
        (1 / (D₁ : ℝ)) * ∑ D ∈ Finset.Ico D₁ (2 * D₁),
          ∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d := by
      have h1 :
          (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
            andricaOctaveTaperWeight D₁ d * f d) =
          ∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
            (1 / (D₁ : ℝ)) * ∑ D ∈ Finset.Ico D₁ (2 * D₁),
              (if d ≤ D then f d else 0) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [andricaOctaveTaperWeight_eq_sum_Ico hD1_ge1 d, div_eq_mul_inv, mul_assoc,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        split_ifs <;> ring
      rw [h1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      rw [Finset.mem_Ico] at hD
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hf1_eq :
        f 1 = (1 / (D₁ : ℝ)) * ∑ _D ∈ Finset.Ico D₁ (2 * D₁), f 1 := by
      rw [Finset.sum_const, Nat.card_Ico, show 2 * D₁ - D₁ = D₁ by omega, nsmul_eq_mul]
      field_simp [hD1_pos_R.ne']
    rw [htap_eq]
    conv_lhs => rhs; rw [hf1_eq]
    rw [← mul_add, ← Finset.sum_add_distrib]
  have hf1_eq_rem :
      f 1 = chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ) := by
    dsimp only [f]
    simp only [Nat.cast_one, div_one]
  have hsum_abs :
      |∑ D ∈ Finset.Ico D₁ (2 * D₁),
          ((∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1)| ≤
        ∑ D ∈ Finset.Ico D₁ (2 * D₁), ((1 / 80 : ℝ) * (H : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD ↦ ?_)
    rw [hf1_eq_rem]
    exact hN₁ n hn₁ D hD
  rw [Finset.sum_const, Nat.card_Ico, show 2 * D₁ - D₁ = D₁ by omega, nsmul_eq_mul] at hsum_abs
  have hgoal :
      |(∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d * f d) + f 1| ≤ (1 / 80 : ℝ) * (H : ℝ) := by
    rw [hcesaro, abs_mul, abs_of_pos (one_div_pos.mpr hD1_pos_R)]
    calc (1 / (D₁ : ℝ)) *
          |∑ D ∈ Finset.Ico D₁ (2 * D₁),
            ((∑ d ∈ (Finset.Icc 11 D).filter (fun d ↦ Nat.Coprime d 210), f d) + f 1)|
        ≤ (1 / (D₁ : ℝ)) * ((D₁ : ℝ) * ((1 / 80 : ℝ) * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_abs (one_div_pos.mpr hD1_pos_R).le
      _ = (1 / 80 : ℝ) * (H : ℝ) := by field_simp [hD1_pos_R.ne']
  have hS_low := (abs_le.mp hgoal).1
  rw [hf1_eq_rem] at hS_low
  have hrem_le :
      chebyshevPsiRemainder (U : ℝ) - chebyshevPsiRemainder (p : ℝ) ≤
        -(79 / 80 : ℝ) * (H : ℝ) := hN₂ n hn₂ hnot
  have htap' :
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d * f d) ≤
        (19 / 20 : ℝ) * (H : ℝ) := htap
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    positivity
  linarith only [hS_low, hrem_le, htap', hH_pos]

/-- **T163.5 (Unconditional Zero-Hypothesis Unscaled `K₁ = ⌊p_n^{47/83}⌋` Zero-Collar `Wheel-210` `(9 / 10) * H` Gateway)**:
Wires `T163.3` directly to `T162.1` (`exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths`). -/
theorem exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroCollar_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 11
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ)))).filter
            (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroCollar_gateway_of_sixty_four
    exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths

/-- **T163.6 (Unconditional Zero-Hypothesis Endgame Gateway `3P⁷` at `D₁ = p_n / ⌊p_n^{47/83}⌋` — `(19 / 20) * H` Zero-Loss Octave Taper)**:
Wires `T163.4` directly to `T162.1` (`exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths`). -/
theorem exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroLoss_octaveTapered_gateway :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (47 / 83 : ℝ))
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (19 / 20 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_unscaled_wheel210_forty_seven_eighty_thirds_zeroLoss_octaveTapered_gateway_of_sixty_four
    exists_abs_sum_vonMangoldt_fract_sixty_four_hundred_thirteenths

end Andrica
