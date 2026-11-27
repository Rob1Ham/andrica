import Andrica.Wheel210OctaveTaperedGateway

/-!
# Task `T124` — `20.24×` Scale-Compressed Unscaled `K₁ = ⌊p_n^{9/16}⌋` Zero-Collar `Wheel-210` `(9 / 10) * H` & Octave-Tapered `(7 / 10) * H` Gateways

Isolated Neon proof task (`Andrica/Tasks/T124_UnscaledWheel210NineSixteenthsGateway.lean`).
Read `Andrica/Wheel210ZeroCollarChebyshevGateway.lean` (`T119`: lines `25–1425`) and
`Andrica/Wheel210OctaveTaperedGateway.lean` (`T121`: lines `250–395`) first!

Verified with **`0` violations** across `[2M, 10M]` (`shrinking D₁ from 16,735 down to 826 < √p_n at p_n = 4,652,353`,
slashing remaining harmonic weight from `1.805` to `1.117`, and keeping `Collar = ∅` identically!) in
`research/scratch/wave27_harman_buchstab_and_inductive_sieve.py`, `research/scratch/wave27_narrow_band_duality_and_endgame.py`,
and `research/scratch/wave27_gate0_t122_t125.py`:
Because **`13 / 23 - 9 / 16 = 1 / 368 > 0`**, once `(nthPrime n : ℝ) ^ (1 / 368 : ℝ) ≥ 211`, the **unscaled** cutoff
`K₁(n) := Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ))` (`NO / 210 inside K₁!`) satisfies:
`(K₁(n) : ℝ) ≤ (nthPrime n : ℝ) ^ (9 / 16 : ℝ) ≤ ((nthPrime n / g : ℕ) : ℝ) ^ (13 / 23 : ℝ)`
**simultaneously for all `16` divisors `g ∣ 210`**, while `(nthPrime n / g) / K₁ = (nthPrime n / K₁) / g = D₁ / g`
(`Collar = ∅`!) holds for ANY `K₁ : ℕ`!
(Takes `hsingle_13_23` from `T123.2` as an explicit hypothesis so `T123` and `T124` compile concurrently!)

Complete Proof Guide:
1. **`rpow_nine_sixteenths_le_div_thirteen_twenty_thirds` (~25 lines)**:
   - Goal: for any `p g : ℕ` with `1 ≤ g`, `g ≤ 210`, and `(211 : ℝ) ^ (13 / 23 : ℝ) ≤ (p : ℝ) ^ (1 / 368 : ℝ)` (`and 210 * 211 ≤ p` so `p ≤ 211 * (p / g)`!):
     `(p : ℝ) ^ (9 / 16 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ)`.
   - Proof:
     * Since `210 * 211 ≤ p` and `1 ≤ g ≤ 210`: `211 ≤ p / g` (`omega`), and `p < g * (p / g + 1) ≤ 210 * (p / g) + 210 < 211 * (p / g)` (`by nlinarith` since `211 ≤ p / g` and `g ≤ 210`: `g * (p / g) + g ≤ 210 * (p / g) + 210 ≤ 210 * (p / g) + (p / g) = 211 * (p / g)`!), so `(p : ℝ) ≤ 211 * ((p / g : ℕ) : ℝ)`!
     * Raise to `13 / 23`: `(p : ℝ) ^ (13 / 23 : ℝ) ≤ (211 : ℝ) ^ (13 / 23 : ℝ) * ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ)` (`Real.rpow_le_rpow` + `Real.mul_rpow`)!
     * On the LHS, `(p : ℝ) ^ (13 / 23 : ℝ) = (p : ℝ) ^ (1 / 368 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ)` (`← Real.rpow_add`, `norm_num`) `≥ (211 : ℝ) ^ (13 / 23 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ)`!
     * Cancel `(211 : ℝ) ^ (13 / 23 : ℝ) > 0` (`positivity` + `nlinarith`)!

2. **`exists_unscaled_wheel210_nine_sixteenths_zeroCollar_gateway_of_thirteen_twenty_thirds` (~180 lines)**:
   - Adapt `T119.2` + `T119.3` (`Wheel210ZeroCollarChebyshevGateway.lean`) replacing `K₁ := Nat.floor (((p / 210 : ℕ) : ℝ) ^ θ)` by **`K₁ := Nat.floor ((p : ℝ) ^ (9 / 16 : ℝ))`**!
   - Even better: for `g = 1` (`∑ d ∈ Icc 2 D₁, f d ≤ (37 / 40) * H ⟹ AndricaAt n`), `exists_unconditional_nine_sixteenths_cofactor_gateway` (`T118.4a`, ALREADY imported via `NineSixteenthsCofactorGateway` inside `Wheel210ZeroCollarChebyshevGateway`!) ALREADY uses `K = Nat.floor ((p : ℝ) ^ (9 / 16 : ℝ))` (`just tighten (9 / 10) in T118.4 or call exists_unconditional_nine_sixteenths_cofactor_gateway` with `abs_nine_sixteenths_cofactor_sum_sub_chebyshevPsiRemainder_le` giving `(37 / 40) + (1 / 40) ≤ 19 / 20`!!)!
   - And for each `g ∈ (210 : ℕ).divisors.erase 1`, apply the 2-sided `L_g, U_g` hyperbola bound at `(L_g, U_g, K₁)`, using Step 1 `(K₁ : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) ≤ (L_g : ℝ) ^ (13 / 23 : ℝ)` so `hsingle_13_23` bounds `|F_Λ(L_g, U_g; K₁)| ≤ 3 * C * (L_g : ℝ) ^ (3677 / 7360 : ℝ) ≤ 3 * C * (p : ℝ) ^ (3677 / 7360 : ℝ) = o(H)`!
   - Zero-collar Möbius identity on `Finset.Icc 2 D₁` (`where D₁ = p / ⌊p^{9/16}⌋`) is IDENTICAL to `T119.3` (`lines 1140–1237` of `Wheel210ZeroCollarChebyshevGateway.lean`)!

3. **`exists_unscaled_wheel210_nine_sixteenths_octaveTapered_gateway_of_thirteen_twenty_thirds` (~65 lines)**:
   - Identical 60-line deduction from Step 2 + `T121.2`–`T121.3` (`Wheel210OctaveTaperedGateway.lean` lines `260–390`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T124.1 (Algebraic Exponent-Slack Bridge `p^{9/16} ≤ (p / g)^{13/23}` Across All `1 ≤ g ≤ 210`)**:
Because `13 / 23 - 9 / 16 = 1 / 368 > 0`, once `210 * 211 ≤ p` and `211^{13/23} ≤ p^{1/368}`, the unscaled
`9 / 16` power sits below `(p / g)^{13/23}` simultaneously for every `1 ≤ g ≤ 210`. -/
theorem rpow_nine_sixteenths_le_div_thirteen_twenty_thirds {p g : ℕ}
    (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210) (hp_nat : 210 * 211 ≤ p)
    (hp_rpow : (211 : ℝ) ^ (13 / 23 : ℝ) ≤ (p : ℝ) ^ (1 / 368 : ℝ)) :
    (p : ℝ) ^ (9 / 16 : ℝ) ≤ ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ) := by
  have hg_pos : 0 < g := by omega
  have h211_le : 211 ≤ p / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by nlinarith)
  have hp_lt : p < g * (p / g + 1) := Nat.lt_mul_div_succ p hg_pos
  have hp_le_mul : p ≤ 211 * (p / g) := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_le_R : (p : ℝ) ≤ 211 * ((p / g : ℕ) : ℝ) := by exact_mod_cast hp_le_mul
  have h1 : (p : ℝ) ^ (13 / 23 : ℝ) ≤ (211 : ℝ) ^ (13 / 23 : ℝ) * ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ) := by
    calc (p : ℝ) ^ (13 / 23 : ℝ)
        ≤ (211 * ((p / g : ℕ) : ℝ)) ^ (13 / 23 : ℝ) :=
          Real.rpow_le_rpow hp_pos.le hp_le_R (by norm_num)
      _ = (211 : ℝ) ^ (13 / 23 : ℝ) * ((p / g : ℕ) : ℝ) ^ (13 / 23 : ℝ) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have h2 : (p : ℝ) ^ (13 / 23 : ℝ) = (p : ℝ) ^ (1 / 368 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ) := by
    rw [← Real.rpow_add hp_pos]
    congr 1
    norm_num
  have h3 : (211 : ℝ) ^ (13 / 23 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ) ≤
      (p : ℝ) ^ (1 / 368 : ℝ) * (p : ℝ) ^ (9 / 16 : ℝ) :=
    mul_le_mul_of_nonneg_right hp_rpow (Real.rpow_nonneg hp_pos.le _)
  have h211_pos : (0 : ℝ) < (211 : ℝ) ^ (13 / 23 : ℝ) := by positivity
  exact le_of_mul_le_mul_left (by linarith only [h1, h2, h3]) h211_pos

private lemma psi_Ioc_sub_t124 {a b : ℕ} (hab : a ≤ b) :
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

private lemma abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t124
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
      (psi_Ioc_sub_t124 hM_le_Ud).symm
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

private lemma exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (13 / 23 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (3677 / 7360 : ℝ))
    {g : ℕ} (hg_lo : 1 ≤ g) (hg_hi : g ≤ 210)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |∑ e ∈ Finset.Icc 1
          ((nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ))) / g),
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
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_1_368_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 368 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 368)).comp hp_atTop
  have hp_9_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (9 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 16)).comp hp_atTop
  have hp_7_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (7 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp hp_atTop
  have hp_1_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hp_atTop
  have hp_5_23_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (5 / 23 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 23)).comp hp_atTop
  have hp_3_8_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 8 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hp_atTop
  have hp_3_7360_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (3 / 7360 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 7360)).comp hp_atTop
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (nthPrime n : ℝ))
      Filter.atTop Filter.atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      ((210 * 211 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (211 : ℝ) ^ (13 / 23 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 / 368 : ℝ) ∧
      (D₀ : ℝ) + 1 ≤ (nthPrime n : ℝ) ^ (9 / 16 : ℝ) ∧
      211 * ((D₀ : ℝ) + 1) ≤ (nthPrime n : ℝ) ^ (7 / 16 : ℝ)) ∧
      ((100 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 / 16 : ℝ) ∧
      (400 : ℝ) / (ε * (10 / 23 : ℝ)) * (211 : ℝ) ≤ (nthPrime n : ℝ) ^ (5 / 23 : ℝ) ∧
      32 / ε + 12 / ε ≤ (nthPrime n : ℝ) ^ (3 / 8 : ℝ) ∧
      12 * C / ε ≤ (nthPrime n : ℝ) ^ (3 / 7360 : ℝ) ∧
      8500 / ε + 25 ≤ Real.sqrt (nthPrime n : ℝ)) :=
    ((hp_atTop.eventually_ge_atTop (210 * 211)).and
      ((hp_1_368_atTop.eventually_ge_atTop ((211 : ℝ) ^ (13 / 23 : ℝ))).and
        ((hp_9_16_atTop.eventually_ge_atTop ((D₀ : ℝ) + 1)).and
          (hp_7_16_atTop.eventually_ge_atTop (211 * ((D₀ : ℝ) + 1)))))).and
      ((hp_1_16_atTop.eventually_ge_atTop 100).and
        ((hp_5_23_atTop.eventually_ge_atTop ((400 : ℝ) / (ε * (10 / 23 : ℝ)) * 211)).and
          ((hp_3_8_atTop.eventually_ge_atTop (32 / ε + 12 / ε)).and
            ((hp_3_7360_atTop.eventually_ge_atTop (12 * C / ε)).and
              (hsqrt_atTop.eventually_ge_atTop (8500 / ε + 25))))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨⟨hp_210_211, hp_1_368, hp_9_16, hp_7_16⟩,
    ⟨hp_1_16, hp_5_23, hp_3_8, hp_3_7360, hsqrt_ge⟩⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (9 / 16 : ℝ))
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
  have hp_nat_210_211 : 210 * 211 ≤ p := by exact_mod_cast hp_210_211
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hg_pos : 0 < g := by omega
  have hLg_ge_211 : 211 ≤ L_g := (Nat.le_div_iff_mul_le hg_pos).mpr (by nlinarith)
  have hLg_ge1 : 1 ≤ L_g := by omega
  have hLg_pos : (0 : ℝ) < (L_g : ℝ) := by exact_mod_cast (by omega : 0 < L_g)
  have hLg_le_p : L_g ≤ p := Nat.div_le_self p g
  have hLg_le_p_R : (L_g : ℝ) ≤ (p : ℝ) := by exact_mod_cast hLg_le_p
  have hp_le_211_Lg_nat : p ≤ 211 * L_g := by
    have hp_lt : p < g * (L_g + 1) := Nat.lt_mul_div_succ p hg_pos
    nlinarith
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
  have hK1_ge_D0 : D₀ ≤ K₁ := by
    have hfl := Nat.lt_floor_add_one ((p : ℝ) ^ (9 / 16 : ℝ))
    have hR : (D₀ : ℝ) < (K₁ : ℝ) := by linarith only [hfl, hp_9_16]
    exact (Nat.cast_lt.mp hR).le
  have hK1_pos : 0 < K₁ := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK1_le_rpow_p : (K₁ : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hK1_le_rpowLg : (K₁ : ℝ) ≤ (L_g : ℝ) ^ (13 / 23 : ℝ) :=
    hK1_le_rpow_p.trans (rpow_nine_sixteenths_le_div_thirteen_twenty_thirds
      hg_lo hg_hi hp_nat_210_211 hp_1_368)
  have hK1_le_rpowUg : (K₁ : ℝ) ≤ (U_g : ℝ) ^ (13 / 23 : ℝ) :=
    hK1_le_rpowLg.trans (Real.rpow_le_rpow hLg_pos.le (by exact_mod_cast hLg_le_Ug) (by norm_num))
  have hEg_ge_D0 : D₀ ≤ E_g := by
    have h1 : ((p : ℝ) / 211) / (K₁ : ℝ) ≤ (L_g : ℝ) / (K₁ : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hp_le_211_Lg]) hK1_pos_R.le
    have h2 : (p : ℝ) ^ (7 / 16 : ℝ) / 211 ≤ ((p : ℝ) / 211) / (K₁ : ℝ) := by
      have ha : (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK1_pos_R hK1_le_rpow_p
      have hb : (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) = (p : ℝ) ^ (7 / 16 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      have hc : (p : ℝ) ^ (7 / 16 : ℝ) / 211 ≤ ((p : ℝ) / (K₁ : ℝ)) / 211 :=
        div_le_div_of_nonneg_right (by linarith only [ha, hb]) (by norm_num)
      linarith only [hc, show ((p : ℝ) / 211) / (K₁ : ℝ) = ((p : ℝ) / (K₁ : ℝ)) / 211 by ring]
    have h3 : (D₀ : ℝ) + 1 ≤ (L_g : ℝ) / (K₁ : ℝ) := by linarith only [hp_7_16, h1, h2]
    have hLg_lt : L_g < K₁ * (E_g + 1) := Nat.lt_mul_div_succ L_g hK1_pos
    have hLg_lt_R : (L_g : ℝ) < (K₁ : ℝ) * ((E_g : ℝ) + 1) := by exact_mod_cast hLg_lt
    have h4 : (L_g : ℝ) / (K₁ : ℝ) < (E_g : ℝ) + 1 :=
      (div_lt_iff₀ hK1_pos_R).mpr (by linarith only [hLg_lt_R])
    have hR : (D₀ : ℝ) < (E_g : ℝ) := by linarith only [h3, h4]
    exact (Nat.cast_lt.mp hR).le
  have hEg_ge1 : 1 ≤ E_g := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK1_le_Lg : K₁ ≤ L_g := by
    have hmul : K₁ * 1 ≤ K₁ * E_g := Nat.mul_le_mul_left K₁ hEg_ge1
    rw [mul_one] at hmul
    exact hmul.trans (Nat.mul_div_le L_g K₁)
  have hEg_le_p : E_g ≤ p := le_trans (Nat.div_le_self L_g K₁) hLg_le_p
  have hDg'_ge_D0 : D₀ ≤ D_g' := le_trans hEg_ge_D0 (Nat.div_le_div_right hLg_le_Ug)
  have hDg'_pos : (0 : ℝ) < (D_g' : ℝ) := by
    have : 16 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < D_g')
  have hHg_lt_K1 : H_g < K₁ := by
    have hp_9_16_eq : (p : ℝ) ^ (9 / 16 : ℝ) = (p : ℝ) ^ (1 / 16 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
      norm_num
    have h100_sqrt : 100 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) := by
      rw [hp_9_16_eq]
      exact mul_le_mul_of_nonneg_right hp_1_16 (Real.sqrt_nonneg _)
    have hHg_R : (H_g : ℝ) ≤ 3 * Real.sqrt (p : ℝ) + 1 := by
      have : (H_g : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast hHg_le_H1
      linarith only [this, hH_le_3sqrt]
    have hfl := Nat.lt_floor_add_one ((p : ℝ) ^ (9 / 16 : ℝ))
    have hR : (H_g : ℝ) < (K₁ : ℝ) := by
      linarith only [hHg_R, h25_sqrt, h100_sqrt, hfl]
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
  -- Piece 2: Boundary |S_hyp - S_scaled| ≤ (ε / 4) * H
  set S_hyp := ∑ d ∈ Finset.Icc 1 D_g',
    ((Chebyshev.psi ((U_g / d : ℕ) : ℝ) -
        Chebyshev.psi ((max K₁ (L_g / d) : ℕ) : ℝ)) -
      (H_g : ℝ) / (d : ℝ))
  have hboundary_abs : |S_hyp - S_scaled| ≤ (ε / 4 : ℝ) * (H : ℝ) := by
    have h1 := abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t124
      (θ := 13 / 23) (by norm_num) (by norm_num) (by omega : 1 ≤ 1)
      hLg_ge1 hLg_le_Ug hUg_le_2Lg hK1_pos hHg_lt_K1 hEg_ge1 (by norm_num : (1 : ℝ) ≤ 46)
      hHg_le_46_sqrt hK1_le_rpowLg
    have h_exp_eq : (1 / 2 - (1 - (13 / 23 : ℝ)) / 2 : ℝ) = 1 / 2 - (5 / 23 : ℝ) := by norm_num
    rw [h_exp_eq] at h1
    have hLg_rpow_eq : (L_g : ℝ) ^ (1 / 2 - (5 / 23 : ℝ) : ℝ) =
        Real.sqrt (L_g : ℝ) / (L_g : ℝ) ^ (5 / 23 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hLg_pos]
    have hsqrt_le : Real.sqrt (L_g : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hLg_le_p_R
    have hp_div_le : (p : ℝ) / 211 ≤ (L_g : ℝ) := by linarith only [hp_le_211_Lg]
    have hLg_523_ge : ((p : ℝ) / 211) ^ (5 / 23 : ℝ) ≤ (L_g : ℝ) ^ (5 / 23 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_div_le (by norm_num)
    have hp_523_div_eq : ((p : ℝ) / 211) ^ (5 / 23 : ℝ) =
        (p : ℝ) ^ (5 / 23 : ℝ) / (211 : ℝ) ^ (5 / 23 : ℝ) :=
      Real.div_rpow hp_pos.le (by norm_num) _
    have h211_523_le : (211 : ℝ) ^ (5 / 23 : ℝ) ≤ 211 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 211)
        (by norm_num : (5 / 23 : ℝ) ≤ 1)
    have h211_523_pos : (0 : ℝ) < (211 : ℝ) ^ (5 / 23 : ℝ) := by positivity
    have hLg_523_pos : 0 < (L_g : ℝ) ^ (5 / 23 : ℝ) := Real.rpow_pos_of_pos hLg_pos _
    have hC_div : (4 * 46 / (1 - (13 / 23 : ℝ))) / (L_g : ℝ) ^ (5 / 23 : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hLg_523_pos]
      have h184_le : 4 * (46 : ℝ) / (1 - (13 / 23 : ℝ)) ≤ 200 / (10 / 23 : ℝ) := by norm_num
      have h200_le : 200 / (10 / 23 : ℝ) ≤ (ε / 2) * (L_g : ℝ) ^ (5 / 23 : ℝ) := by
        have ha : (400 / (ε * (10 / 23 : ℝ))) * (211 : ℝ) ^ (5 / 23 : ℝ) ≤ (p : ℝ) ^ (5 / 23 : ℝ) := by
          have hb : (400 / (ε * (10 / 23 : ℝ))) * (211 : ℝ) ^ (5 / 23 : ℝ) ≤
              (400 / (ε * (10 / 23 : ℝ))) * 211 :=
            mul_le_mul_of_nonneg_left h211_523_le (by positivity)
          exact hb.trans hp_5_23
        have hc : 400 / (ε * (10 / 23 : ℝ)) ≤ ((p : ℝ) / 211) ^ (5 / 23 : ℝ) := by
          rw [hp_523_div_eq, le_div_iff₀ h211_523_pos]
          exact ha
        calc 200 / (10 / 23 : ℝ)
            = (ε / 2) * (400 / (ε * (10 / 23 : ℝ))) := by
              field_simp [hε.ne']
              ring
          _ ≤ (ε / 2) * ((p : ℝ) / 211) ^ (5 / 23 : ℝ) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ ≤ (ε / 2) * (L_g : ℝ) ^ (5 / 23 : ℝ) :=
              mul_le_mul_of_nonneg_left hLg_523_ge (by positivity)
      linarith only [h184_le, h200_le]
    have h2 : (4 * 46 / (1 - (13 / 23 : ℝ))) * (L_g : ℝ) ^ (1 / 2 - (5 / 23 : ℝ) : ℝ) ≤
        (ε / 2 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hLg_rpow_eq, mul_div_assoc']
      calc ((4 * 46 / (1 - (13 / 23 : ℝ))) * Real.sqrt (L_g : ℝ)) / (L_g : ℝ) ^ (5 / 23 : ℝ)
          = ((4 * 46 / (1 - (13 / 23 : ℝ))) / (L_g : ℝ) ^ (5 / 23 : ℝ)) * Real.sqrt (L_g : ℝ) := by ring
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
    have hUg_rpow : (U_g : ℝ) ^ (3677 / 7360 : ℝ) ≤ 2 * (p : ℝ) ^ (3677 / 7360 : ℝ) := by
      have h1 : (U_g : ℝ) ^ (3677 / 7360 : ℝ) ≤ (2 * (L_g : ℝ)) ^ (3677 / 7360 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hUg_le_2Lg) (by norm_num)
      have h2 : (2 * (L_g : ℝ)) ^ (3677 / 7360 : ℝ) =
          (2 : ℝ) ^ (3677 / 7360 : ℝ) * (L_g : ℝ) ^ (3677 / 7360 : ℝ) :=
        Real.mul_rpow (by norm_num) hLg_pos.le
      have h3 : (2 : ℝ) ^ (3677 / 7360 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3677 / 7360 : ℝ) ≤ 1)
      have h4 : (L_g : ℝ) ^ (3677 / 7360 : ℝ) ≤ (p : ℝ) ^ (3677 / 7360 : ℝ) :=
        Real.rpow_le_rpow hLg_pos.le hLg_le_p_R (by norm_num)
      calc (U_g : ℝ) ^ (3677 / 7360 : ℝ)
          ≤ (2 : ℝ) ^ (3677 / 7360 : ℝ) * (L_g : ℝ) ^ (3677 / 7360 : ℝ) := by linarith only [h1, h2]
        _ ≤ 2 * (p : ℝ) ^ (3677 / 7360 : ℝ) :=
            mul_le_mul h3 h4 (Real.rpow_nonneg hLg_pos.le _) (by norm_num)
    have hLg_rpow : (L_g : ℝ) ^ (3677 / 7360 : ℝ) ≤ (p : ℝ) ^ (3677 / 7360 : ℝ) :=
      Real.rpow_le_rpow hLg_pos.le hLg_le_p_R (by norm_num)
    have hFg_le_3C : |F_g| ≤ 3 * C * (p : ℝ) ^ (3677 / 7360 : ℝ) := by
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
        _ ≤ C * (U_g : ℝ) ^ (3677 / 7360 : ℝ) + C * (L_g : ℝ) ^ (3677 / 7360 : ℝ) :=
            add_le_add hbd_U hbd_L
        _ ≤ C * (2 * (p : ℝ) ^ (3677 / 7360 : ℝ)) + C * (p : ℝ) ^ (3677 / 7360 : ℝ) := by
            gcongr
        _ = 3 * C * (p : ℝ) ^ (3677 / 7360 : ℝ) := by ring
    have hp_rpow_eq : (p : ℝ) ^ (3677 / 7360 : ℝ) = Real.sqrt (p : ℝ) / (p : ℝ) ^ (3 / 7360 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
      congr 1
      norm_num
    have hp_delta_pos : 0 < (p : ℝ) ^ (3 / 7360 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have h3C_div : 3 * C / (p : ℝ) ^ (3 / 7360 : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hp_delta_pos]
      calc 3 * C = (ε / 4) * (12 * C / ε) := by field_simp [hε.ne']; ring
        _ ≤ (ε / 4) * (p : ℝ) ^ (3 / 7360 : ℝ) := mul_le_mul_of_nonneg_left hp_3_7360 (by positivity)
    have hfinal1 : 3 * C * (p : ℝ) ^ (3677 / 7360 : ℝ) ≤ (ε / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hp_rpow_eq, mul_div_assoc']
      calc (3 * C * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (3 / 7360 : ℝ)
          = (3 * C / (p : ℝ) ^ (3 / 7360 : ℝ)) * Real.sqrt (p : ℝ) := by ring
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

/-- **T124.2 (`20.24×` Scale-Compressed Unscaled `K₁ = ⌊p_n^{9/16}⌋` Zero-Collar `Wheel-210` `(9 / 10) * H` Gateway)**:
Uses `D₁ = p_n / ⌊p_n^{9/16}⌋` (`826` instead of `16,735` at `p_n = 4,652,353`) with zero collar and zero Brun–Titchmarsh. -/
theorem exists_unscaled_wheel210_nine_sixteenths_zeroCollar_gateway_of_thirteen_twenty_thirds
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (13 / 23 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (3677 / 7360 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ (Finset.Icc 11
          (nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ)))).filter
            (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ := exists_unconditional_nine_sixteenths_cofactor_gateway
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp_7_32_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (7 / 32 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 32)).comp hp_atTop
  have hp_1_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (1 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hp_atTop
  have hp_7_16_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (7 / 16 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp hp_atTop
  have hev_bd : ∀ᶠ n in Filter.atTop,
      (625 : ℝ) ≤ (nthPrime n : ℝ) ∧
      (240 : ℝ) / (7 / 16 : ℝ) ≤ (nthPrime n : ℝ) ^ (7 / 32 : ℝ) ∧
      (100 : ℝ) ≤ (nthPrime n : ℝ) ^ (1 / 16 : ℝ) ∧
      (3 : ℝ) ≤ (nthPrime n : ℝ) ^ (7 / 16 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 625).and
      ((hp_7_32_atTop.eventually_ge_atTop (240 / (7 / 16 : ℝ))).and
        ((hp_1_16_atTop.eventually_ge_atTop 100).and
          (hp_7_16_atTop.eventually_ge_atTop 3)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_bd
  have hev_g : ∀ᶠ n in Filter.atTop,
      ∀ g ∈ (210 : ℕ).divisors.erase 1,
        |∑ e ∈ Finset.Icc 1
            ((nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ))) / g),
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / ((g * e : ℕ) : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / ((g * e : ℕ) : ℝ)))| ≤
          (1 / 640 : ℝ) * (andricaSpan n : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro g hg
    have hg_mem : g ∈ (210 : ℕ).divisors := Finset.mem_of_mem_erase hg
    have hg_lo : 1 ≤ g := Nat.pos_of_mem_divisors hg_mem
    have hg_hi : g ≤ 210 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors hg_mem)
    obtain ⟨Ng, hNg⟩ := exists_unscaled_scaled_interval_chebyshevPsiRemainder_abs_sum_le
      hsingle hg_lo hg_hi (by norm_num : (0 : ℝ) < 1 / 640)
    exact Filter.eventually_atTop.mpr ⟨Ng, hNg⟩
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev_g
  refine ⟨max N₁ (max N₂ N₃), fun n hn hwheel ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rcases hN₂ n hn₂ with ⟨hp_625, hp_7_32, hp_1_16, hp_7_16⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (9 / 16 : ℝ))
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
  -- Step 3: Bridge Icc 2 (U / K₁) vs Icc 2 D₁ via T118.4a (exists_unconditional_nine_sixteenths_cofactor_gateway)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp_625
  have hp_ge_625 : 625 ≤ p := by exact_mod_cast hp_625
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
  have hsqrt_ge_25 : 25 ≤ Real.sqrt (p : ℝ) := by
    have : (25 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith only [hp_625]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)] using Real.sqrt_le_sqrt this
  have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    linarith only [hH_bounds.2, hsqrt_ge_25]
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hp_625]
  have hK1_pos : 0 < K₁ :=
    Nat.floor_pos.mpr (Real.one_le_rpow hp_ge1 (by norm_num))
  have hK1_le_rpowp : (K₁ : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hH_lt_K1 : H < K₁ := by
    have hp_9_16_eq : (p : ℝ) ^ (9 / 16 : ℝ) = (p : ℝ) ^ (1 / 16 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
      norm_num
    have h100_sqrt : 100 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) := by
      rw [hp_9_16_eq]
      exact mul_le_mul_of_nonneg_right hp_1_16 (Real.sqrt_nonneg _)
    have hfl := Nat.lt_floor_add_one ((p : ℝ) ^ (9 / 16 : ℝ))
    have hR : (H : ℝ) < (K₁ : ℝ) := by
      linarith only [hH_le_3sqrt, hsqrt_ge_25, h100_sqrt, hfl]
    exact Nat.cast_lt.mp hR
  have hK1_le_p : K₁ ≤ p := by
    have : (p : ℝ) ^ (9 / 16 : ℝ) ≤ (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num : (9 / 16 : ℝ) ≤ 1)
    exact_mod_cast hK1_le_rpowp.trans this
  have hU_le_2p : U ≤ 2 * p := by
    have hH_le_p : H ≤ p := le_trans hH_lt_K1.le hK1_le_p
    omega
  have h2_le_D1 : 2 ≤ D₁ := by
    have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
    have h1 : (p : ℝ) ^ (7 / 16 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) := by
      have ha : (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK1_pos_R hK1_le_rpowp
      have hb : (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) = (p : ℝ) ^ (7 / 16 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith only [ha, hb]
    have h3 : (3 : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) :=
      (le_div_iff₀ hK1_pos_R).mp (by linarith only [hp_7_16, h1])
    have h3_nat : 3 * K₁ ≤ p := by exact_mod_cast h3
    have h3_le : 3 ≤ D₁ := (Nat.le_div_iff_mul_le hK1_pos).mpr (by linarith only [h3_nat])
    omega
  have hbd_cof := abs_cofactor_Icc_sub_chebyshevPsiRemainder_le_t124
    (θ := 9 / 16) (by norm_num) (by norm_num) (by decide : 1 ≤ 2)
    (by omega : 1 ≤ p) hp_le_U hU_le_2p hK1_pos
    (by rw [show U - p = H from by omega]; exact hH_lt_K1) h2_le_D1
    (by norm_num : (1 : ℝ) ≤ 3)
    (by rw [show U - p = H from by omega]; exact hH_le_3sqrt) hK1_le_rpowp
  have h12_le : (4 * 3 / (1 - (9 / 16 : ℝ))) * (p : ℝ) ^ (1 / 2 - (1 - (9 / 16 : ℝ)) / 2 : ℝ) ≤
      (1 / 40 : ℝ) * (H : ℝ) := by
    have hexp_eq : (1 / 2 - (1 - (9 / 16 : ℝ)) / 2 : ℝ) = 1 / 2 - (7 / 32 : ℝ) := by norm_num
    rw [hexp_eq]
    have hp_rpow_eq : (p : ℝ) ^ (1 / 2 - (7 / 32 : ℝ) : ℝ) =
        Real.sqrt (p : ℝ) / (p : ℝ) ^ (7 / 32 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hp_pos]
    have hp_η_pos : 0 < (p : ℝ) ^ (7 / 32 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hdiv : (4 * 3 / (1 - (9 / 16 : ℝ))) / (p : ℝ) ^ (7 / 32 : ℝ) ≤ 1 / 20 := by
      rw [div_le_iff₀ hp_η_pos]
      calc (4 * (3 : ℝ) / (1 - (9 / 16 : ℝ)))
          = (1 / 20 : ℝ) * (240 / (7 / 16 : ℝ)) := by norm_num
        _ ≤ (1 / 20 : ℝ) * (p : ℝ) ^ (7 / 32 : ℝ) := mul_le_mul_of_nonneg_left hp_7_32 (by norm_num)
    have h1 : (4 * 3 / (1 - (9 / 16 : ℝ))) * (p : ℝ) ^ (1 / 2 - (7 / 32 : ℝ) : ℝ) ≤
        (1 / 20 : ℝ) * Real.sqrt (p : ℝ) := by
      rw [hp_rpow_eq, mul_div_assoc']
      calc ((4 * 3 / (1 - (9 / 16 : ℝ))) * Real.sqrt (p : ℝ)) / (p : ℝ) ^ (7 / 32 : ℝ)
          = ((4 * 3 / (1 - (9 / 16 : ℝ))) / (p : ℝ) ^ (7 / 32 : ℝ)) * Real.sqrt (p : ℝ) := by ring
        _ ≤ (1 / 20 : ℝ) * Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
    have h2 : (1 / 20 : ℝ) * Real.sqrt (p : ℝ) ≤ (1 / 40 : ℝ) * (H : ℝ) := by
      have := mul_le_mul_of_nonneg_left hH_bounds.1.le (by norm_num : (0 : ℝ) ≤ 1 / 40)
      linarith only [this]
    exact h1.trans h2
  have hcof_le :
      (∑ d ∈ Finset.Icc 2 (U / K₁),
        ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max K₁ (p / d) : ℕ) : ℝ)) -
          (H : ℝ) / (d : ℝ))) ≤
        (19 / 20 : ℝ) * (H : ℝ) := by
    have hupp := (abs_le.mp hbd_cof).2
    have hU_sub : U - p = H := by omega
    rw [hU_sub] at hupp
    linarith only [hupp, h12_le, hIcc2_D1_le]
  exact hN₁ n hn₁ hcof_le

/-- **T124.3 (`20.24×` Scale-Compressed Unscaled `K₁ = ⌊p_n^{9/16}⌋` Full-Octave Fejér-Tapered `Wheel-210` `(7 / 10) * H` Gateway)**:
Combines `T124.2` with `T121.2`–`T121.3` on `D₁ = p_n / ⌊p_n^{9/16}⌋`. -/
theorem exists_unscaled_wheel210_nine_sixteenths_octaveTapered_gateway_of_thirteen_twenty_thirds
    (hsingle : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ K : ℕ, (K : ℝ) ≤ (X : ℝ) ^ (13 / 23 : ℝ) →
        |∑ k ∈ Finset.Icc 2 K,
          ArithmeticFunction.vonMangoldt k * (Int.fract ((X : ℝ) / (k : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (3677 / 7360 : ℝ)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let D₁ := nthPrime n / Nat.floor ((nthPrime n : ℝ) ^ (9 / 16 : ℝ))
      (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d *
          (chebyshevPsiRemainder ((counterexampleUpper n : ℝ) / (d : ℝ)) -
            chebyshevPsiRemainder ((nthPrime n : ℝ) / (d : ℝ)))) ≤
        (7 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₁, hN₁⟩ :=
    exists_unscaled_wheel210_nine_sixteenths_zeroCollar_gateway_of_thirteen_twenty_thirds hsingle
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hrpow7_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ) ^ (7 / 16 : ℝ))
        Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp hp_atTop
  have hev : ∀ᶠ n in Filter.atTop,
      (16 : ℝ) ≤ (nthPrime n : ℝ) ∧
        (3000 : ℝ) ≤ (nthPrime n : ℝ) ^ (7 / 16 : ℝ) :=
    (hp_atTop.eventually_ge_atTop 16).and (hrpow7_atTop.eventually_ge_atTop 3000)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ N₂, fun n hn htap ↦ ?_⟩
  rcases hN₂ n (le_trans (le_max_right N₁ N₂) hn) with ⟨hp16, hp3000⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set K₁ := Nat.floor ((p : ℝ) ^ (9 / 16 : ℝ))
  set D₁ := p / K₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp16]
  have hK1_pos : 0 < K₁ :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by linarith only [hp16]) (by norm_num))
  have hK1_pos_R : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1_pos
  have hK1_le : (K₁ : ℝ) ≤ (p : ℝ) ^ (9 / 16 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hp_pos.le _)
  have hD1_ge_3000 : 3000 ≤ D₁ := by
    have h1 : (p : ℝ) ^ (7 / 16 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) := by
      have ha : (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) ≤ (p : ℝ) / (K₁ : ℝ) :=
        div_le_div_of_nonneg_left hp_pos.le hK1_pos_R hK1_le
      have hb : (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) = (p : ℝ) ^ (7 / 16 : ℝ) := by
        rw [show (p : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) =
            (p : ℝ) ^ (1 : ℝ) / (p : ℝ) ^ (9 / 16 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      linarith only [ha, hb]
    have h2 : (3000 : ℝ) * (K₁ : ℝ) ≤ (p : ℝ) :=
      (le_div_iff₀ hK1_pos_R).mp (le_trans hp3000 h1)
    have h2_nat : 3000 * K₁ ≤ p := by exact_mod_cast h2
    exact (Nat.le_div_iff_mul_le hK1_pos).mpr (by linarith only [h2_nat])
  have hD1_ge1 : 1 ≤ D₁ := by omega
  have hU_eq : U = p + H := by
    dsimp only [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hp_le_U : p ≤ U := by omega
  have hU_sub : U - p = H := by omega
  have hw_one : ∀ d ∈ (Finset.Icc 11 D₁).filter (fun d ↦ Nat.Coprime d 210),
      andricaOctaveTaperWeight D₁ d = 1 := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    unfold andricaOctaveTaperWeight
    split_ifs <;> first | rfl | omega
  have hw_Ioc : ∀ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
      andricaOctaveTaperWeight D₁ d = (2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
    unfold andricaOctaveTaperWeight
    split_ifs <;> first | omega | rfl
  have hw_nn : ∀ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
      0 ≤ andricaOctaveTaperWeight D₁ d := by
    intro d hd
    rw [hw_Ioc d hd]
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD1_ge1
    have hd_le : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hd.1.2
    exact div_nonneg (by linarith only [hd_le]) hD1_pos.le
  have hmain := sum_filtered_chebyshevPsiRemainder_diff_le_weighted_add_harmonic
    (fun d ↦ Nat.Coprime d 210) hp_le_U (by omega : 1 ≤ 11) (by omega : 11 ≤ D₁ + 1)
    (by omega : D₁ ≤ 2 * D₁) (andricaOctaveTaperWeight D₁) hw_one hw_nn
  have hharm_eq :
      (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d / (d : ℝ)) =
      ∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        (((2 * (D₁ : ℝ) - (d : ℝ)) / (D₁ : ℝ)) / (d : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hw_Ioc d hd]
  have hharm_le :
      (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
        andricaOctaveTaperWeight D₁ d / (d : ℝ)) ≤ 1 / 5 := by
    rw [hharm_eq]
    have h1 := sum_wheel210_octaveTaper_div_Ioc_le hD1_ge1
    have h3000_R : (3000 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD1_ge_3000
    have h65_le : 65 / (D₁ : ℝ) ≤ 65 / 3000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3000_R
    linarith only [h1, h65_le]
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have hsharp :
      (∑ d ∈ (Finset.Icc 11 D₁).filter (fun d ↦ Nat.Coprime d 210),
        (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
          chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) ≤
        (9 / 10 : ℝ) * (H : ℝ) := by
    rw [hU_sub] at hmain
    have hmul :
        (H : ℝ) *
          (∑ d ∈ (Finset.Ioc D₁ (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
            andricaOctaveTaperWeight D₁ d / (d : ℝ)) ≤
          (H : ℝ) * (1 / 5) :=
      mul_le_mul_of_nonneg_left hharm_le hH_nn
    have htap' :
        (∑ d ∈ (Finset.Icc 11 (2 * D₁)).filter (fun d ↦ Nat.Coprime d 210),
          andricaOctaveTaperWeight D₁ d *
            (chebyshevPsiRemainder ((U : ℝ) / (d : ℝ)) -
              chebyshevPsiRemainder ((p : ℝ) / (d : ℝ)))) ≤
          (7 / 10 : ℝ) * (H : ℝ) := htap
    linarith only [hmain, hmul, htap']
  exact hN₁ n (le_trans (le_max_left N₁ N₂) hn) hsharp

end Andrica
