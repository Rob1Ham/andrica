import Andrica.CenteredCofactorGateway

/-!
# Task `T85` — Exact Fractional-Part Hyperbola Identity & Sharp `(9 / 10) * H` Centered Cofactor Gateway (`3P`)

Isolated Neon proof task (`Andrica/Tasks/T85_SharpCenteredFractionalGateway.lean`).
Read `Andrica/DirichletHyperbola.lean` (`sum_log_Ioc_eq_dirichlet_hyperbola_psi`,
`counterexample_dirichlet_hyperbola_psi`) and `Andrica/CenteredCofactorGateway.lean` (`T58`:
`sum_Ioc_one_log_bounds`, `mertens_add_harmonic_of_psi_bound`, `exists_centered_cofactor_gateway_of_rh`) first!

Eliminates the `ψ(D) ≈ 0.50 H` loss of `T45c` / `T58` by retaining the exact von Mangoldt fractional-part sum
`andricaVonMangoldtFracSum n = ∑_{k=2}^D Λ(k) * ((U_n % k : ℝ) - (p_n % k : ℝ)) / k` (`max |F_Λ|/H = 0.0458`
unconditionally across `[4M, 10M]`), upgrading `CenteredCofactorGateway` (`Gateway 3I`) from `(2 / 5) * H = 0.40 H`
all the way to **`(9 / 10) * H = 0.90 H`** (**Endgame Gateway 3P**)!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Exact symmetric-hyperbola von Mangoldt fractional-part sum
`F_Λ(n) = ∑_{k=2}^{⌊√U_n⌋} Λ(k) * ((U_n % k) - (p_n % k)) / k`. -/
noncomputable def andricaVonMangoldtFracSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
    ArithmeticFunction.vonMangoldt k *
      ((((counterexampleUpper n % k : ℕ) : ℝ) - ((nthPrime n % k : ℕ) : ℝ)) / (k : ℝ))

/-- **T85.1 (Exact Fractional-Part Symmetric Dirichlet Hyperbola Identity on `counterexampleInterval n`)**:
For every `n : ℕ`, `∑_{k=2}^D Λ(k) * ((U_n / k) - (p_n / k)) = H * ∑_{k=2}^D Λ(k)/k - F_Λ(n)`, yielding
an exact `ψ`-free-of-`ψ(D)` decomposition of `∑_{m ∈ I_n} log m`. -/
theorem counterexample_dirichlet_hyperbola_exact_frac_psi (n : ℕ) :
    let p := nthPrime n
    let U := counterexampleUpper n
    let D := Nat.sqrt U
    (∑ m ∈ counterexampleInterval n, Real.log (m : ℝ)) =
      (Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ)) +
      (∑ d ∈ Finset.Icc 2 D,
        (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) +
      (andricaSpan n : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
      andricaVonMangoldtFracSum n := by
  dsimp only
  set p := nthPrime n
  set U := counterexampleUpper n
  set D := Nat.sqrt U
  set H := andricaSpan n
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hUp_real : (U : ℝ) - (p : ℝ) = (H : ℝ) := by
    have h : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
    linarith
  have hk_sum :
      (∑ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ))) =
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
        andricaVonMangoldtFracSum n := by
    have hterm : ∀ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ)) =
          (H : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            ArithmeticFunction.vonMangoldt k *
              ((((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hU_dm : (k : ℝ) * ((U / k : ℕ) : ℝ) + ((U % k : ℕ) : ℝ) = (U : ℝ) := by
        exact_mod_cast Nat.div_add_mod U k
      have hp_dm : (k : ℝ) * ((p / k : ℕ) : ℝ) + ((p % k : ℕ) : ℝ) = (p : ℝ) := by
        exact_mod_cast Nat.div_add_mod p k
      have hdiff : ((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ) =
          (H : ℝ) / (k : ℝ) - ((((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ)) := by
        field_simp [hk_ne]
        linarith
      rw [hdiff]
      ring
    calc
      (∑ k ∈ Finset.Icc 2 D,
          ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ)))
        = ∑ k ∈ Finset.Icc 2 D,
            ((H : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
              ArithmeticFunction.vonMangoldt k *
                ((((U % k : ℕ) : ℝ) - ((p % k : ℕ) : ℝ)) / (k : ℝ))) :=
          Finset.sum_congr rfl hterm
      _ = (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) -
            andricaVonMangoldtFracSum n := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
  have hid := counterexample_dirichlet_hyperbola_psi n
  linarith

private lemma psi_sub_psi_le_three_log_sq_of_not_andricaAt {n : ℕ} (hnot : ¬ AndricaAt n) :
    Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ) ≤
      3 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_pos : 1 ≤ H := by
    unfold H andricaSpan
    omega
  have hp_le_U1 : p ≤ U - 1 := by omega
  have hU1_le_U : U - 1 ≤ U := Nat.sub_le U 1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU_ge3 : 3 ≤ U := by omega
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hno_primes_U : Chebyshev.theta (U : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hnot_lt : ¬ Chebyshev.theta (p : ℝ) <
        Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      fun hlt ↦ hnot ((andricaAt_iff_theta_lt_sq n).mpr hlt)
    have hfloor : Chebyshev.theta ((Real.sqrt (p : ℝ) + 1) ^ 2) = Chebyshev.theta (U : ℝ) := by
      rw [Chebyshev.theta_eq_theta_coe_floor]
      rfl
    have hle1 : Chebyshev.theta (U : ℝ) ≤ Chebyshev.theta (p : ℝ) := by
      rw [← hfloor]
      exact not_lt.mp hnot_lt
    have hle2 : Chebyshev.theta (p : ℝ) ≤ Chebyshev.theta (U : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast (by omega : p ≤ U))
    linarith
  have hno_primes_U1 : Chebyshev.theta ((U - 1 : ℕ) : ℝ) = Chebyshev.theta (p : ℝ) := by
    have hle1 : Chebyshev.theta ((U - 1 : ℕ) : ℝ) ≤ Chebyshev.theta (U : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hU1_le_U)
    have hle2 : Chebyshev.theta (p : ℝ) ≤ Chebyshev.theta ((U - 1 : ℕ) : ℝ) :=
      Chebyshev.theta_mono (by exact_mod_cast hp_le_U1)
    linarith
  have hgap : ((U - 1 : ℕ) : ℝ) - (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hU1_sub : ((U - 1 : ℕ) : ℝ) - (p : ℝ) = (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
      have hnat : U - 1 = p + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := by
        have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
        omega
      have hreal : ((U - 1 : ℕ) : ℝ) = (p : ℝ) + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hU1_sub]
    exact Nat.floor_le (by positivity)
  have hpsi_U1 :
      Chebyshev.psi ((U - 1 : ℕ) : ℝ) - Chebyshev.psi (p : ℝ) ≤
        2 * (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 :=
    (psi_sub_psi_le_two_log_sq_of_primeFree
      (by exact_mod_cast hp2) (by exact_mod_cast hp_le_U1) hgap hno_primes_U1).2
  have hlog_U1_le : Real.log ((U - 1 : ℕ) : ℝ) ≤ Real.log (U : ℝ) := by
    have hU1_pos : (0 : ℝ) < ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U - 1)
    exact Real.log_le_log hU1_pos (by exact_mod_cast hU1_le_U)
  have hlog_U1_nn : 0 ≤ Real.log ((U - 1 : ℕ) : ℝ) := by
    have hU1_ge1 : (1 : ℝ) ≤ ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ U - 1)
    exact Real.log_nonneg hU1_ge1
  have hlog_sq_mono : (Real.log ((U - 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (U : ℝ)) ^ 2 := by
    gcongr
  have hpsi_step :
      Chebyshev.psi (U : ℝ) - Chebyshev.psi ((U - 1 : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt U := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
    have hsub : Finset.Ioc 0 (U - 1) ⊆ Finset.Ioc 0 U := Finset.Ioc_subset_Ioc_right hU1_le_U
    have hsdiff : Finset.Ioc 0 U \ Finset.Ioc 0 (U - 1) = {U} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
      omega
    have hsum := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
    rw [hsdiff, Finset.sum_singleton] at hsum
    linarith
  have hΛ_le : ArithmeticFunction.vonMangoldt U ≤ Real.log (U : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have h1_le_logU : 1 ≤ Real.log (U : ℝ) := by
    have he_le_3 : Real.exp 1 ≤ (3 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have he_le_U : Real.exp 1 ≤ (U : ℝ) := le_trans he_le_3 (by exact_mod_cast hU_ge3)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (U : ℝ) := Real.log_le_log (Real.exp_pos 1) he_le_U
  have hlogU_le_sq : Real.log (U : ℝ) ≤ (Real.log (U : ℝ)) ^ 2 := by
    nlinarith
  linarith

private lemma norm_logDeriv_entireL_one_three_quarters_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
        ((((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt (5 + |t|) := by
  let r : ℝ := 5 / 4
  let R : ℝ := 11 / 8
  have hr : (0 : ℝ) ≤ r := by norm_num
  have hrR : r < R := by norm_num
  let C : ℝ := 12 * (4 * (R + r) / (R - r) ^ 2)
  have hC : 0 ≤ C := by dsimp [C, R, r]; norm_num
  refine ⟨C, hC, fun t ↦ ?_⟩
  let c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  let z : ℂ := ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hc : 1 / 2 + R ≤ c.re := by
    have hcre : c.re = 2 := by simp [c]
    dsimp [R]; linarith
  have hz : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : z - c = ((-(5 / 4 : ℝ) : ℝ) : ℂ) := by
      simp [z, c]; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [r]; norm_num
  have hhalf : ∀ w ∈ Metric.ball c R, 1 / 2 < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : |w.re - 2| < R := by
      have h1 := Complex.abs_re_le_norm (w - c)
      simpa [c] using h1.trans_lt hw
    dsimp [R] at hre
    linarith [(abs_lt.mp hre).1]
  have hne : ∀ w ∈ Metric.ball c R, entireL (1 : DirichletCharacter ℂ 1) w ≠ 0 :=
    fun w hw ↦ entireL_one_ne_zero_of_rh hRH (hhalf w hw)
  have hf : DifferentiableOn ℂ (entireL (1 : DirichletCharacter ℂ 1)) (Metric.ball c R) :=
    (differentiable_entireL 1).differentiableOn
  have hR_pos : 0 < R := by dsimp [R]; norm_num
  obtain ⟨g, hg_diff, hgc, hg_exp, hg_deriv⟩ := exists_holomorphic_log_on_ball hR_pos hf hne
  let M : ℝ := 33 * (5 + |t|) ^ 2
  have hM : ∀ w ∈ Metric.ball c R, ‖entireL (1 : DirichletCharacter ℂ 1) w‖ ≤ M := by
    intro w hw
    have hw_re : 1 / 16 ≤ w.re := by
      linarith [hhalf w hw]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hc_norm : ‖c‖ ≤ 2 + |t| := by
      calc ‖(2 : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 2 + |t| := by
            rw [Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
    have hw_norm : ‖w‖ + 1 ≤ 5 + |t| := by
      have htri : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - c) c
      dsimp [R] at hw
      linarith
    have h_ent := norm_entireL_one_le_of_re_ge hw_re
    have h0 : 0 ≤ ‖w‖ + 1 := by positivity
    calc ‖entireL (1 : DirichletCharacter ℂ 1) w‖
        ≤ 33 * (‖w‖ + 1) ^ 2 := h_ent
      _ ≤ 33 * (5 + |t|) ^ 2 := by gcongr
  have hc_ball : c ∈ Metric.ball c R := Metric.mem_ball_self hR_pos
  have hlow : (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) c‖ :=
    half_le_norm_entireL_one_vertical_two t
  have hc_pos : 0 < ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := by linarith
  have hM_ge : ‖entireL (1 : DirichletCharacter ℂ 1) c‖ ≤ M := hM c hc_ball
  have hratio_ge : 1 ≤ M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := (one_le_div hc_pos).mpr hM_ge
  have hratio_pos : 0 < M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := zero_lt_one.trans_le hratio_ge
  have hA : 0 ≤ Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := Real.log_nonneg hratio_ge
  have hre : ∀ w ∈ Metric.ball c R,
      (g w - g c).re ≤ Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := by
    intro w hw
    rw [hgc, sub_zero, Real.le_log_iff_exp_le hratio_pos, ← Complex.norm_exp, hg_exp w hw,
      norm_div]
    exact div_le_div_of_nonneg_right (hM w hw) hc_pos.le
  have hz_ball : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hz
  have hbound := norm_deriv_le_borelCaratheodory hr hrR hA hg_diff hre hz
  rw [hg_deriv z hz_ball] at hbound
  have harg_le : M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ ≤ (9 * (5 + |t|)) ^ 2 := by
    calc M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖
        ≤ M / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (by dsimp [M]; positivity) (by positivity) hlow
      _ = 66 * (5 + |t|) ^ 2 := by dsimp [M]; ring
      _ ≤ 81 * (5 + |t|) ^ 2 := by nlinarith [sq_nonneg (5 + |t|)]
      _ = (9 * (5 + |t|)) ^ 2 := by ring
  have hlog_le : Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) ≤ 12 * Real.sqrt (5 + |t|) := by
    have ha : 0 < 9 * (5 + |t|) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (9 * (5 + |t|)) := Real.sqrt_pos.mpr ha
    have h1 : Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) ≤
        Real.log ((9 * (5 + |t|)) ^ 2) := Real.log_le_log hratio_pos harg_le
    have h2 : Real.log ((9 * (5 + |t|)) ^ 2) = 2 * Real.log (9 * (5 + |t|)) := by
      rw [Real.log_pow]; norm_num
    have h3 : Real.log (9 * (5 + |t|)) = 2 * Real.log (Real.sqrt (9 * (5 + |t|))) := by
      conv_lhs => rw [← Real.sq_sqrt ha.le]
      rw [Real.log_pow]; norm_num
    have h4 : Real.log (Real.sqrt (9 * (5 + |t|))) ≤ Real.sqrt (9 * (5 + |t|)) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have h5 : Real.sqrt (9 * (5 + |t|)) = 3 * Real.sqrt (5 + |t|) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hfac_nn : 0 ≤ 4 * (R + r) / (R - r) ^ 2 := by positivity
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z‖
      ≤ 4 * (R + r) / (R - r) ^ 2 * Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := by
        refine hbound.trans_eq ?_; ring
    _ ≤ 4 * (R + r) / (R - r) ^ 2 * (12 * Real.sqrt (5 + |t|)) :=
        mul_le_mul_of_nonneg_left hlog_le hfac_nn
    _ = C * Real.sqrt (5 + |t|) := by dsimp [C]; ring

private lemma intervalIntegral_one_add_abs_rpow_neg_three_halves_le_four {T : ℝ} (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, (1 + |t|) ^ (-(3 / 2 : ℝ))) ≤ 4 := by
  let g : ℝ → ℝ := fun t ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hg_cont : Continuous g :=
    (continuous_const.add continuous_abs).rpow_const fun t ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)))
  change (∫ t : ℝ in (-T)..T, g t) ≤ 4
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (-T) 0) (hg_cont.intervalIntegrable 0 T)]
  have hneg : (∫ t : ℝ in (-T)..0, g t) = ∫ t : ℝ in (0 : ℝ)..T, g t := by
    have h1 : (∫ t : ℝ in (-T)..0, g t) = ∫ t : ℝ in (0 : ℝ)..T, g (-t) := by
      rw [intervalIntegral.integral_comp_neg]
      simp
    rw [h1]
    refine intervalIntegral.integral_congr fun t _ ↦ by simp [g]
  have hpos : (∫ t : ℝ in (0 : ℝ)..T, g t) ≤ 2 := by
    have hcongr : (∫ t : ℝ in (0 : ℝ)..T, g t) =
        ∫ t : ℝ in (0 : ℝ)..T, (t + 1) ^ (-(3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      simp [g, abs_of_nonneg ht.1, add_comm]
    have h0not : (0 : ℝ) ∉ Set.uIcc 1 (T + 1) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro hmem
      linarith [hmem.1]
    rw [hcongr, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ))) 1,
      zero_add, integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
    have hpow_nn : 0 ≤ (T + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have h1 : (T + 1) ^ (-(3 / 2 : ℝ) + 1) = (T + 1) ^ (-(1 / 2 : ℝ)) := by norm_num
    have h2 : (1 : ℝ) ^ (-(3 / 2 : ℝ) + 1) = 1 := by norm_num
    have h3 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h1, h2, h3]
    linarith
  linarith

private lemma norm_smoothedPerronIntegrand_three_quarters_le
    (hRH : RiemannHypothesis) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ y : ℝ, 1 ≤ y → ∀ t : ℝ,
      ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
        (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K₀ * y ^ ((7 : ℝ) / 4) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hlogDeriv⟩ := norm_logDeriv_entireL_one_three_quarters_of_rh hRH
  refine ⟨C * 8 * Real.sqrt 5, by positivity, fun y hy t ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let s : ℂ := ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hy_pow : ‖(y : ℂ) ^ (s + 1)‖ = y ^ ((7 : ℝ) / 4) := by
    have hs1_re : (s + 1).re = 7 / 4 := by simp [s]; norm_num
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hs1_re]
  have hs_sq : (3 / 4 : ℝ) ^ 2 + t ^ 2 = ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s, pow_two]
  have hs1_ge : ‖s‖ ≤ ‖s + 1‖ := by
    have hsq : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      have h1 : ‖s‖ ^ 2 = (3 / 4 : ℝ) ^ 2 + t ^ 2 := hs_sq.symm
      have h2 : ‖s + 1‖ ^ 2 = (3 / 4 + 1 : ℝ) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [s, pow_two]
      rw [h1, h2]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1))).mp hsq
  have hden_ge : (3 / 4 : ℝ) ^ 2 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul]
    calc (3 / 4 : ℝ) ^ 2 + t ^ 2
        = ‖s‖ ^ 2 := hs_sq
      _ = ‖s‖ * ‖s‖ := sq ‖s‖
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs1_ge (norm_nonneg s)
  have hden_pos : 0 < (3 / 4 : ℝ) ^ 2 + t ^ 2 := by positivity
  have hquad : (1 + |t|) ^ 2 ≤ 8 * ((3 / 4 : ℝ) ^ 2 + t ^ 2) := by
    have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 1)]
    have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
    rw [sq_abs] at h3
    nlinarith
  have hinv_den : (‖s * (s + 1)‖)⁻¹ ≤ 8 * (1 + |t|) ^ (-2 : ℝ) := by
    have h1 : (‖s * (s + 1)‖)⁻¹ ≤ ((3 / 4 : ℝ) ^ 2 + t ^ 2)⁻¹ := inv_anti₀ hden_pos hden_ge
    have h2 : ((3 / 4 : ℝ) ^ 2 + t ^ 2)⁻¹ ≤ 8 * ((1 + |t|) ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hden_pos]
      calc (1 : ℝ) = (1 + |t|) ^ 2 * ((1 + |t|) ^ 2)⁻¹ := by field_simp
        _ ≤ (8 * ((3 / 4 : ℝ) ^ 2 + t ^ 2)) * ((1 + |t|) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hquad (by positivity)
        _ = 8 * ((1 + |t|) ^ 2)⁻¹ * ((3 / 4 : ℝ) ^ 2 + t ^ 2) := by ring
    have h3 : ((1 + |t|) ^ 2)⁻¹ = (1 + |t|) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    exact h1.trans (h3 ▸ h2)
  have hsqrt_le : Real.sqrt (5 + |t|) ≤ Real.sqrt 5 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have hle : 5 + |t| ≤ 5 * (1 + |t|) := by linarith [abs_nonneg t]
    calc Real.sqrt (5 + |t|)
        ≤ Real.sqrt (5 * (1 + |t|)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 5 * Real.sqrt (1 + |t|) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 5 * (1 + |t|) ^ (1 / 2 : ℝ) := by nth_rw 2 [Real.sqrt_eq_rpow]
  have hker_le : ‖(y : ℂ) ^ (s + 1) / (s * (s + 1))‖ ≤
      y ^ ((7 : ℝ) / 4) * (8 * (1 + |t|) ^ (-2 : ℝ)) := by
    rw [norm_div, div_eq_mul_inv, hy_pow]
    exact mul_le_mul_of_nonneg_left hinv_den (by positivity)
  change ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) *
      ((y : ℂ) ^ (s + 1) / (s * (s + 1)))‖ ≤ _
  rw [norm_mul, norm_neg]
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ * ‖(y : ℂ) ^ (s + 1) / (s * (s + 1))‖
      ≤ (C * Real.sqrt (5 + |t|)) * (y ^ ((7 : ℝ) / 4) * (8 * (1 + |t|) ^ (-2 : ℝ))) :=
        mul_le_mul (hlogDeriv t) hker_le (norm_nonneg _) (by positivity)
    _ ≤ (C * (Real.sqrt 5 * (1 + |t|) ^ (1 / 2 : ℝ))) *
          (y ^ ((7 : ℝ) / 4) * (8 * (1 + |t|) ^ (-2 : ℝ))) := by gcongr
    _ = C * 8 * Real.sqrt 5 * y ^ ((7 : ℝ) / 4) *
          ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
    _ = C * 8 * Real.sqrt 5 * y ^ ((7 : ℝ) / 4) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add (by positivity : 0 < 1 + |t|)]
        norm_num

private lemma abs_psiOne_sub_shifted_sq_le_of_pt_bnd
    (hRH : RiemannHypothesis) {K₀ y : ℝ} (hK₀ : 0 ≤ K₀) (hy : 1 ≤ y)
    (h_pt : ∀ t : ℝ,
      ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
        (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K₀ * y ^ ((7 : ℝ) / 4) * (1 + |t|) ^ (-(3 / 2 : ℝ))) :
    |psiOne y - (y - 1) ^ 2 / 2| ≤ 4 * K₀ * y ^ ((7 : ℝ) / 4) := by
  have hg_cont : Continuous (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    (continuous_const.add continuous_abs).rpow_const fun t ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)))
  have hpi_le : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hnorm : ‖(1 / (2 * Real.pi) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by linarith
      rw [show (1 / (2 * Real.pi) : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [hnorm]
    exact inv_le_one_of_one_le₀ h2pi
  have h_int_bnd : ∀ T : ℝ, 0 ≤ T →
      ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in (-T)..T,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
              (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        4 * K₀ * y ^ ((7 : ℝ) / 4) := by
    intro T hT
    have h_tail := intervalIntegral_one_add_abs_rpow_neg_three_halves_le_four hT
    have hi : IntervalIntegrable
        (fun t : ℝ ↦ K₀ * y ^ ((7 : ℝ) / 4) * (1 + |t|) ^ (-(3 / 2 : ℝ)))
        MeasureTheory.volume (-T) T :=
      (hg_cont.const_mul (K₀ * y ^ ((7 : ℝ) / 4))).intervalIntegrable (-T) T
    have hbound_int : ‖∫ t : ℝ in (-T)..T,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
          (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        4 * K₀ * y ^ ((7 : ℝ) / 4) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
        (Filter.Eventually.of_forall fun t _ ↦ h_pt t) hi
      rw [intervalIntegral.integral_const_mul] at hle
      have hmul : K₀ * y ^ ((7 : ℝ) / 4) * ∫ t : ℝ in (-T)..T, (1 + |t|) ^ (-(3 / 2 : ℝ)) ≤
          K₀ * y ^ ((7 : ℝ) / 4) * 4 :=
        mul_le_mul_of_nonneg_left h_tail (by positivity)
      exact hle.trans (hmul.trans_eq (by ring))
    rw [norm_mul]
    calc ‖(1 / (2 * Real.pi) : ℂ)‖ *
          ‖∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
                (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 1 * (4 * K₀ * y ^ ((7 : ℝ) / 4)) :=
          mul_le_mul hpi_le hbound_int (norm_nonneg _) (by positivity)
      _ = 4 * K₀ * y ^ ((7 : ℝ) / 4) := one_mul _
  have htend := tendsto_intervalIntegral_smoothedPerron_of_rh hRH hy
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 2)
  have hnorm_tend : Filter.Tendsto
      (fun T : ℝ ↦ ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
            (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      Filter.atTop
      (nhds ‖((psiOne y - (y - 1) ^ 2 / 2 : ℝ) : ℂ)‖) :=
    htend.norm
  have hnorm_eq : ‖((psiOne y - (y - 1) ^ 2 / 2 : ℝ) : ℂ)‖ =
      |psiOne y - (y - 1) ^ 2 / 2| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_eq]
  exact le_of_tendsto hnorm_tend
    (Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ h_int_bnd T hT⟩)

private lemma exists_abs_psiOne_sub_half_sq_seven_fourths_of_rh (hRH : RiemannHypothesis) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 1 ≤ y →
      |psiOne y - y ^ 2 / 2| ≤ B * y ^ ((7 : ℝ) / 4) := by
  obtain ⟨K₀, hK₀, h_pt⟩ := norm_smoothedPerronIntegrand_three_quarters_le hRH
  refine ⟨4 * K₀ + 2, by positivity, fun y hy ↦ ?_⟩
  have hlim_le := abs_psiOne_sub_shifted_sq_le_of_pt_bnd hRH hK₀ hy (h_pt y hy)
  have hy_le_rpow : y ≤ y ^ ((7 : ℝ) / 4) := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ ((7 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have hquad_diff : |(y - 1) ^ 2 / 2 - y ^ 2 / 2| ≤ 2 * y ^ ((7 : ℝ) / 4) := by
    have hid : (y - 1) ^ 2 / 2 - y ^ 2 / 2 = -(y - 1 / 2) := by ring
    rw [hid, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  have htri : |psiOne y - y ^ 2 / 2| ≤
      |psiOne y - (y - 1) ^ 2 / 2| + |(y - 1) ^ 2 / 2 - y ^ 2 / 2| := by
    have hid : psiOne y - y ^ 2 / 2 =
        (psiOne y - (y - 1) ^ 2 / 2) + ((y - 1) ^ 2 / 2 - y ^ 2 / 2) := by ring
    rw [hid]
    exact abs_add_le _ _
  calc |psiOne y - y ^ 2 / 2|
      ≤ 4 * K₀ * y ^ ((7 : ℝ) / 4) + 2 * y ^ ((7 : ℝ) / 4) := by
        linarith only [hlim_le, hquad_diff, htri]
    _ = (4 * K₀ + 2) * y ^ ((7 : ℝ) / 4) := by ring

private lemma exists_abs_psi_sub_self_seven_eighths_of_rh (hRH : RiemannHypothesis) :
    ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C_ψ * x ^ ((7 : ℝ) / 8) := by
  obtain ⟨B, hB, hpsi1⟩ := exists_abs_psiOne_sub_half_sq_seven_fourths_of_rh hRH
  refine ⟨max (5 * B + 1 / 2) 1536, by positivity, fun x hx2 ↦ ?_⟩
  rcases lt_or_ge x 256 with hx_lt | hx_ge
  · have hx_nn : 0 ≤ x := by linarith
    have hpsi_nn : 0 ≤ Chebyshev.psi x := by
      unfold Chebyshev.psi
      exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hpsi_le : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
      Chebyshev.psi_le_const_mul_self hx_nn
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have h1 : Chebyshev.psi x ≤ 6 * x := by nlinarith
    have habs : |Chebyshev.psi x - x| ≤ 1536 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hx_rpow : 1 ≤ x ^ ((7 : ℝ) / 8) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hC : 1536 ≤ max (5 * B + 1 / 2) 1536 := le_max_right _ _
    calc |Chebyshev.psi x - x| ≤ 1536 := habs
      _ = 1536 * 1 := by ring
      _ ≤ max (5 * B + 1 / 2) 1536 * x ^ ((7 : ℝ) / 8) := by gcongr
  · have hx_pos : 0 < x := by linarith
    let h : ℝ := x ^ ((7 : ℝ) / 8)
    have hh : 0 < h := Real.rpow_pos_of_pos hx_pos _
    have hh_pow8 : h ^ 8 = x ^ 7 := by
      dsimp [h]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    have hh_le_half : h ≤ x / 2 := by
      have hpow : (2 * h) ^ 8 ≤ x ^ 8 := by
        calc (2 * h) ^ 8 = 256 * h ^ 8 := by ring
          _ = 256 * x ^ 7 := by rw [hh_pow8]
          _ ≤ x * x ^ 7 := mul_le_mul_of_nonneg_right hx_ge (by positivity)
          _ = x ^ 8 := by ring
      have h2h : 2 * h ≤ x :=
        (pow_le_pow_iff_left₀ (by positivity) hx_pos.le (by norm_num : 8 ≠ 0)).mp hpow
      linarith
    have h1_sub : 1 ≤ x - h := by linarith
    have h1_x : 1 ≤ x := by linarith
    have h1_add : 1 ≤ x + h := by linarith
    have h_sub_rpow : (x - h) ^ ((7 : ℝ) / 4) ≤ x ^ ((7 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2_rpow : (2 : ℝ) ^ ((7 : ℝ) / 4) ≤ 4 := by
      have hsq : ((2 : ℝ) ^ ((7 : ℝ) / 4)) ^ 4 ≤ 4 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hsq
    have h_add_rpow : (x + h) ^ ((7 : ℝ) / 4) ≤ 4 * x ^ ((7 : ℝ) / 4) := by
      have hle2x : x + h ≤ 2 * x := by linarith
      calc (x + h) ^ ((7 : ℝ) / 4)
          ≤ (2 * x) ^ ((7 : ℝ) / 4) := Real.rpow_le_rpow (by linarith) hle2x (by norm_num)
        _ = (2 : ℝ) ^ ((7 : ℝ) / 4) * x ^ ((7 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) hx_pos.le
        _ ≤ 4 * x ^ ((7 : ℝ) / 4) := mul_le_mul_of_nonneg_right h2_rpow (by positivity)
    have h_rpow_div : x ^ ((7 : ℝ) / 4) / h = x ^ ((7 : ℝ) / 8) := by
      dsimp [h]
      rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
      norm_num
    have hE_add := abs_le.mp (hpsi1 (x + h) h1_add)
    have hE_x := abs_le.mp (hpsi1 x h1_x)
    have hE_sub := abs_le.mp (hpsi1 (x - h) h1_sub)
    have hfwd := psi_le_psiOne_forward_diff x hh
    have hbwd := psiOne_backward_diff_le_psi x hh
    have h_upper : Chebyshev.psi x - x ≤ (5 * B + 1 / 2) * x ^ ((7 : ℝ) / 8) := by
      have h1 : Chebyshev.psi x - x ≤
          h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        have hid : (psiOne (x + h) - psiOne x) / h - x =
            h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
          field_simp [hh.ne']; ring
        linarith
      have hnum : (psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2) ≤
          5 * B * x ^ ((7 : ℝ) / 4) := by
        have hB1 : B * (x + h) ^ ((7 : ℝ) / 4) ≤ 4 * B * x ^ ((7 : ℝ) / 4) := by
          calc B * (x + h) ^ ((7 : ℝ) / 4)
              ≤ B * (4 * x ^ ((7 : ℝ) / 4)) := mul_le_mul_of_nonneg_left h_add_rpow hB
            _ = 4 * B * x ^ ((7 : ℝ) / 4) := by ring
        linarith
      have hdiv : ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
          5 * B * x ^ ((7 : ℝ) / 8) := by
        calc ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h
            ≤ (5 * B * x ^ ((7 : ℝ) / 4)) / h := div_le_div_of_nonneg_right hnum hh.le
          _ = 5 * B * (x ^ ((7 : ℝ) / 4) / h) := by ring
          _ = 5 * B * x ^ ((7 : ℝ) / 8) := by rw [h_rpow_div]
      calc Chebyshev.psi x - x
          ≤ h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := h1
        _ ≤ (1 / 2) * x ^ ((7 : ℝ) / 8) + 5 * B * x ^ ((7 : ℝ) / 8) := by
            dsimp [h] at hdiv ⊢; linarith
        _ = (5 * B + 1 / 2) * x ^ ((7 : ℝ) / 8) := by ring
    have h_lower : x - Chebyshev.psi x ≤ (5 * B + 1 / 2) * x ^ ((7 : ℝ) / 8) := by
      have h1 : x - Chebyshev.psi x ≤
          h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        have hid : x - (psiOne x - psiOne (x - h)) / h =
            h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
          field_simp [hh.ne']; ring
        linarith
      have hnum : (psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2) ≤
          5 * B * x ^ ((7 : ℝ) / 4) := by
        have hB1 : B * (x - h) ^ ((7 : ℝ) / 4) ≤ B * x ^ ((7 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left h_sub_rpow hB
        have hBx_nn : 0 ≤ B * x ^ ((7 : ℝ) / 4) := mul_nonneg hB (by positivity)
        linarith
      have hdiv : ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
          5 * B * x ^ ((7 : ℝ) / 8) := by
        calc ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h
            ≤ (5 * B * x ^ ((7 : ℝ) / 4)) / h := div_le_div_of_nonneg_right hnum hh.le
          _ = 5 * B * (x ^ ((7 : ℝ) / 4) / h) := by ring
          _ = 5 * B * x ^ ((7 : ℝ) / 8) := by rw [h_rpow_div]
      calc x - Chebyshev.psi x
          ≤ h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := h1
        _ ≤ (1 / 2) * x ^ ((7 : ℝ) / 8) + 5 * B * x ^ ((7 : ℝ) / 8) := by
            dsimp [h] at hdiv ⊢; linarith
        _ = (5 * B + 1 / 2) * x ^ ((7 : ℝ) / 8) := by ring
    have habs : |Chebyshev.psi x - x| ≤ (5 * B + 1 / 2) * x ^ ((7 : ℝ) / 8) :=
      abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩
    have hC : 5 * B + 1 / 2 ≤ max (5 * B + 1 / 2) 1536 := le_max_left _ _
    exact habs.trans (mul_le_mul_of_nonneg_right hC (by positivity))

private lemma sum_rpow_neg_seven_eighths_Icc_le (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, (d : ℝ) ^ (-(7 / 8 : ℝ))) ≤ 8 * (D : ℝ) ^ (1 / 8 : ℝ) := by
  induction D with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk_ne
    · norm_num
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    let a : ℝ := (k : ℝ) ^ (1 / 8 : ℝ)
    let b : ℝ := ((k + 1 : ℕ) : ℝ) ^ (1 / 8 : ℝ)
    have ha_nn : 0 ≤ a := Real.rpow_nonneg hk_pos.le _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos k) _
    have hab : a ≤ b := Real.rpow_le_rpow hk_pos.le (by push_cast; linarith) (by norm_num)
    have ha8 : a ^ 8 = (k : ℝ) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    have hb8 : b ^ 8 = ((k + 1 : ℕ) : ℝ) := by
      dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hdiff8 : b ^ 8 - a ^ 8 =
        (b - a) * (b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
          b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7) := by ring
    have h1_eq : (1 : ℝ) = b ^ 8 - a ^ 8 := by
      rw [hb8, ha8]; push_cast; ring
    have hsum_le : b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
        b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7 ≤ 8 * b ^ 7 := by
      have h6 : b ^ 6 * a ≤ b ^ 7 := by nlinarith [pow_nonneg hb_pos.le 6]
      have h5 : b ^ 5 * a ^ 2 ≤ b ^ 7 := by
        have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
        nlinarith [pow_nonneg hb_pos.le 5]
      have h4 : b ^ 4 * a ^ 3 ≤ b ^ 7 := by
        have h3 : a ^ 3 ≤ b ^ 3 := by gcongr
        nlinarith [pow_nonneg hb_pos.le 4]
      have h3 : b ^ 3 * a ^ 4 ≤ b ^ 7 := by
        have h4' : a ^ 4 ≤ b ^ 4 := by gcongr
        nlinarith [pow_nonneg hb_pos.le 3]
      have h2 : b ^ 2 * a ^ 5 ≤ b ^ 7 := by
        have h5' : a ^ 5 ≤ b ^ 5 := by gcongr
        nlinarith [pow_nonneg hb_pos.le 2]
      have h1 : b * a ^ 6 ≤ b ^ 7 := by
        have h6' : a ^ 6 ≤ b ^ 6 := by gcongr
        nlinarith
      have h0 : a ^ 7 ≤ b ^ 7 := by gcongr
      linarith
    have hmul_le : 1 ≤ (b - a) * (8 * b ^ 7) := by
      have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
      calc (1 : ℝ) = b ^ 8 - a ^ 8 := h1_eq
        _ = (b - a) * (b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
              b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7) := hdiff8
        _ ≤ (b - a) * (8 * b ^ 7) := mul_le_mul_of_nonneg_left hsum_le hba_nn
    have hb7_eq : ((k + 1 : ℕ) : ℝ) ^ (-(7 / 8 : ℝ)) = (b ^ 7)⁻¹ := by
      dsimp [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
      norm_num
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-(7 / 8 : ℝ)) ≤ 8 * (b - a) := by
      rw [hb7_eq, inv_eq_one_div, div_le_iff₀ (pow_pos hb_pos 7)]
      linarith
    dsimp [b] at hstep ⊢
    push_cast at ih hstep ⊢
    linarith

private lemma sum_inv_Icc_le_two_sqrt (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ)) ≤ 2 * Real.sqrt (D : ℝ) := by
  induction D with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk_ne
    · norm_num
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
    have hdiff : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
        (2 * Real.sqrt ((k : ℝ) + 1)) ≥ 1 := by
      have hsq : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 := Real.sq_sqrt hk1_pos.le
        have h2 := Real.sq_sqrt hk_pos.le
        nlinarith
      nlinarith [sub_nonneg.mpr hsqrt_le]
    have hinv_le : 1 / ((k : ℝ) + 1) ≤
        2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      have hle_sqrt : 1 / ((k : ℝ) + 1) ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
        have h1 : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
          have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
          have h2 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq hk1_pos.le] at h2
        exact one_div_le_one_div_of_le hsqrt_pos h1
      have hdiv : 1 / Real.sqrt ((k : ℝ) + 1) ≤
          2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
        rw [div_le_iff₀ hsqrt_pos]
        linarith
      exact hle_sqrt.trans hdiv
    push_cast at ih ⊢
    linarith

private lemma mertens_add_harmonic_of_psi_seven_eighths {C_ψ : ℝ} (hCψ : 0 ≤ C_ψ)
    (hPsi : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C_ψ * x ^ ((7 : ℝ) / 8)) :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ D : ℕ, 4 ≤ D →
        |(∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) -
            (2 * Real.log (D : ℝ) - 1)| ≤
          C_M * (D : ℝ) ^ (-(1 / 8 : ℝ)) := by
  refine ⟨11 * C_ψ + 218, by positivity, fun D hD ↦ ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by linarith
  have hD2_ge2 : 2 ≤ D ^ 2 := by nlinarith
  have hIoc_bnds := sum_Ioc_one_log_bounds hD2_ge2
  have hlogD_gt1 : 1 < Real.log (D : ℝ) := by
    have hexp : Real.exp 1 < (D : ℝ) := Real.exp_one_lt_d9.trans (by linarith)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
  have hlogD_le_rpow : Real.log (D : ℝ) ≤ 8 * (D : ℝ) ^ (1 / 8 : ℝ) := by
    have hD8_pos : 0 < (D : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hD_pos _
    have h1 : Real.log (D : ℝ) = 8 * Real.log ((D : ℝ) ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hD_pos]; ring
    have h2 : Real.log ((D : ℝ) ^ (1 / 8 : ℝ)) ≤ (D : ℝ) ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hD8_pos
    linarith
  have hD_le_158 : (D : ℝ) ≤ (D : ℝ) ^ ((15 : ℝ) / 8) := by
    calc (D : ℝ) = (D : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (D : ℝ) ^ ((15 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
  have hD78_le_158 : (D : ℝ) ^ ((7 : ℝ) / 8) ≤ (D : ℝ) ^ ((15 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
  have hD74_le_158 : (D : ℝ) ^ ((7 : ℝ) / 4) ≤ (D : ℝ) ^ ((15 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
  have hD14_le_158 : (D : ℝ) ^ ((1 : ℝ) / 4) ≤ (D : ℝ) ^ ((15 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
  have hD98_le_158 : (D : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 8) ≤ (D : ℝ) ^ ((15 : ℝ) / 8) := by
    have h1 : (D : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 8) = (D : ℝ) ^ ((9 : ℝ) / 8) := by
      nth_rw 1 [← Real.rpow_one (D : ℝ)]
      rw [← Real.rpow_add hD_pos]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
  have hD138_le_158 : (D : ℝ) * Real.sqrt (D : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 8) ≤ (D : ℝ) ^ ((15 : ℝ) / 8) := by
    have h1 : (D : ℝ) * Real.sqrt (D : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 8) = (D : ℝ) ^ ((13 : ℝ) / 8) := by
      nth_rw 1 [← Real.rpow_one (D : ℝ)]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
  have hIoc_err :
      |(∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) -
          (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1)| ≤ 192 * (D : ℝ) ^ ((15 : ℝ) / 8) := by
    push_cast at hIoc_bnds
    have hlogD2 : Real.log ((D : ℝ) ^ 2) = 2 * Real.log (D : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [hlogD2] at hIoc_bnds
    have h3 : 3 * (Real.log (D : ℝ)) ^ 2 ≤ 192 * (D : ℝ) ^ ((15 : ℝ) / 8) := by
      have hsq : (Real.log (D : ℝ)) ^ 2 ≤ (8 * (D : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by gcongr
      have hpow : ((D : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (D : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
      linarith
    have hlog_le_sq : Real.log (D : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 := by nlinarith
    have h1_le_sq : 1 ≤ (Real.log (D : ℝ)) ^ 2 := by nlinarith
    rw [abs_le]
    constructor <;> linarith [hIoc_bnds.1, hIoc_bnds.2]
  have hIoc_split :
      (∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) =
        (∑ m ∈ Finset.Ioc 1 D, Real.log (m : ℝ)) +
          (∑ m ∈ Finset.Ioc D (D ^ 2), Real.log (m : ℝ)) := by
    have hsub : Finset.Ioc 1 D ⊆ Finset.Ioc 1 (D ^ 2) :=
      Finset.Ioc_subset_Ioc_right (by nlinarith)
    have hsdiff : Finset.Ioc 1 (D ^ 2) \ Finset.Ioc 1 D = Finset.Ioc D (D ^ 2) := by
      ext m; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega
    have hsum := Finset.sum_sdiff (f := fun m : ℕ ↦ Real.log (m : ℝ)) hsub
    rw [hsdiff] at hsum
    linarith
  have hDp : Nat.sqrt (D ^ 2) = D := by rw [sq, Nat.sqrt_eq]
  have hhyp := sum_log_Ioc_eq_dirichlet_hyperbola_psi
    (p := D) (U := D ^ 2) (by omega) (by nlinarith) (by rw [hDp])
  rw [hDp] at hhyp
  set S_1 : ℝ := ∑ m ∈ Finset.Ioc 1 D, Real.log (m : ℝ)
  set S_top : ℝ := Chebyshev.psi ((D ^ 2 : ℕ) : ℝ) - Chebyshev.psi (D : ℝ)
  set S_hi : ℝ := ∑ d ∈ Finset.Icc 2 D,
    (Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - Chebyshev.psi ((max D (D / d) : ℕ) : ℝ))
  set S_lo : ℝ := ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k * ((D ^ 2 / k : ℕ) : ℝ)
  set S_lo_D : ℝ := ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k * ((D / k : ℕ) : ℝ)
  have hhyp_split :
      (∑ m ∈ Finset.Ioc D (D ^ 2), Real.log (m : ℝ)) =
        S_top + S_hi + S_lo - S_lo_D := by
    have hsplit :
        (∑ k ∈ Finset.Icc 2 D,
          ArithmeticFunction.vonMangoldt k * (((D ^ 2 / k : ℕ) : ℝ) - ((D / k : ℕ) : ℝ))) =
        S_lo - S_lo_D := by
      dsimp [S_lo, S_lo_D]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hhyp, hsplit]
    ring
  have hS1_bnd : |S_1| ≤ 8 * (D : ℝ) ^ ((15 : ℝ) / 8) := by
    have hnn : 0 ≤ S_1 := Finset.sum_nonneg fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hle : S_1 ≤ (D : ℝ) * Real.log (D : ℝ) := by
      calc S_1 ≤ ∑ _m ∈ Finset.Ioc 1 D, Real.log (D : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [Finset.mem_Ioc] at hm
            exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm.2)
        _ = ((Finset.Ioc 1 D).card : ℝ) * Real.log (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * Real.log (D : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hlogD_pos.le
            rw [Nat.card_Ioc]
            exact_mod_cast (by omega : D - 1 ≤ D)
    rw [abs_of_nonneg hnn]
    calc S_1 ≤ (D : ℝ) * Real.log (D : ℝ) := hle
      _ ≤ (D : ℝ) * (8 * (D : ℝ) ^ ((1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hlogD_le_rpow hD_pos.le
      _ = 8 * ((D : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 8)) := by ring
      _ ≤ 8 * (D : ℝ) ^ ((15 : ℝ) / 8) := by gcongr
  have hSloD_bnd : |S_lo_D| ≤ 16 * (D : ℝ) ^ ((15 : ℝ) / 8) := by
    have hnn : 0 ≤ S_lo_D := Finset.sum_nonneg fun k _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hle : S_lo_D ≤ (D : ℝ) * Real.log (D : ℝ) * (2 * Real.sqrt (D : ℝ)) := by
      have hterm : ∀ k ∈ Finset.Icc 2 D,
          ArithmeticFunction.vonMangoldt k * ((D / k : ℕ) : ℝ) ≤
            (D : ℝ) * Real.log (D : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hΛ : ArithmeticFunction.vonMangoldt k ≤ Real.log (D : ℝ) :=
          (ArithmeticFunction.vonMangoldt_le_log).trans
            (Real.log_le_log hk_pos (by exact_mod_cast hkD))
        have hdiv : ((D / k : ℕ) : ℝ) ≤ (D : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le D k : (D / k) * k ≤ D)
        calc ArithmeticFunction.vonMangoldt k * ((D / k : ℕ) : ℝ)
            ≤ Real.log (D : ℝ) * ((D : ℝ) / (k : ℝ)) :=
              mul_le_mul hΛ hdiv (Nat.cast_nonneg _) hlogD_pos.le
          _ = (D : ℝ) * Real.log (D : ℝ) * ((1 : ℝ) / (k : ℝ)) := by ring
      calc S_lo_D ≤ ∑ k ∈ Finset.Icc 2 D, (D : ℝ) * Real.log (D : ℝ) * ((1 : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (D : ℝ) * Real.log (D : ℝ) * ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (k : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (D : ℝ) * Real.log (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
            intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        _ ≤ (D : ℝ) * Real.log (D : ℝ) * (2 * Real.sqrt (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_two_sqrt D) (by positivity)
    rw [abs_of_nonneg hnn]
    calc S_lo_D ≤ (D : ℝ) * Real.log (D : ℝ) * (2 * Real.sqrt (D : ℝ)) := hle
      _ ≤ (D : ℝ) * (8 * (D : ℝ) ^ ((1 : ℝ) / 8)) * (2 * Real.sqrt (D : ℝ)) := by gcongr
      _ = 16 * ((D : ℝ) * Real.sqrt (D : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 8)) := by ring
      _ ≤ 16 * (D : ℝ) ^ ((15 : ℝ) / 8) := by gcongr
  have hpsiD_bnd : |Chebyshev.psi (D : ℝ) - (D : ℝ)| ≤ C_ψ * (D : ℝ) ^ ((7 : ℝ) / 8) :=
    hPsi (D : ℝ) (by linarith)
  have hpsiD_le : Chebyshev.psi (D : ℝ) ≤ (D : ℝ) + C_ψ * (D : ℝ) ^ ((7 : ℝ) / 8) := by
    linarith [(abs_le.mp hpsiD_bnd).2]
  have hSlo_bnd :
      |S_lo - (D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)| ≤
        (1 + C_ψ) * (D : ℝ) ^ ((15 : ℝ) / 8) := by
    have hdiff_eq :
        S_lo - (D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) =
          ∑ k ∈ Finset.Icc 2 D,
            ArithmeticFunction.vonMangoldt k * (((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ)) := by
      dsimp [S_lo]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff_eq]
    have hterm_le : ∀ k ∈ Finset.Icc 2 D,
        ‖ArithmeticFunction.vonMangoldt k * (((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ))‖ ≤
          ArithmeticFunction.vonMangoldt k := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hfl_upper : ((D ^ 2 / k : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (D ^ 2) k : (D ^ 2 / k) * k ≤ D ^ 2)
      have hfl_lower : (D : ℝ) ^ 2 / (k : ℝ) - 1 ≤ ((D ^ 2 / k : ℕ) : ℝ) := by
        have hdm : k * (D ^ 2 / k) + D ^ 2 % k = D ^ 2 := Nat.div_add_mod (D ^ 2) k
        have hmod : D ^ 2 % k < k := Nat.mod_lt (D ^ 2) (by omega)
        have hle_nat : D ^ 2 ≤ (D ^ 2 / k) * k + k := by nlinarith
        have hle_real : (D : ℝ) ^ 2 ≤ ((D ^ 2 / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast hle_nat
        rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; linarith
      have habs : |((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_mul_of_nonneg_left habs ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_one _)
    have hsum_abs := (norm_sum_le (Finset.Icc 2 D) _).trans (Finset.sum_le_sum hterm_le)
    rw [Real.norm_eq_abs] at hsum_abs
    have hpsiD_ge : ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k ≤ Chebyshev.psi (D : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega
    calc |∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k * (((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ))|
        ≤ (D : ℝ) + C_ψ * (D : ℝ) ^ ((7 : ℝ) / 8) := hsum_abs.trans (hpsiD_ge.trans hpsiD_le)
      _ ≤ (D : ℝ) ^ ((15 : ℝ) / 8) + C_ψ * (D : ℝ) ^ ((15 : ℝ) / 8) := by gcongr
      _ = (1 + C_ψ) * (D : ℝ) ^ ((15 : ℝ) / 8) := by ring
  have hShi_eq :
      S_hi = ∑ d ∈ Finset.Icc 2 D, (Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - Chebyshev.psi (D : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hmax : max D (D / d) = D := max_eq_left (Nat.div_le_self D d)
    rw [hmax]
  have hStop_hi_bnd :
      |(S_top + S_hi) - (D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)| ≤
        (10 * C_ψ + 1) * (D : ℝ) ^ ((15 : ℝ) / 8) := by
    have hcard : ((Finset.Icc 2 D).card : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : 2 ≤ D + 1)]
      push_cast; ring
    have hid :
        (S_top + S_hi) - (D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) =
          (Chebyshev.psi ((D ^ 2 : ℕ) : ℝ) - ((D ^ 2 : ℕ) : ℝ)) -
            (D : ℝ) * (Chebyshev.psi (D : ℝ) - (D : ℝ)) +
            ∑ d ∈ Finset.Icc 2 D,
              ((Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
                (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ))) := by
      have hsum_d :
          (∑ d ∈ Finset.Icc 2 D,
              ((Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
                (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)))) =
            (∑ d ∈ Finset.Icc 2 D, Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ)) -
              ∑ d ∈ Finset.Icc 2 D, (D : ℝ) ^ 2 / (d : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      have hcongr :
          ∑ d ∈ Finset.Icc 2 D, (D : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ)) =
            ∑ d ∈ Finset.Icc 2 D, (D : ℝ) ^ 2 / (d : ℝ) :=
        Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hsum_d, hShi_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        Finset.mul_sum, hcongr]
      dsimp [S_top]
      push_cast
      ring
    rw [hid]
    have hD2_bnd : |Chebyshev.psi ((D ^ 2 : ℕ) : ℝ) - ((D ^ 2 : ℕ) : ℝ)| ≤
        C_ψ * (D : ℝ) ^ ((7 : ℝ) / 4) := by
      have h1 := hPsi ((D ^ 2 : ℕ) : ℝ) (by exact_mod_cast hD2_ge2)
      have hpow : (((D ^ 2 : ℕ) : ℝ)) ^ ((7 : ℝ) / 8) = (D : ℝ) ^ ((7 : ℝ) / 4) := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
        norm_num
      rwa [hpow] at h1
    have hDmul_bnd : |(D : ℝ) * (Chebyshev.psi (D : ℝ) - (D : ℝ))| ≤ C_ψ * (D : ℝ) ^ ((15 : ℝ) / 8) := by
      rw [abs_mul, abs_of_nonneg hD_pos.le]
      calc (D : ℝ) * |Chebyshev.psi (D : ℝ) - (D : ℝ)|
          ≤ (D : ℝ) * (C_ψ * (D : ℝ) ^ ((7 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hpsiD_bnd hD_pos.le
        _ = C_ψ * ((D : ℝ) * (D : ℝ) ^ ((7 : ℝ) / 8)) := by ring
        _ = C_ψ * (D : ℝ) ^ ((15 : ℝ) / 8) := by
            nth_rw 1 [← Real.rpow_one (D : ℝ)]
            rw [← Real.rpow_add hD_pos]; norm_num
    have hsum_term : ∀ d ∈ Finset.Icc 2 D,
        ‖(Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
            (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ))‖ ≤
          C_ψ * (D : ℝ) ^ ((7 : ℝ) / 4) * (d : ℝ) ^ (-(7 / 8 : ℝ)) + 1 := by
      intro d hd
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hdiv_ge_D : D ≤ D ^ 2 / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by nlinarith)
      have hdiv_ge2 : (2 : ℝ) ≤ ((D ^ 2 / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ D ^ 2 / d)
      have hdiv_le : ((D ^ 2 / d : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (D ^ 2) d : (D ^ 2 / d) * d ≤ D ^ 2)
      have hfl_lower : (D : ℝ) ^ 2 / (d : ℝ) - 1 ≤ ((D ^ 2 / d : ℕ) : ℝ) := by
        have hdm : d * (D ^ 2 / d) + D ^ 2 % d = D ^ 2 := Nat.div_add_mod (D ^ 2) d
        have hmod : D ^ 2 % d < d := Nat.mod_lt (D ^ 2) (by omega)
        have hle_nat : D ^ 2 ≤ (D ^ 2 / d) * d + d := by nlinarith
        have hle_real : (D : ℝ) ^ 2 ≤ ((D ^ 2 / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hle_nat
        rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]; linarith
      have hfl_abs : |((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hpsi_y := hPsi ((D ^ 2 / d : ℕ) : ℝ) hdiv_ge2
      have hy_rpow : (((D ^ 2 / d : ℕ) : ℝ)) ^ ((7 : ℝ) / 8) ≤
          (D : ℝ) ^ ((7 : ℝ) / 4) * (d : ℝ) ^ (-(7 / 8 : ℝ)) := by
        calc (((D ^ 2 / d : ℕ) : ℝ)) ^ ((7 : ℝ) / 8)
            ≤ ((D : ℝ) ^ 2 / (d : ℝ)) ^ ((7 : ℝ) / 8) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by norm_num)
          _ = ((D : ℝ) ^ 2 * (d : ℝ)⁻¹) ^ ((7 : ℝ) / 8) := by rw [div_eq_mul_inv]
          _ = ((D : ℝ) ^ 2) ^ ((7 : ℝ) / 8) * ((d : ℝ)⁻¹) ^ ((7 : ℝ) / 8) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (D : ℝ) ^ ((7 : ℝ) / 4) * (d : ℝ) ^ (-(7 / 8 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
                Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
              norm_num
      rw [Real.norm_eq_abs]
      calc |(Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
              (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ))|
          ≤ |Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)| +
              |((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)| := abs_add_le _ _
        _ ≤ C_ψ * (((D ^ 2 / d : ℕ) : ℝ)) ^ ((7 : ℝ) / 8) + 1 := add_le_add hpsi_y hfl_abs
        _ ≤ C_ψ * ((D : ℝ) ^ ((7 : ℝ) / 4) * (d : ℝ) ^ (-(7 / 8 : ℝ))) + 1 := by gcongr
        _ = C_ψ * (D : ℝ) ^ ((7 : ℝ) / 4) * (d : ℝ) ^ (-(7 / 8 : ℝ)) + 1 := by ring
    have hsum_abs :
        |∑ d ∈ Finset.Icc 2 D,
            ((Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
              (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)))| ≤
          8 * C_ψ * (D : ℝ) ^ ((15 : ℝ) / 8) + (D : ℝ) := by
      have h1 := (norm_sum_le (Finset.Icc 2 D) _).trans (Finset.sum_le_sum hsum_term)
      rw [Real.norm_eq_abs] at h1
      have h2 : (∑ d ∈ Finset.Icc 2 D, (C_ψ * (D : ℝ) ^ ((7 : ℝ) / 4) * (d : ℝ) ^ (-(7 / 8 : ℝ)) + 1)) ≤
          8 * C_ψ * (D : ℝ) ^ ((15 : ℝ) / 8) + (D : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard_le : ((D + 1 - 2 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : D + 1 - 2 ≤ D)
        have hrpow_sub : (∑ d ∈ Finset.Icc 2 D, (d : ℝ) ^ (-(7 / 8 : ℝ))) ≤ 8 * (D : ℝ) ^ (1 / 8 : ℝ) := by
          have hsub : Finset.Icc 2 D ⊆ Finset.Icc 1 D := fun d hd ↦ by
            simp only [Finset.mem_Icc] at hd ⊢; omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
            (sum_rpow_neg_seven_eighths_Icc_le D)
        have hD158_eq : (D : ℝ) ^ ((7 : ℝ) / 4) * (D : ℝ) ^ (1 / 8 : ℝ) = (D : ℝ) ^ ((15 : ℝ) / 8) := by
          rw [← Real.rpow_add hD_pos]; norm_num
        calc (C_ψ * (D : ℝ) ^ ((7 : ℝ) / 4)) * ∑ d ∈ Finset.Icc 2 D, (d : ℝ) ^ (-(7 / 8 : ℝ)) +
                ((D + 1 - 2 : ℕ) : ℝ) * 1
            ≤ (C_ψ * (D : ℝ) ^ ((7 : ℝ) / 4)) * (8 * (D : ℝ) ^ (1 / 8 : ℝ)) + (D : ℝ) := by
                rw [mul_one]
                exact add_le_add (mul_le_mul_of_nonneg_left hrpow_sub (by positivity)) hcard_le
          _ = 8 * C_ψ * ((D : ℝ) ^ ((7 : ℝ) / 4) * (D : ℝ) ^ (1 / 8 : ℝ)) + (D : ℝ) := by ring
          _ = 8 * C_ψ * (D : ℝ) ^ ((15 : ℝ) / 8) + (D : ℝ) := by rw [hD158_eq]
      exact h1.trans h2
    have htri1 := abs_add_le
      ((Chebyshev.psi ((D ^ 2 : ℕ) : ℝ) - ((D ^ 2 : ℕ) : ℝ)) -
        (D : ℝ) * (Chebyshev.psi (D : ℝ) - (D : ℝ)))
      (∑ d ∈ Finset.Icc 2 D,
        ((Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
          (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ))))
    have htri2 := abs_sub
      (Chebyshev.psi ((D ^ 2 : ℕ) : ℝ) - ((D ^ 2 : ℕ) : ℝ))
      ((D : ℝ) * (Chebyshev.psi (D : ℝ) - (D : ℝ)))
    have hCψ_74 : C_ψ * (D : ℝ) ^ ((7 : ℝ) / 4) ≤ C_ψ * (D : ℝ) ^ ((15 : ℝ) / 8) := by gcongr
    linarith
  have hD_sq_err :
      |(D : ℝ) ^ 2 * ((∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) - (2 * Real.log (D : ℝ) - 1))| ≤
        (11 * C_ψ + 218) * (D : ℝ) ^ ((15 : ℝ) / 8) := by
    have hid :
        (D : ℝ) ^ 2 * ((∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) - (2 * Real.log (D : ℝ) - 1)) =
          ((D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) - S_lo) +
            ((D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) - (S_top + S_hi)) +
            ((∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) -
              (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1)) +
            S_lo_D - S_1 := by
      rw [hIoc_split, hhyp_split]
      ring
    rw [hid]
    rw [abs_sub_comm] at hSlo_bnd hStop_hi_bnd
    have htri : ∀ a b c d e : ℝ, |a + b + c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a + b + c + d - e| ≤ |a + b + c + d| + |e| := abs_sub _ _
        _ ≤ |a + b + c| + |d| + |e| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |a + b| + |c| + |d| + |e| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ |a| + |b| + |c| + |d| + |e| := add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    have h5 := htri
      ((D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) - S_lo)
      ((D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) - (S_top + S_hi))
      ((∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) - (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1))
      S_lo_D S_1
    linarith
  have hD2_pos : 0 < (D : ℝ) ^ 2 := sq_pos_of_pos hD_pos
  rw [abs_mul, abs_of_pos hD2_pos] at hD_sq_err
  have hmul := div_le_div_of_nonneg_right hD_sq_err hD2_pos.le
  rw [mul_div_cancel_left₀ _ hD2_pos.ne'] at hmul
  have hdiv_eq : (11 * C_ψ + 218) * (D : ℝ) ^ ((15 : ℝ) / 8) / (D : ℝ) ^ 2 =
      (11 * C_ψ + 218) * (D : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast (D : ℝ) 2, ← Real.rpow_neg hD_pos.le]
    calc (11 * C_ψ + 218) * (D : ℝ) ^ ((15 : ℝ) / 8) * (D : ℝ) ^ (-(2 : ℝ))
        = (11 * C_ψ + 218) * ((D : ℝ) ^ ((15 : ℝ) / 8) * (D : ℝ) ^ (-(2 : ℝ))) := by ring
      _ = (11 * C_ψ + 218) * (D : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hD_pos]; norm_num
  exact hmul.trans_eq hdiv_eq

/-- **T85.2 (Endgame Gateway 3P — Sharp `(9 / 10) * H` Centered Cofactor Gateway Under `RiemannHypothesis`)**:
Upgrades `exists_centered_cofactor_gateway_of_rh` (`(2 / 5) * H`) to `(9 / 10) * H`: under `RiemannHypothesis`,
there exists `N₀` such that for all `n ≥ N₀`, if `andricaVonMangoldtFracSum n ≥ -(1 / 20) * H` and the centered
cofactor sum is at most `(9 / 10) * H`, then `AndricaAt n` holds! -/
theorem exists_sharp_centered_cofactor_gateway_of_rh (hRH : RiemannHypothesis) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      -(1 / 20 : ℝ) * (andricaSpan n : ℝ) ≤ andricaVonMangoldtFracSum n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨C_ψ, hCψ_nn, hPsi⟩ := exists_abs_psi_sub_self_seven_eighths_of_rh hRH
  obtain ⟨C_M, hCM_pos, hMert⟩ := mertens_add_harmonic_of_psi_seven_eighths hCψ_nn hPsi
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  set P₀ : ℝ := max 100000 (max ((38400 : ℝ) ^ 4) ((200 * C_M) ^ 16))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hp_atTop.eventually_ge_atTop P₀)
  refine ⟨N₀, fun n hn hfrac hcentered ↦ ?_⟩
  by_contra hnot
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set D := Nat.sqrt U
  have hp_ge_P₀ : P₀ ≤ (p : ℝ) := hN₀ n hn
  have hp_ge_100k : (100000 : ℝ) ≤ (p : ℝ) := (le_max_left _ _).trans hp_ge_P₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_p_ge316 : 316 ≤ Real.sqrt (p : ℝ) := by
    have : (316 : ℝ) ^ 2 ≤ (p : ℝ) := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316)] using Real.sqrt_le_sqrt this
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_bounds : 2 * Real.sqrt (p : ℝ) < (H : ℝ) ∧ (H : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    exact ⟨by linarith [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))],
      by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt (p : ℝ))]⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hU_le_sq : (U : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
    have hU_le_nat : U ≤ ⌊(Real.sqrt (p : ℝ) + 1) ^ 2⌋₊ := le_rfl
    exact (Nat.le_floor_iff (by positivity)).mp hU_le_nat
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
    have hsq : (Real.sqrt (p : ℝ) + 1) ^ 2 = (p : ℝ) + 2 * Real.sqrt (p : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt hp_pos.le]
      ring
    nlinarith
  have hp_le_U : (p : ℝ) ≤ (U : ℝ) := by
    have : p ≤ U := by rw [hU_eq]; omega
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hD_ge4 : 4 ≤ D := by
    refine Nat.le_sqrt'.mpr ?_
    have : (16 : ℝ) ≤ (U : ℝ) := by linarith
    exact_mod_cast this
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_ge_half_sqrt_p : Real.sqrt (p : ℝ) / 2 ≤ (D : ℝ) := by
    have h1 : p ≤ U := by rw [hU_eq]; omega
    have h2 : U < (D + 1) ^ 2 := Nat.lt_succ_sqrt' U
    have h3 : (p : ℝ) < ((D : ℝ) + 1) ^ 2 := by exact_mod_cast (lt_of_le_of_lt h1 h2)
    have h4 : Real.sqrt (p : ℝ) < (D : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).mpr h3
    linarith
  have h2logD_le_logU : 2 * Real.log (D : ℝ) ≤ Real.log (U : ℝ) := by
    have hD2 : (D : ℝ) ^ 2 ≤ (U : ℝ) := by exact_mod_cast Nat.sqrt_le' U
    have h1 : Real.log ((D : ℝ) ^ 2) ≤ Real.log (U : ℝ) := Real.log_le_log (sq_pos_of_pos hD_pos) hD2
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log (p : ℝ) + 2 / Real.sqrt (p : ℝ) := by
    have h1 : Real.log (U : ℝ) ≤ Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
      Real.log_le_log hU_pos hU_le_sq
    have h2 : Real.log ((Real.sqrt (p : ℝ) + 1) ^ 2) = 2 * Real.log (Real.sqrt (p : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    have h3 : Real.sqrt (p : ℝ) + 1 = Real.sqrt (p : ℝ) * (1 + 1 / Real.sqrt (p : ℝ)) := by
      field_simp [hsqrt_p_pos.ne']
    have h4 : Real.log (Real.sqrt (p : ℝ) + 1) =
        Real.log (Real.sqrt (p : ℝ)) + Real.log (1 + 1 / Real.sqrt (p : ℝ)) := by
      rw [h3, Real.log_mul hsqrt_p_pos.ne' (by positivity)]
    have h5 : Real.log (1 + 1 / Real.sqrt (p : ℝ)) ≤ 1 / Real.sqrt (p : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Real.sqrt (p : ℝ))
      linarith
    have h6 : 2 * Real.log (Real.sqrt (p : ℝ)) = Real.log (p : ℝ) := by
      rw [Real.log_sqrt hp_pos.le]; ring
    have h2div : 2 * (1 / Real.sqrt (p : ℝ)) = 2 / Real.sqrt (p : ℝ) := by ring
    linarith only [h1, h2, h4, h5, h6, h2div]
  have hH_log_diff : (H : ℝ) * (2 * Real.log (D : ℝ) - Real.log (p : ℝ)) ≤ 5 := by
    have hdiff : 2 * Real.log (D : ℝ) - Real.log (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) := by linarith
    calc (H : ℝ) * (2 * Real.log (D : ℝ) - Real.log (p : ℝ))
        ≤ (H : ℝ) * (2 / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_left hdiff hH_pos.le
      _ ≤ (2 * Real.sqrt (p : ℝ) + 1) * (2 / Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hH_bounds.2 (by positivity)
      _ = 4 + 2 / Real.sqrt (p : ℝ) := by field_simp [hsqrt_p_pos.ne']; ring
      _ ≤ 5 := by
          have : 2 / Real.sqrt (p : ℝ) ≤ 1 := by
            rw [div_le_one hsqrt_p_pos]; linarith
          linarith
  have hlog_sq_le_64_rpow : ∀ y : ℝ, 1 ≤ y → (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    intro y hy1
    have hy_pos : 0 < y := by linarith
    have hy8_pos : 0 < y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hy_pos _
    have h1 : Real.log y = 8 * Real.log (y ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hy_pos]; ring
    have h2 : Real.log (y ^ (1 / 8 : ℝ)) ≤ y ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hy8_pos
    have h3 : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    calc (Real.log y) ^ 2 ≤ (8 * y ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
      _ = 64 * (y ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 64 * y ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
          norm_num
  have hp14_ge : (38400 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (38400 : ℝ) ^ 4 ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge_P₀
    have h2 : ((38400 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((38400 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 38400 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hp116_ge_CM : 200 * C_M ≤ (p : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 : (200 * C_M) ^ 16 ≤ (p : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_ge_P₀)
    have h2 : ((200 * C_M) ^ 16) ^ (1 / 16 : ℝ) ≤ (p : ℝ) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((200 * C_M) ^ 16) ^ (1 / 16 : ℝ) = 200 * C_M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hp116_pos : 0 < (p : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hpiece1 : 3 * (Real.log (U : ℝ)) ^ 2 ≤ (1 / 100 : ℝ) * (H : ℝ) := by
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
    have hU_14 : (U : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
      calc (U : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (p : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hU_pos.le hU_le_2p (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 hp14_pos.le
    have hlogU_sq := hlog_sq_le_64_rpow (U : ℝ) (by linarith)
    have hp12_eq : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, show (1 / 4 : ℝ) + (1 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    calc 3 * (Real.log (U : ℝ)) ^ 2 ≤ 3 * (64 * (U : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ ≤ 3 * (64 * (2 * (p : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = 384 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
          have : 384 ≤ (1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith
          calc 384 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 / 100 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right this hp14_pos.le
            _ = _ := by ring
      _ = (1 / 100 : ℝ) * Real.sqrt (p : ℝ) := by rw [mul_assoc, hp12_eq]
      _ ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hpiece2 : (H : ℝ) * (C_M * (D : ℝ) ^ (-(1 / 8 : ℝ))) ≤ (1 / 100 : ℝ) * (H : ℝ) := by
    have hD18_lower : (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 16 : ℝ) ≤ (D : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : (Real.sqrt (p : ℝ) / 2) ^ (1 / 8 : ℝ) ≤ (D : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hD_ge_half_sqrt_p (by norm_num)
      have h2 : (Real.sqrt (p : ℝ) / 2) ^ (1 / 8 : ℝ) =
          (1 / 2 : ℝ) ^ (1 / 8 : ℝ) * (p : ℝ) ^ (1 / 16 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (Real.sqrt_nonneg _) (by norm_num),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le, mul_comm]
        norm_num
      have hhalf_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 8 : ℝ) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      nlinarith
    have hinv_le : (D : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 / (p : ℝ) ^ (1 / 16 : ℝ) := by
      rw [Real.rpow_neg hD_pos.le, inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _) hp116_pos]
      linarith
    have hCM_le : C_M * (D : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 100 := by
      calc C_M * (D : ℝ) ^ (-(1 / 8 : ℝ))
          ≤ C_M * (2 / (p : ℝ) ^ (1 / 16 : ℝ)) := by gcongr
        _ = (2 * C_M) / (p : ℝ) ^ (1 / 16 : ℝ) := by ring
        _ ≤ 1 / 100 := by
            rw [div_le_div_iff₀ hp116_pos (by norm_num)]
            linarith
    exact (mul_le_mul_of_nonneg_left hCM_le hH_pos.le).trans_eq (mul_comm _ _)
  have hpiece4 : (5 : ℝ) ≤ (1 / 100 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hMert_D := hMert D hD_ge4
  have hMert_upper :
      (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        2 * Real.log (D : ℝ) - 1 + C_M * (D : ℝ) ^ (-(1 / 8 : ℝ)) := by
    linarith [(abs_le.mp hMert_D).2]
  have hcof_split :
      (∑ d ∈ Finset.Icc 2 D,
          (Chebyshev.psi ((U / d : ℕ) : ℝ) -
            Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) =
        (∑ d ∈ Finset.Icc 2 D,
          ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
              Chebyshev.psi ((max D (p / d) : ℕ) : ℝ)) -
            (H : ℝ) / (d : ℝ))) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) := by
    have hid :
        ∑ d ∈ Finset.Icc 2 D,
            ((Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max D (p / d) : ℕ) : ℝ)) -
              (H : ℝ) / (d : ℝ)) =
          (∑ d ∈ Finset.Icc 2 D,
              (Chebyshev.psi ((U / d : ℕ) : ℝ) -
                Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) -
            (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    linarith
  have hcard : (counterexampleInterval n).card = H := by
    rw [card_counterexampleInterval]
    unfold H andricaSpan
    omega
  have hH_nat_pos : 0 < H := by
    unfold H andricaSpan
    omega
  have hne : (counterexampleInterval n).Nonempty := Finset.card_pos.mp (hcard ▸ hH_nat_pos)
  have hsum_gt : (H : ℝ) * Real.log (p : ℝ) <
      ∑ m ∈ counterexampleInterval n, Real.log (m : ℝ) := by
    have hconst : (H : ℝ) * Real.log (p : ℝ) =
        ∑ _m ∈ counterexampleInterval n, Real.log (p : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hne fun m hm ↦ ?_
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    exact Real.log_lt_log hp_pos (by exact_mod_cast hm.1)
  have hpsi_jump : Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) ≤ 3 * (Real.log (U : ℝ)) ^ 2 :=
    psi_sub_psi_le_three_log_sq_of_not_andricaAt hnot
  have hid := counterexample_dirichlet_hyperbola_exact_frac_psi n
  dsimp only at hid
  have hcomb_mert :
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        (H : ℝ) * (2 * Real.log (D : ℝ)) - (H : ℝ) +
          (H : ℝ) * (C_M * (D : ℝ) ^ (-(1 / 8 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hMert_upper hH_pos.le
    linarith
  have hcomb_log : (H : ℝ) * (2 * Real.log (D : ℝ)) ≤ (H : ℝ) * Real.log (p : ℝ) + 5 := by
    linarith [hH_log_diff]
  linarith [hsum_gt, hid, hpsi_jump, hcof_split, hcentered, hcomb_mert, hcomb_log,
    hfrac, hpiece1, hpiece2, hpiece4]

/-- **T85.3**: Direct specialization of `exists_sharp_centered_cofactor_gateway_of_rh` under solved GRH
(`[Fact DirichletLNonvanishingRightOfHalf]`). -/
theorem exists_sharp_centered_cofactor_gateway_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      -(1 / 20 : ℝ) * (andricaSpan n : ℝ) ≤ andricaVonMangoldtFracSum n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (9 / 10 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_sharp_centered_cofactor_gateway_of_rh riemannHypothesis

end Andrica
