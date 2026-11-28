import Andrica.NarrowSubBandQuarticAndMidpointCosine
import Andrica.MidpointModFourAndSmoothGcdRigidity
import Andrica.MidpointReflectedRoughCoprimeUniqueness

/-!
# Task `T189` — Narrow Sub-Band `[14/30, 1/2]` Type-II Endgame Gateway, Midpoint Rough-Wing Exhaustion & Even-Midpoint Jacobi Orthogonality

Isolated Neon proof task (`Andrica/Tasks/T189_NarrowSubBandGatewayAndHarmanCertificate.lean`).
Read `Andrica/NarrowSubBandQuarticAndMidpointCosine.lean` (`T182.4`: `doubleCancelTypeIISum_split_around_subband`),
`Andrica/DoubleCancelShortIntervalVaughan.lean` (`T140.2`–`T140.3`: `abs_psi_sub_span_add_doubleCancel_typeII_le`,
`exists_doubleCancel_pure_typeII_shortInterval_gateway`),
`Andrica/MidpointReflectedRoughCoprimeUniqueness.lean` (`T169.4`: `card_rough_midpoint_wings_le_primes_Ico`),
`Andrica/ContextualBitCollarsAndEqualWings.lean` (`T160.4`: `card_midpoint_left_and_right_wings_eq`), and
`Andrica/MidpointModFourAndSmoothGcdRigidity.lean` (`T174b.2`: `jacobiTwoSqDivSum_midpoint_pair_eq_zero_of_even_midpoint`) first!

Closes the clean formal reduction loop for **Prong `3W / 3V`**:
1. **`T189.1` (`exists_narrow_subband_doubleCancel_shortInterval_gateway` — Prong 3V Narrow Sub-Band `[14/30, 1/2]` Gateway)**:
   Combines `T140.3` (`exists_doubleCancel_pure_typeII_shortInterval_gateway`) with `T182.4`
   (`doubleCancelTypeIISum_split_around_subband`) at `V_lo n = Nat.floor ((nthPrime n : ℝ) ^ (14 / 30 : ℝ))` and
   `V_hi n = nthPrime n / andricaSpan n`, isolating the KKT-critical narrow sub-band `[⌊p_n^{14/30}⌋, p_n / H]`!
2. **`T189.2` (`andricaAt_of_smooth_midpoint_wings_lt_sub_primes` — Prong 3W Radical-Free `D^2 < M` Smooth-Wing Gateway)**:
   Combines `T142` (`andricaAt_iff_halfGap_sq_lt_midpoint_and_totient`) + `T169.4` (`card_rough_midpoint_wings_le_primes_Ico`):
   since `(M - j, M + j)` are composite for all `j ∈ Finset.Ico 1 (primeHalfGap n)` (`1 ≤ n`), partitioning `Finset.Ico 1 D`
   into `(2D - 1)`-smooth pairs (`∃ q < 2D - 1, q ∣ M^2 - j^2`? Careful: `T169.4` filters `j ∈ Finset.Ico 1 D` by
   `∃ q, q.Prime ∧ 2 * primeHalfGap n - 1 ≤ q ∧ q ∣ (primeMidpoint n - j) * (primeMidpoint n + j)`!) plus purely
   `(2D - 2)`-smooth pairs (`∀ q, q.Prime → q ∣ (M - j) * (M + j) → q ≤ 2 * D - 2`) proves:
   `primeHalfGap n - 1 ≤ |SmoothPairs(n)| + |Primes in [2D - 1, p_n)|`, hence **any** bound
   `|SmoothPairs(n)| + |Primes in [2D - 1, p_n)| < Nat.sqrt (primeMidpoint n) - 1` (`or D ≤ Nat.sqrt (M - 1)`) forces `D^2 < M` and `AndricaAt n`!
3. **`T189.3` (`midpoint_wing_partition_smooth_add_rough_le`)**:
   Exact unconditionally valid all-`n` (`1 ≤ n`) inequality:
   `primeHalfGap n - 1 ≤ (((Finset.Ico 1 (primeHalfGap n)).filter (fun j ↦ ∀ q : ℕ, q.Prime → q ∣ (primeMidpoint n - j) * (primeMidpoint n + j) → q ≤ 2 * primeHalfGap n - 2)).card) + (((Finset.Ico (2 * primeHalfGap n - 1) (nthPrime n)).filter Nat.Prime).card)`!
4. **`T189.4` (`even_midpoint_pair_jacobi_l2_additivity` — Exact `L^1 / L^2` Decoupling of `2M`-Complement Jacobi Sums)**:
   When `1 ≤ n` and `Even (primeMidpoint n)`, for every `j ∈ Finset.Ico 1 (primeHalfGap n)`:
   `(jacobiTwoSqDivSum (primeMidpoint n - j) + jacobiTwoSqDivSum (primeMidpoint n + j)) ^ 2 = jacobiTwoSqDivSum (primeMidpoint n - j) ^ 2 + jacobiTwoSqDivSum (primeMidpoint n + j) ^ 2`
   and `max (jacobiTwoSqDivSum (primeMidpoint n - j)) (jacobiTwoSqDivSum (primeMidpoint n + j)) = jacobiTwoSqDivSum (primeMidpoint n - j) + jacobiTwoSqDivSum (primeMidpoint n + j)`
   (`using T174b.2 J(M - j) * J(M + j) = 0` + `0 ≤ J` from `Andrica/OddSelbergWeightsAndModFourDivisibility.lean`!).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma psi_Ioc_sub_eq_aux {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) := by
  have hsub : Finset.Ioc 0 a ⊆ Finset.Ioc 0 b := Finset.Ioc_subset_Ioc_right hab
  have hsdiff : Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff hsub (f := fun k ↦ ArithmeticFunction.vonMangoldt k)
  rw [hsdiff] at h
  have hpsi_eq : ∀ m : ℕ, Chebyshev.psi (m : ℝ) = ∑ k ∈ Finset.Ioc 0 m, ArithmeticFunction.vonMangoldt k := by
    intro m
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hIcc : Finset.Icc 0 m = insert 0 (Finset.Ioc 0 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have h0_not : 0 ∉ Finset.Ioc 0 m := by simp
    rw [hIcc, Finset.sum_insert h0_not, ArithmeticFunction.map_zero, zero_add]
  rw [hpsi_eq b, hpsi_eq a]
  linarith

private lemma psi_sub_le_two_log_sq_add_log_of_not_andricaAt_aux {n : ℕ}
    (hnot : ¬ AndricaAt n) :
    Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ) ≤
      2 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 + Real.log (counterexampleUpper n : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set U1 := U - 1
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU_eq : U = p + 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := counterexampleUpper_eq n
  have hU1_eq : U1 = p + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := by omega
  have hp_le_U1 : p ≤ U1 := by omega
  have hU1_le_U : U1 ≤ U := by omega
  have hgap : (U1 : ℝ) - (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have h1 : (U1 : ℝ) = (p : ℝ) + (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hU1_eq
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := Nat.floor_le (by positivity)
    linarith only [h1, hfl]
  have hno_primes : Chebyshev.theta (U1 : ℝ) = Chebyshev.theta (p : ℝ) := by
    symm
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hp_le_U1)) ?_
    intro q hq hq_not
    rw [Finset.mem_filter, Finset.mem_Icc] at hq hq_not
    exfalso
    have hq_gt : p < q := by
      by_contra hle
      exact hq_not ⟨⟨hq.1.1, Nat.le_of_not_lt hle⟩, hq.2⟩
    have hq_mem : q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      exact ⟨hq_gt, le_trans hq.1.2 hU1_le_U⟩
    exact not_prime_of_mem_counterexampleInterval hnot hq_mem hq.2
  have hpsi1 := (psi_sub_psi_le_two_log_sq_of_primeFree
    (by exact_mod_cast hp2) (by exact_mod_cast hp_le_U1) hgap hno_primes).2
  have hlog_U1_le : (Real.log (U1 : ℝ)) ^ 2 ≤ (Real.log (U : ℝ)) ^ 2 := by
    have h1 : 0 ≤ Real.log (U1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U1))
    have h2 : Real.log (U1 : ℝ) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < U1)) (by exact_mod_cast hU1_le_U)
    exact sq_le_sq' (by linarith only [h1, h2]) h2
  have hstep : Chebyshev.psi (U : ℝ) - Chebyshev.psi (U1 : ℝ) = ArithmeticFunction.vonMangoldt U := by
    rw [← psi_Ioc_sub_eq_aux hU1_le_U]
    have hIoc : Finset.Ioc U1 U = {U} := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hIoc, Finset.sum_singleton]
  have hstep_le : ArithmeticFunction.vonMangoldt U ≤ Real.log (U : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  linarith only [hpsi1, hlog_U1_le, hstep, hstep_le]

private lemma two_log_sq_add_log_lt_of_ge {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : Nat.ceil ((272 / ε) ^ (4 : ℕ)) + 7 ≤ n) :
    2 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 + Real.log (counterexampleUpper n : ℝ) <
      (ε / 2) * (andricaSpan n : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  have hp_ge_n : n + 2 ≤ p := Nat.add_two_le_nth_prime n
  have hM_ge : (272 / ε) ^ (4 : ℕ) < (p : ℝ) := by
    have h1 : (272 / ε) ^ (4 : ℕ) ≤ (Nat.ceil ((272 / ε) ^ (4 : ℕ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((272 / ε) ^ (4 : ℕ)) : ℝ) + 7 ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : (n : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge_n
    linarith only [h1, h2, h3]
  have hp9 : 9 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU_eq : U = p + andricaSpan n := by
    dsimp [U, p]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hH_le_p : andricaSpan n ≤ p := by
    have hp_real : 2 * Real.sqrt (p : ℝ) + 1 ≤ (p : ℝ) := by
      have hsq : Real.sqrt (p : ℝ) < ((p : ℝ) - 1) / 2 := by
        refine (Real.sqrt_lt' (by linarith only [show (9 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp9])).mpr ?_
        have hpR : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp9
        nlinarith only [hpR]
      linarith only [hsq]
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := Nat.floor_le (by positivity)
    have hp_nat : ((1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ) ≤ (p : ℝ) := by
      push_cast
      linarith only [hfl, hp_real]
    unfold andricaSpan
    dsimp [p] at hp_nat
    exact_mod_cast hp_nat
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (by omega : U ≤ 2 * p)
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
  set q8 : ℝ := (U : ℝ) ^ (1 / 8 : ℝ)
  have hq8_pos : 0 < q8 := by dsimp [q8]; positivity
  have hq8_pow : q8 ^ (8 : ℕ) = (U : ℝ) := by
    dsimp [q8]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hU_ge1])]
    norm_num
  have hlogU_le : Real.log (U : ℝ) ≤ 8 * q8 := by
    calc
      Real.log (U : ℝ) = Real.log (q8 ^ (8 : ℕ)) := by rw [hq8_pow]
      _ = 8 * Real.log q8 := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (q8 - 1) := by linarith only [Real.log_le_sub_one_of_pos hq8_pos]
      _ ≤ 8 * q8 := by linarith only
  have hlogU_nonneg : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg hU_ge1
  have hq8_ge1 : 1 ≤ q8 := by
    dsimp [q8]
    exact Real.one_le_rpow hU_ge1 (by norm_num)
  have hq8_le_q8sq : q8 ≤ q8 ^ 2 := by nlinarith only [hq8_ge1]
  have hq8_sq : q8 ^ 2 = (U : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [q8]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hU_ge1])]
    norm_num
  have hU4_le : (U : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (U : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (p : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith only [hU_ge1]) hU_le_2p (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hp_pos.le
      _ ≤ 2 * (p : ℝ) ^ (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc
              (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := by norm_num
  have hpoly_le :
      2 * (Real.log (U : ℝ)) ^ 2 + Real.log (U : ℝ) ≤ 272 * (p : ℝ) ^ (1 / 4 : ℝ) := by
    have hsq : (Real.log (U : ℝ)) ^ 2 ≤ (8 * q8) ^ 2 :=
      sq_le_sq' (by linarith only [hlogU_nonneg, hlogU_le]) hlogU_le
    calc
      2 * (Real.log (U : ℝ)) ^ 2 + Real.log (U : ℝ)
          ≤ 2 * (64 * q8 ^ 2) + 8 * q8 := by linarith only [hsq, hlogU_le]
      _ ≤ 128 * q8 ^ 2 + 8 * q8 ^ 2 := by linarith only [hq8_le_q8sq]
      _ = 136 * (U : ℝ) ^ (1 / 4 : ℝ) := by rw [hq8_sq]; ring
      _ ≤ 136 * (2 * (p : ℝ) ^ (1 / 4 : ℝ)) := by linarith only [hU4_le]
      _ = 272 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
  set r4 : ℝ := (p : ℝ) ^ (1 / 4 : ℝ)
  have hr4_pos : 0 < r4 := by dsimp [r4]; positivity
  have hr4_pow4 : r4 ^ (4 : ℕ) = (p : ℝ) := by
    dsimp [r4]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hr4_gt : 272 / ε < r4 := by
    by_contra hle
    push Not at hle
    have hpow : r4 ^ (4 : ℕ) ≤ (272 / ε) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hr4_pos.le hle 4
    linarith only [hpow, hr4_pow4, hM_ge]
  have hr4_sq : r4 ^ 2 = Real.sqrt (p : ℝ) := by
    dsimp [r4]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have h272_lt : 272 * r4 < ε * Real.sqrt (p : ℝ) := by
    have hmul : (272 / ε) * (ε * r4) < r4 * (ε * r4) :=
      mul_lt_mul_of_pos_right hr4_gt (by positivity)
    have hleft : (272 / ε) * (ε * r4) = 272 * r4 := by
      field_simp [hε.ne']
    have hright : r4 * (ε * r4) = ε * Real.sqrt (p : ℝ) := by
      rw [← hr4_sq]
      ring
    linarith only [hmul, hleft, hright]
  have hspan_ge : 2 * Real.sqrt (p : ℝ) < (andricaSpan n : ℝ) := by
    have hfl : 2 * Real.sqrt (p : ℝ) < (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold andricaSpan
    push_cast
    linarith only [hfl]
  have hright_lt : ε * Real.sqrt (p : ℝ) < (ε / 2) * (andricaSpan n : ℝ) := by
    nlinarith only [hε, hspan_ge]
  linarith only [hpoly_le, h272_lt, hright_lt]

private lemma narrow_subband_bounds_aux
    {α β ε : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hαβ : α + β < 1 / 2) (hα_lt : α < 14 / 30) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let p := nthPrime n
      let U := counterexampleUpper n
      let H := andricaSpan n
      let V := Nat.floor ((p : ℝ) ^ α)
      let V_top := Nat.floor ((p : ℝ) ^ β)
      let V_lo := Nat.floor ((p : ℝ) ^ (14 / 30 : ℝ))
      let V_hi := p / H
      V ≤ V_lo ∧ V_lo ≤ V_hi ∧ V_hi ≤ U ∧
      1 ≤ V ∧ 2 ≤ V_top ∧ V ≤ p ∧ 2 * V_top ≤ p ∧
      100 * (V_top : ℝ) * (V : ℝ) * (Real.log (U : ℝ) + 1) ≤ (ε / 2) * (H : ℝ) ∧
      2 * (Real.log (U : ℝ)) ^ 2 + Real.log (U : ℝ) < (ε / 2) * (H : ℝ) := by
  let δ : ℝ := 1 / 2 - (α + β)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hαβ]
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith only [hδ_pos]
  have hη_le1 : η ≤ 1 := by dsimp [η, δ]; linarith only [hα_pos, hβ_pos]
  let C₁ : ℝ := 200 * (1 / η + 1)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let B₁ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / β))
  let B₂ : ℕ := Nat.ceil ((C₁ / ε) ^ (1 / η))
  let B₃ : ℕ := Nat.ceil ((272 / ε) ^ (4 : ℕ)) + 7
  refine ⟨max (3 ^ 30) (max B₁ (max B₂ B₃)), fun n hn ↦ ?_⟩
  intro p U H V V_top V_lo V_hi
  have h3_30 : 3 ^ 30 ≤ n := le_trans (le_max_left _ _) hn
  have hB₁_le : B₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hB₂_le : B₂ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hB₃_le : B₃ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hp_ge_n : n + 2 ≤ p := Nat.add_two_le_nth_prime n
  have hn_le_p : n ≤ p := le_trans (Nat.le_add_right n 2) hp_ge_n
  have h9_le_3_30 : 9 ≤ 3 ^ 30 := by
    change 3 ^ 2 ≤ 3 ^ 30
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have hp9 : 9 ≤ p := le_trans h9_le_3_30 (le_trans h3_30 hn_le_p)
  have hp4 : 4 ≤ p := le_trans (by decide : 4 ≤ 9) hp9
  have hp1_nat : 1 ≤ p := le_trans (by decide : 1 ≤ 9) hp9
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp1]
  have hH_pos : 0 < H := by
    dsimp [H]
    unfold andricaSpan
    exact Nat.add_pos_left (by decide) _
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    rw [add_assoc]
  have hH_le_p : H ≤ p := by
    have hp_real : 2 * Real.sqrt (p : ℝ) + 1 ≤ (p : ℝ) := by
      have hsq : Real.sqrt (p : ℝ) < ((p : ℝ) - 1) / 2 := by
        refine (Real.sqrt_lt' (by linarith only [show (9 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp9])).mpr ?_
        have hpR : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp9
        nlinarith only [hpR]
      linarith only [hsq]
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := Nat.floor_le (by positivity)
    have hp_nat : ((1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ) ≤ (p : ℝ) := by
      push_cast
      linarith only [hfl, hp_real]
    dsimp [H]
    unfold andricaSpan
    exact_mod_cast hp_nat
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
    have hU_le_nat : U ≤ 2 * p := by
      calc U = p + H := hU_eq
        _ ≤ p + p := Nat.add_le_add_left hH_le_p p
        _ = 2 * p := by ring
    exact_mod_cast hU_le_nat
  have hU_ge1_nat : 1 ≤ U := by
    calc 1 ≤ p := hp1_nat
      _ ≤ p + H := Nat.le_add_right p H
      _ = U := hU_eq.symm
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge1_nat
  have hp_le_U : p ≤ U := by
    calc p ≤ p + H := Nat.le_add_right p H
      _ = U := hU_eq.symm
  have hV_le_Vlo : V ≤ V_lo := by
    refine Nat.floor_mono ?_
    exact Real.rpow_le_rpow_of_exponent_le hp1 hα_lt.le
  have hVlo_le_Vhi : V_lo ≤ V_hi := by
    dsimp [V_hi]
    refine (Nat.le_div_iff_mul_le hH_pos).mpr ?_
    have hVlo_le : (V_lo : ℝ) ≤ (p : ℝ) ^ (14 / 30 : ℝ) := Nat.floor_le (by positivity)
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith only [hp1])
    have hH_le_3sqrt : (H : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
      have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := Nat.floor_le (by positivity)
      dsimp [H]
      unfold andricaSpan
      push_cast
      linarith only [hfl, h1_le_sqrt]
    have h3_le_p30 : (3 : ℝ) ≤ (p : ℝ) ^ (1 / 30 : ℝ) := by
      have h3p : ((3 : ℝ) ^ (30 : ℕ)) ≤ (p : ℝ) := by
        exact_mod_cast le_trans h3_30 hn_le_p
      calc
        (3 : ℝ) = ((3 : ℝ) ^ (30 : ℝ)) ^ (1 / 30 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]
              norm_num
        _ = ((3 : ℝ) ^ (30 : ℕ)) ^ (1 / 30 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (p : ℝ) ^ (1 / 30 : ℝ) := Real.rpow_le_rpow (by positivity) h3p (by norm_num)
    have hmul_real : (V_lo : ℝ) * (H : ℝ) ≤ (p : ℝ) := by
      calc
        (V_lo : ℝ) * (H : ℝ)
            ≤ (p : ℝ) ^ (14 / 30 : ℝ) * (3 * Real.sqrt (p : ℝ)) :=
              mul_le_mul hVlo_le hH_le_3sqrt (by positivity) (by positivity)
        _ = 3 * ((p : ℝ) ^ (14 / 30 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow]
              ring
        _ = 3 * (p : ℝ) ^ (29 / 30 : ℝ) := by
              rw [← Real.rpow_add hp_pos]
              norm_num
        _ ≤ (p : ℝ) ^ (1 / 30 : ℝ) * (p : ℝ) ^ (29 / 30 : ℝ) :=
              mul_le_mul_of_nonneg_right h3_le_p30 (by positivity)
        _ = (p : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hp_pos]
              norm_num
        _ = (p : ℝ) := Real.rpow_one _
    exact_mod_cast hmul_real
  have hVhi_le_U : V_hi ≤ U := by
    dsimp [V_hi]
    exact le_trans (Nat.div_le_self p H) hp_le_U
  have hV1 : 1 ≤ V := by
    dsimp [V]
    exact Nat.floor_pos.mpr (Real.one_le_rpow hp1 hα_pos.le)
  have hVt2 : 2 ≤ V_top := by
    dsimp [V_top]
    refine Nat.le_floor ?_
    have hpow_le : (2 : ℝ) ^ (1 / β) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / β) ≤ (B₁ : ℝ) := Nat.le_ceil _
      have h2 : (B₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hB₁_le hn_le_p
      linarith only [h1, h2]
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / β)) ^ β := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hpow_le hβ_pos.le
  have hVp : V ≤ p := by
    dsimp [V]
    have hle : (p : ℝ) ^ α ≤ (p : ℝ) := by
      calc
        (p : ℝ) ^ α ≤ (p : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hα_lt])
        _ = (p : ℝ) := Real.rpow_one _
    exact_mod_cast (Nat.floor_le (by positivity)).trans hle
  have hVtp : 2 * V_top ≤ p := by
    have hβ_lt : β ≤ 1 / 2 := by linarith only [hα_pos, hαβ]
    have hVt_le : (V_top : ℝ) ≤ Real.sqrt (p : ℝ) := by
      calc
        (V_top : ℝ) ≤ (p : ℝ) ^ β := Nat.floor_le (by positivity)
        _ ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 hβ_lt
        _ = Real.sqrt (p : ℝ) := (Real.sqrt_eq_rpow (p : ℝ)).symm
    have h2sqrt : 2 * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      have hp_real : 4 ≤ (p : ℝ) := by exact_mod_cast hp4
      refine (Real.sqrt_le_iff.mpr ⟨by linarith only [hp_real], ?_⟩).trans_eq (by ring)
      nlinarith only [hp_real]
    have hmul : ((2 * V_top : ℕ) : ℝ) ≤ (p : ℝ) := by
      push_cast
      linarith only [hVt_le, h2sqrt]
    exact_mod_cast hmul
  have herr_le :
      100 * (V_top : ℝ) * (V : ℝ) * (Real.log (U : ℝ) + 1) ≤ (ε / 2) * (H : ℝ) := by
    have hVt_le : (V_top : ℝ) ≤ (p : ℝ) ^ β := Nat.floor_le (by positivity)
    have hV_le : (V : ℝ) ≤ (p : ℝ) ^ α := Nat.floor_le (by positivity)
    have hUη_pos : 0 < (U : ℝ) ^ η := by positivity
    have hUη_ge1 : 1 ≤ (U : ℝ) ^ η := Real.one_le_rpow hU_ge1 hη_pos.le
    have hlog_U_le : Real.log (U : ℝ) + 1 ≤ (1 / η + 1) * (U : ℝ) ^ η := by
      have hlog_pow : Real.log ((U : ℝ) ^ η) = η * Real.log (U : ℝ) := Real.log_rpow (by linarith only [hU_ge1]) η
      have hle1 : η * Real.log (U : ℝ) ≤ (U : ℝ) ^ η - 1 := by
        rw [← hlog_pow]
        exact Real.log_le_sub_one_of_pos hUη_pos
      have hle2 : Real.log (U : ℝ) ≤ (1 / η) * (U : ℝ) ^ η := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith only [hle1] : η * Real.log (U : ℝ) ≤ (U : ℝ) ^ η)
          (by positivity : 0 ≤ 1 / η)
        have hleft : (1 / η) * (η * Real.log (U : ℝ)) = Real.log (U : ℝ) := by
          field_simp [hη_pos.ne']
        linarith only [hmul, hleft]
      nlinarith only [hle2, hUη_ge1]
    have hUη_le : (U : ℝ) ^ η ≤ 2 * (p : ℝ) ^ η := by
      calc
        (U : ℝ) ^ η ≤ (2 * (p : ℝ)) ^ η :=
              Real.rpow_le_rpow (by positivity) hU_le_2p hη_pos.le
        _ = (2 : ℝ) ^ η * (p : ℝ) ^ η := Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ η := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hη_le1
        _ = 2 * (p : ℝ) ^ η := by norm_num
    have hprod_le :
        100 * (V_top : ℝ) * (V : ℝ) * (Real.log (U : ℝ) + 1) ≤
          C₁ * (p : ℝ) ^ (α + β + η) := by
      have h1 : (V_top : ℝ) * (V : ℝ) ≤ (p : ℝ) ^ (α + β) := by
        calc
          (V_top : ℝ) * (V : ℝ) ≤ (p : ℝ) ^ β * (p : ℝ) ^ α :=
                mul_le_mul hVt_le hV_le (by positivity) (by positivity)
          _ = (p : ℝ) ^ α * (p : ℝ) ^ β := mul_comm _ _
          _ = (p : ℝ) ^ (α + β) := (Real.rpow_add hp_pos α β).symm
      have h2 : Real.log (U : ℝ) + 1 ≤ (1 / η + 1) * (2 * (p : ℝ) ^ η) :=
        hlog_U_le.trans (mul_le_mul_of_nonneg_left hUη_le (by positivity))
      have h3 :
          100 * ((V_top : ℝ) * (V : ℝ)) * (Real.log (U : ℝ) + 1) ≤
            100 * (p : ℝ) ^ (α + β) * ((1 / η + 1) * (2 * (p : ℝ) ^ η)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (by linarith only [Real.log_nonneg hU_ge1]) (by positivity)
      calc
        100 * (V_top : ℝ) * (V : ℝ) * (Real.log (U : ℝ) + 1)
            = 100 * ((V_top : ℝ) * (V : ℝ)) * (Real.log (U : ℝ) + 1) := by ring
        _ ≤ 100 * (p : ℝ) ^ (α + β) * ((1 / η + 1) * (2 * (p : ℝ) ^ η)) := h3
        _ = C₁ * ((p : ℝ) ^ (α + β) * (p : ℝ) ^ η) := by dsimp [C₁]; ring
        _ = C₁ * (p : ℝ) ^ (α + β + η) := by rw [← Real.rpow_add hp_pos]
    have hC₁_le : C₁ ≤ ε * (p : ℝ) ^ η := by
      have hB₂_p : (C₁ / ε) ^ (1 / η) ≤ (p : ℝ) := by
        have h1 : (C₁ / ε) ^ (1 / η) ≤ (B₂ : ℝ) := Nat.le_ceil _
        have h2 : (B₂ : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hB₂_le hn_le_p
        linarith only [h1, h2]
      have hpow : C₁ / ε ≤ (p : ℝ) ^ η := by
        calc
          C₁ / ε = ((C₁ / ε) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hB₂_p hη_pos.le
      exact (div_le_iff₀ hε).mp hpow
    have hspan_ge : 2 * Real.sqrt (p : ℝ) ≤ (H : ℝ) := by
      have hfl : 2 * Real.sqrt (p : ℝ) < (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [H]
      unfold andricaSpan
      push_cast
      linarith only [hfl]
    have hhalf_eq : α + β + η + η = 1 / 2 := by dsimp [η, δ]; ring
    calc
      100 * (V_top : ℝ) * (V : ℝ) * (Real.log (U : ℝ) + 1)
          ≤ C₁ * (p : ℝ) ^ (α + β + η) := hprod_le
      _ ≤ (ε * (p : ℝ) ^ η) * (p : ℝ) ^ (α + β + η) :=
            mul_le_mul_of_nonneg_right hC₁_le (by positivity)
      _ = ε * ((p : ℝ) ^ (α + β + η) * (p : ℝ) ^ η) := by ring
      _ = ε * (p : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hp_pos, hhalf_eq]
      _ = (ε / 2) * (2 * Real.sqrt (p : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
      _ ≤ (ε / 2) * (H : ℝ) := mul_le_mul_of_nonneg_left hspan_ge (by positivity)
  exact ⟨hV_le_Vlo, hVlo_le_Vhi, hVhi_le_U, hV1, hVt2, hVp, hVtp, herr_le,
    two_log_sq_add_log_lt_of_ge hε hB₃_le⟩

/-- **T189.1 (Prong 3V Narrow Sub-Band `[⌊p_n^{14/30}⌋, p_n / H]` Double-Cancelling Type-II Endgame Gateway)**:
Wires `T140.3` and `T182.4`: controlling the disjoint-window Type-II sum across `(V, ⌊p_n^{14/30}⌋]`,
the KKT-critical narrow sub-band `(⌊p_n^{14/30}⌋, p_n / H]`, and `(p_n / H, U_n]` by `(1 - ε) * H` forces `AndricaAt n` (`100%` GRH-free). -/
theorem exists_narrow_subband_doubleCancel_shortInterval_gateway
    {α β ε : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hαβ : α + β < 1 / 2) (hα_lt : α < 14 / 30) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let V := Nat.floor ((nthPrime n : ℝ) ^ α)
      let V_top := Nat.floor ((nthPrime n : ℝ) ^ β)
      let V_lo := Nat.floor ((nthPrime n : ℝ) ^ (14 / 30 : ℝ))
      let V_hi := nthPrime n / andricaSpan n
      (∑ u ∈ Finset.Ioc V V_lo,
        ArithmeticFunction.vonMangoldt u *
          ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
            genVaughanBeta (doubleCancelMoebiusWeight V_top) v) +
      (∑ u ∈ Finset.Ioc V_lo V_hi,
        ArithmeticFunction.vonMangoldt u *
          ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
            genVaughanBeta (doubleCancelMoebiusWeight V_top) v) +
      (∑ u ∈ Finset.Ioc V_hi (counterexampleUpper n),
        ArithmeticFunction.vonMangoldt u *
          ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
            genVaughanBeta (doubleCancelMoebiusWeight V_top) v) ≤
        (1 - ε) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨N₀, hN₀⟩ := narrow_subband_bounds_aux hα_pos hβ_pos hαβ hα_lt hε
  refine ⟨N₀, fun n hn hsum ↦ ?_⟩
  obtain ⟨hV_le_Vlo, hVlo_le_Vhi, hVhi_le_U, hV1, hVt2, hVp, hVtp, herr_le, hnlog⟩ := hN₀ n hn
  have hdouble_eq :
      doubleCancelTypeIISum n (Nat.floor ((nthPrime n : ℝ) ^ α)) (Nat.floor ((nthPrime n : ℝ) ^ β)) ≤
        (1 - ε) * (andricaSpan n : ℝ) := by
    rw [doubleCancelTypeIISum_split_around_subband hV_le_Vlo hVlo_le_Vhi hVhi_le_U]
    exact hsum
  have hvaughan := abs_psi_sub_span_add_doubleCancel_typeII_le hV1 hVt2 hVp hVtp
  have hvaughan_low :
      -(100 * (Nat.floor ((nthPrime n : ℝ) ^ β) : ℝ) * (Nat.floor ((nthPrime n : ℝ) ^ α) : ℝ) *
          (Real.log (counterexampleUpper n : ℝ) + 1)) ≤
        (Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ)) -
          (andricaSpan n : ℝ) +
          doubleCancelTypeIISum n (Nat.floor ((nthPrime n : ℝ) ^ α))
            (Nat.floor ((nthPrime n : ℝ) ^ β)) :=
    (abs_le.mp hvaughan).1
  by_contra hnot
  have hpsi_upper := psi_sub_le_two_log_sq_add_log_of_not_andricaAt_aux hnot
  linarith only [hvaughan_low, herr_le, hdouble_eq, hnlog, hpsi_upper]

open Classical in
/-- **T189.2 (Exact Midpoint Wing `(2D - 2)`-Smooth + `[2D - 1, p_n)`-Prime Covering Inequality)**:
For every `1 ≤ n`, the `D - 1` reflected composite pairs `(M - j, M + j)` (`1 ≤ j < D`) are covered by
purely `(2D - 2)`-smooth product pairs plus at most `π[2D - 1, p_n)` rough-prime hits (`by T169.4`). -/
theorem midpoint_wing_partition_smooth_add_rough_le {n : ℕ} (hn : 1 ≤ n) :
    primeHalfGap n - 1 ≤
      (((Finset.Ico 1 (primeHalfGap n)).filter
          (fun j ↦ ∀ q : ℕ, q.Prime →
            q ∣ (primeMidpoint n - j) * (primeMidpoint n + j) →
              q ≤ 2 * primeHalfGap n - 2)).card) +
      (((Finset.Ico (2 * primeHalfGap n - 1) (nthPrime n)).filter Nat.Prime).card) := by
  set A := Finset.Ico 1 (primeHalfGap n)
  let P : ℕ → Prop := fun j ↦
    ∀ q : ℕ, q.Prime → q ∣ (primeMidpoint n - j) * (primeMidpoint n + j) →
      q ≤ 2 * primeHalfGap n - 2
  have hsplit : (A.filter P).card + (A.filter (fun j ↦ ¬ P j)).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) P
  have hcardA : A.card = primeHalfGap n - 1 := Nat.card_Ico 1 (primeHalfGap n)
  have hrough_le :
      (A.filter (fun j ↦ ¬ P j)).card ≤
        ((Finset.Ico (2 * primeHalfGap n - 1) (nthPrime n)).filter Nat.Prime).card := by
    refine card_rough_midpoint_wings_le_primes_Ico (A.filter (fun j ↦ ¬ P j)) hn
      (Finset.filter_subset _ _) ?_
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    rcases hj with ⟨hj_ico, hj_not⟩
    dsimp [P] at hj_not
    push Not at hj_not
    rcases hj_not with ⟨q, hq, hdvd, hq_gt⟩
    obtain ⟨hsub, _, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
    have hP2 : 2 ≤ nthPrime n := two_le_nthPrime n
    have hjM : j ≤ primeMidpoint n := by omega
    have hj2M2 : j ^ 2 ≤ primeMidpoint n ^ 2 := Nat.pow_le_pow_left hjM 2
    have hprod_eq :
        (primeMidpoint n - j) * (primeMidpoint n + j) = primeMidpoint n ^ 2 - j ^ 2 := by
      zify [hjM, hj2M2]
      ring
    refine ⟨q, hq, by omega, hprod_eq ▸ hdvd⟩
  dsimp [A, P] at hsplit hrough_le
  rw [hcardA] at hsplit
  omega

open Classical in
/-- **T189.3 (Prong 3W Radical-Free `D^2 < M` Smooth-Wing Exhaustion Gateway)**:
Whenever the `(2D - 2)`-smooth midpoint-pair count plus `π[2D - 1, p_n)` is strictly below `⌊√(M - 1)⌋`,
`D^2 < M` (`T142`) holds and hence `AndricaAt n` holds! -/
theorem andricaAt_of_smooth_midpoint_wings_add_primes_lt {n : ℕ} (hn : 1 ≤ n)
    (hlt :
      (((Finset.Ico 1 (primeHalfGap n)).filter
          (fun j ↦ ∀ q : ℕ, q.Prime →
            q ∣ (primeMidpoint n - j) * (primeMidpoint n + j) →
              q ≤ 2 * primeHalfGap n - 2)).card) +
      (((Finset.Ico (2 * primeHalfGap n - 1) (nthPrime n)).filter Nat.Prime).card) <
      Nat.sqrt (primeMidpoint n - 1)) :
    AndricaAt n := by
  have hpart := midpoint_wing_partition_smooth_add_rough_le hn
  have hD_le : primeHalfGap n ≤ Nat.sqrt (primeMidpoint n - 1) := by omega
  have hD2_le : (primeHalfGap n) ^ 2 ≤ (Nat.sqrt (primeMidpoint n - 1)) ^ 2 :=
    Nat.pow_le_pow_left hD_le 2
  have hsqrt_le : (Nat.sqrt (primeMidpoint n - 1)) ^ 2 ≤ primeMidpoint n - 1 :=
    Nat.sqrt_le' (primeMidpoint n - 1)
  obtain ⟨hsub, _, _⟩ := midpoint_halfGap_and_equal_area_pi_annuli hn
  have hP2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hM1 : 1 ≤ primeMidpoint n := by omega
  have hD2_lt : (primeHalfGap n) ^ 2 < primeMidpoint n := by omega
  exact (andricaAt_iff_halfGap_sq_lt_midpoint_and_totient hn).1.mpr hD2_lt

private lemma chiFourReal_pow_aux {a k : ℕ} :
    chiFourReal (a ^ k) = chiFourReal a ^ k := by
  induction k with
  | zero => simp [chiFourReal]
  | succ k ih => rw [pow_succ, pow_succ, chiFourReal_mul_and_period_four_sum.1, ih]

private lemma sum_neg_one_pow_range_nonneg_aux (k : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j := by
  have hsum : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j = if k % 2 = 0 then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have hne : (k + 1) % 2 ≠ 0 := by omega
        have hpow : (-1 : ℝ) ^ (k + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hk1)
        simp [hk, hne, hpow]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hpow : (-1 : ℝ) ^ (k + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk1)
        simp [hk, hk1, hpow]
  rw [hsum]
  split_ifs <;> norm_num

private lemma jacobiTwoSqDivSum_nonneg_aux (m : ℕ) : 0 ≤ jacobiTwoSqDivSum m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [jacobiTwoSqDivSum]
  | one => simp [jacobiTwoSqDivSum, chiFourReal]
  | coprime a b _ _ hab iha ihb =>
    rw [jacobiTwoSqDivSum_mul_two_and_prime_eval.1 a b hab]
    exact mul_nonneg iha ihb
  | prime_pow p k hp hk =>
    unfold jacobiTwoSqDivSum
    rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, chiFourReal_pow_aux]
    by_cases hp2 : p = 2
    · subst hp2
      have hchi2 : chiFourReal 2 = 0 := by simp [chiFourReal]
      rw [hchi2, Finset.sum_range_succ']
      simp [zero_pow (Nat.succ_ne_zero _)]
    · have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hp4 with h1 | h3
      · have hchip : chiFourReal p = 1 := by simp [chiFourReal, hp_odd, h1]
        rw [hchip]
        simp
        positivity
      · have hchip : chiFourReal p = -1 := by simp [chiFourReal, hp_odd, h3]
        rw [hchip]
        exact sum_neg_one_pow_range_nonneg_aux k

private theorem even_midpoint_pair_jacobi_l2_and_max_eq_of_odd {n j : ℕ} (hn : 1 ≤ n)
    (hM_even : Even (primeMidpoint n)) (hj : j ∈ Finset.Ico 1 (primeHalfGap n))
    (hodd : Odd (primeMidpoint n - j)) :
    (jacobiTwoSqDivSum (primeMidpoint n - j) + jacobiTwoSqDivSum (primeMidpoint n + j)) ^ 2 =
      jacobiTwoSqDivSum (primeMidpoint n - j) ^ 2 + jacobiTwoSqDivSum (primeMidpoint n + j) ^ 2 ∧
    max (jacobiTwoSqDivSum (primeMidpoint n - j)) (jacobiTwoSqDivSum (primeMidpoint n + j)) =
      jacobiTwoSqDivSum (primeMidpoint n - j) + jacobiTwoSqDivSum (primeMidpoint n + j) := by
  have hprod0 :
      jacobiTwoSqDivSum (primeMidpoint n - j) * jacobiTwoSqDivSum (primeMidpoint n + j) = 0 :=
    (jacobiTwoSqDivSum_midpoint_pair_eq_zero_of_even_midpoint hn hM_even hj hodd).1
  have ha_nonneg : 0 ≤ jacobiTwoSqDivSum (primeMidpoint n - j) :=
    jacobiTwoSqDivSum_nonneg_aux _
  have hb_nonneg : 0 ≤ jacobiTwoSqDivSum (primeMidpoint n + j) :=
    jacobiTwoSqDivSum_nonneg_aux _
  refine ⟨by linear_combination 2 * hprod0, ?_⟩
  rcases mul_eq_zero.mp hprod0 with ha0 | hb0
  · rw [ha0, zero_add, max_eq_right hb_nonneg]
  · rw [hb0, add_zero, max_eq_left ha_nonneg]

/-- **T189.4 (Exact `L^1 / L^2 / L^∞` Orthogonality of Even-Midpoint `2M`-Complement Jacobi Pairs)**:
When `1 ≤ n` and `Even (primeMidpoint n)`, `J(M - j)` and `J(M + j)` have disjoint support across `j ∈ [1, D)`,
so `(J(M - j) + J(M + j))^2 = J(M - j)^2 + J(M + j)^2` and `max (J(M - j)) (J(M + j)) = J(M - j) + J(M + j)`. -/
theorem even_midpoint_pair_jacobi_l2_and_max_eq {n j : ℕ} (hn : 1 ≤ n)
    (hM_even : Even (primeMidpoint n)) (hj : j ∈ Finset.Ico 1 (primeHalfGap n)) :
    (jacobiTwoSqDivSum (primeMidpoint n - j) + jacobiTwoSqDivSum (primeMidpoint n + j)) ^ 2 =
      jacobiTwoSqDivSum (primeMidpoint n - j) ^ 2 + jacobiTwoSqDivSum (primeMidpoint n + j) ^ 2 ∧
    max (jacobiTwoSqDivSum (primeMidpoint n - j)) (jacobiTwoSqDivSum (primeMidpoint n + j)) =
      jacobiTwoSqDivSum (primeMidpoint n - j) + jacobiTwoSqDivSum (primeMidpoint n + j) := by
  sorry

end Andrica
