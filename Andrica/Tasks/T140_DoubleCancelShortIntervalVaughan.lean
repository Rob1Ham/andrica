import Andrica.DoubleZeroBoundaryVaughanIdentity
import Andrica.ZeroBridgeSparsity

/-!
# Task `T140` — PNT-Free Double-Cancellation Short-Interval Vaughan Identity & Pure Type-II Gateway `3V`

Isolated Neon proof task (`Andrica/Tasks/T140_DoubleCancelShortIntervalVaughan.lean`).
Read `research/mathlib_kb/INDEX.md`, `research/mathlib_kb/04_discovered_patterns.md`,
`Andrica/ZeroSumBoundaryVaughanIdentity.lean` (`gen_vaughan_vonMangoldt_eq`, `genVaughanTypeICoeff`,
`genVaughanBeta`), `Andrica/DoubleZeroBoundaryVaughanIdentity.lean` (`doubleCancelMoebiusWeight`,
`doubleCancelMoebiusWeight_properties`, `sum_genVaughanTypeICoeff_doubleCancel_div_eq_zero`,
`abs_doubleCancelMoebiusWeight_le`), and `Andrica/ZeroBridgeSparsity.lean`
(`psi_sub_psi_le_two_log_sq_of_primeFree`) first!

Applies the PNT-free double-cancellation Möbius weight `doubleCancelMoebiusWeight V_top` (`T136`, satisfying
both `∑_{a=1}^{2 V_top} μ̃(a)/a = 0` and `∑_{a=1}^{2 V_top} μ̃(a) log a / a = -1` identically) directly to
`counterexampleInterval n = Finset.Ioc (nthPrime n) (counterexampleUpper n)`:
- The Type-`I_1` main term `(H * log p_n) * ∑ μ̃(a)/a - H * ∑ μ̃(a) log a / a` evaluates **identically** to `+H`!
- The Type-`I_2` main term `H * ∑_{c=1}^{2 V_top V} genVaughanTypeICoeff V μ̃ c / c` evaluates **identically** to `0` (`T136.3`)!
- Because `|μ̃(a)| ≤ 1` on `1 ≤ a < V_top` and `≤ 16 * V_top` ONLY at the two boundary points `V_top, 2 * V_top`,
  `∑_{a=1}^{2 V_top} |μ̃(a)| ≤ 33 * V_top` (`O(V_top)`, NOT `O(V_top^2)`!).
- Note for `T140.3`: under `¬ AndricaAt n`, apply `psi_sub_psi_le_two_log_sq_of_primeFree` on `[p_n, U_n - 1]`
  (where `(U_n - 1) - p_n = ⌊2 * √p_n⌋₊ ≤ 2 * √p_n`!) plus `ψ(U_n) - ψ(U_n - 1) = Λ(U_n) ≤ log U_n` to obtain
  `ψ(U_n) - ψ(p_n) ≤ 2 * (log U_n)^2 + log U_n = o(H)`.

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Pure bilinear Type-II short-interval Vaughan sum on `counterexampleInterval n` (`V < u ∧ V_top ≤ v`)
with `doubleCancelMoebiusWeight V_top`. -/
noncomputable def doubleCancelTypeIISum (n V V_top : ℕ) : ℝ :=
  ∑ k ∈ counterexampleInterval n,
    ∑ uv ∈ k.divisorsAntidiagonal.filter (fun uv ↦ V < uv.1 ∧ V_top ≤ uv.2),
      ArithmeticFunction.vonMangoldt uv.1 *
        genVaughanBeta (doubleCancelMoebiusWeight V_top) uv.2

/-- **T140.1 (`O(V_top)` `L^1` Norm Bound for `doubleCancelMoebiusWeight`)**:
Because `doubleCancelMoebiusWeight V_top a` equals `μ(a)` (`|μ(a)| ≤ 1`) on `1 ≤ a < V_top` and is bounded
by `16 * V_top` at the two points `V_top` and `2 * V_top`, its `L^1` sum on `[1, 2 * V_top]` is `≤ 33 * V_top`. -/
theorem sum_abs_doubleCancelMoebiusWeight_le {V_top : ℕ} (hVt : 2 ≤ V_top) :
    ∑ a ∈ Finset.Icc 1 (2 * V_top), |doubleCancelMoebiusWeight V_top a| ≤ 33 * (V_top : ℝ) := by
  let T : Finset ℕ := insert (2 * V_top) (insert V_top (Finset.Ico 1 V_top))
  have hsub : T ⊆ Finset.Icc 1 (2 * V_top) := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc] at ha ⊢
    omega
  have hzero : ∀ a ∈ Finset.Icc 1 (2 * V_top), a ∉ T → |doubleCancelMoebiusWeight V_top a| = 0 := by
    intro a ha haT
    simp only [Finset.mem_Icc] at ha
    simp only [T, Finset.mem_insert, Finset.mem_Ico] at haT
    have hnot1 : ¬(1 ≤ a ∧ a < V_top) := fun h ↦ by omega
    have hnot2 : a ≠ V_top := by omega
    have hnot3 : a ≠ 2 * V_top := by omega
    have hval : doubleCancelMoebiusWeight V_top a = 0 := by
      unfold doubleCancelMoebiusWeight
      simp [hnot1, hnot2, hnot3]
    rw [hval, abs_zero]
  rw [← Finset.sum_subset hsub hzero]
  have h2V_notmem : 2 * V_top ∉ insert V_top (Finset.Ico 1 V_top) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hV_notmem : V_top ∉ Finset.Ico 1 V_top := by simp
  dsimp [T]
  rw [Finset.sum_insert h2V_notmem, Finset.sum_insert hV_notmem]
  have h2V_le : |doubleCancelMoebiusWeight V_top (2 * V_top)| ≤ 16 * (V_top : ℝ) :=
    abs_doubleCancelMoebiusWeight_le hVt (2 * V_top)
  have hV_le : |doubleCancelMoebiusWeight V_top V_top| ≤ 16 * (V_top : ℝ) :=
    abs_doubleCancelMoebiusWeight_le hVt V_top
  have hIco_le : ∑ a ∈ Finset.Ico 1 V_top, |doubleCancelMoebiusWeight V_top a| ≤ (V_top : ℝ) := by
    calc
      ∑ a ∈ Finset.Ico 1 V_top, |doubleCancelMoebiusWeight V_top a|
          = ∑ a ∈ Finset.Ico 1 V_top, |(ArithmeticFunction.moebius a : ℝ)| := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Finset.mem_Ico] at ha
            have hval : doubleCancelMoebiusWeight V_top a = (ArithmeticFunction.moebius a : ℝ) := by
              unfold doubleCancelMoebiusWeight
              simp [ha.1, ha.2]
            rw [hval]
      _ ≤ ∑ _a ∈ Finset.Ico 1 V_top, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
      _ = ((Finset.Ico 1 V_top).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (V_top : ℝ) := by
            rw [Nat.card_Ico]
            exact_mod_cast (by omega : V_top - 1 ≤ V_top)
  linarith

private lemma doubleCancelMoebiusWeight_zero {V_top : ℕ} (hVt : 2 ≤ V_top) :
    doubleCancelMoebiusWeight V_top 0 = 0 := by
  unfold doubleCancelMoebiusWeight
  dsimp only
  split_ifs <;> first | omega | rfl

private lemma sum_Ioc_divisorsAntidiagonal_eq_sum_Icc_Ioc
    (L U M : ℕ) (f : ℕ → ℕ → ℝ)
    (hf0 : ∀ a b : ℕ, M < a → f a b = 0) :
    (∑ k ∈ Finset.Ioc L U, ∑ ab ∈ k.divisorsAntidiagonal, f ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Ioc (L / a) (U / a), f a b := by
  have hfilter :
      ∀ k ∈ Finset.Ioc L U,
        (∑ ab ∈ k.divisorsAntidiagonal, f ab.1 ab.2) =
          ∑ ab ∈ k.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ M), f ab.1 ab.2 := by
    intro k _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    by_cases ha : ab.1 ≤ M
    · simp [ha]
    · simp [ha, hf0 ab.1 ab.2 (Nat.lt_of_not_ge ha)]
  rw [Finset.sum_congr rfl hfilter, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
    (fun y _ ↦ ⟨y.1 * y.2, (y.1, y.2)⟩)
    (fun x hx ↦ ?_)
    (fun y hy ↦ ?_)
    (fun x hx ↦ ?_)
    (fun y hy ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
      Nat.mem_divisorsAntidiagonal, Finset.mem_Icc] at hx ⊢
    rcases hx with ⟨⟨hLk, hkU⟩, ⟨hmul, hk0⟩, haM⟩
    have ha_pos : 0 < x.2.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using hmul.symm))
    have hLa : L < x.2.2 * x.2.1 := by simpa [mul_comm] using hmul.symm ▸ hLk
    have haU : x.2.2 * x.2.1 ≤ U := by simpa [mul_comm] using hmul.symm ▸ hkU
    exact ⟨⟨ha_pos, haM⟩, ⟨(Nat.div_lt_iff_lt_mul ha_pos).mpr hLa, (Nat.le_div_iff_mul_le ha_pos).mpr haU⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_filter,
      Nat.mem_divisorsAntidiagonal] at hy ⊢
    rcases hy with ⟨⟨ha1, haM⟩, ⟨hLy, hyU⟩⟩
    have ha_pos : 0 < y.1 := Nat.lt_of_lt_of_le Nat.zero_lt_one ha1
    have hLy' : L < y.1 * y.2 := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul ha_pos).mp hLy
    have hyU' : y.1 * y.2 ≤ U := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le ha_pos).mp hyU
    have hy0 : y.1 * y.2 ≠ 0 := by omega
    exact ⟨⟨hLy', hyU'⟩, ⟨trivial, hy0⟩, haM⟩
  · rcases x with ⟨k, ⟨a, b⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    have hmul : a * b = k := hx.2.1.1
    simp [hmul]
  · simp

private lemma andricaSpan_le_nthPrime_of_five_le {n : ℕ} (hp5 : 5 ≤ nthPrime n) :
    andricaSpan n ≤ nthPrime n := by
  have hp5R : (5 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast hp5
  have hsqrt_lt : Real.sqrt (nthPrime n : ℝ) < (nthPrime n : ℝ) / 2 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    nlinarith
  have hfloor_lt : ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ < nthPrime n :=
    (Nat.floor_lt (by positivity)).mpr (by linarith)
  unfold andricaSpan
  omega

private lemma andricaSpan_le_of_nthPrime_eq {n p k : ℕ} (hp : nthPrime n = p)
    (hlt : 2 * Real.sqrt (p : ℝ) < (k : ℝ)) : andricaSpan n ≤ k := by
  have hfl : ⌊2 * Real.sqrt (p : ℝ)⌋₊ < k := (Nat.floor_lt (by positivity)).mpr hlt
  unfold andricaSpan
  rw [hp]
  omega

private lemma andricaSpan_sq_le_of_five_le {n : ℕ} (hp5 : 5 ≤ nthPrime n) :
    ((andricaSpan n : ℝ) ^ 2) ≤ (36 / 7 : ℝ) * (nthPrime n : ℝ) := by
  set p := nthPrime n with hp_def
  have hp_prime : p.Prime := nthPrime_prime n
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rcases le_or_gt 16 p with hp16 | hp_lt16
  · have h4_le_sqrt : (4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast (by omega : 16 ≤ p)
    have hfl_le : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hH_le : (andricaSpan n : ℝ) ≤ (9 / 4 : ℝ) * Real.sqrt (p : ℝ) := by
      unfold andricaSpan
      push_cast
      linarith
    calc
      (andricaSpan n : ℝ) ^ 2 ≤ ((9 / 4 : ℝ) * Real.sqrt (p : ℝ)) ^ 2 := by
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 2
      _ = (81 / 16 : ℝ) * (Real.sqrt (p : ℝ)) ^ 2 := by ring
      _ = (81 / 16 : ℝ) * (p : ℝ) := by rw [Real.sq_sqrt hp_pos.le]
      _ ≤ (36 / 7 : ℝ) * (p : ℝ) := by nlinarith
  · interval_cases p <;> norm_num at hp_prime
    · have hlt : 2 * Real.sqrt ((5 : ℕ) : ℝ) < (5 : ℕ) := by
        have h : Real.sqrt ((5 : ℕ) : ℝ) < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        push_cast at h ⊢; linarith
      have hHR : (andricaSpan n : ℝ) ≤ 5 := by
        exact_mod_cast andricaSpan_le_of_nthPrime_eq hp_def.symm hlt
      nlinarith
    · have hlt : 2 * Real.sqrt ((7 : ℕ) : ℝ) < (6 : ℕ) := by
        have h : Real.sqrt ((7 : ℕ) : ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        push_cast at h ⊢; linarith
      have hHR : (andricaSpan n : ℝ) ≤ 6 := by
        exact_mod_cast andricaSpan_le_of_nthPrime_eq hp_def.symm hlt
      nlinarith
    · have hlt : 2 * Real.sqrt ((11 : ℕ) : ℝ) < (7 : ℕ) := by
        have h : Real.sqrt ((11 : ℕ) : ℝ) < 7 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        push_cast at h ⊢; linarith
      have hHR : (andricaSpan n : ℝ) ≤ 7 := by
        exact_mod_cast andricaSpan_le_of_nthPrime_eq hp_def.symm hlt
      nlinarith
    · have hlt : 2 * Real.sqrt ((13 : ℕ) : ℝ) < (8 : ℕ) := by
        have h : Real.sqrt ((13 : ℕ) : ℝ) < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        push_cast at h ⊢; linarith
      have hHR : (andricaSpan n : ℝ) ≤ 8 := by
        exact_mod_cast andricaSpan_le_of_nthPrime_eq hp_def.symm hlt
      nlinarith

private lemma psi_Ioc_sub_eq {a b : ℕ} (hab : a ≤ b) :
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

private lemma sum_abs_doubleCancelMoebiusWeight_div_le {V_top U : ℕ}
    (hVt : 2 ≤ V_top) (hVtU : V_top ≤ U) :
    ∑ a ∈ Finset.Icc 1 (2 * V_top), |doubleCancelMoebiusWeight V_top a| / (a : ℝ) ≤
      25 + Real.log (U : ℝ) := by
  let T : Finset ℕ := insert (2 * V_top) (insert V_top (Finset.Ico 1 V_top))
  have hsub : T ⊆ Finset.Icc 1 (2 * V_top) := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc] at ha ⊢
    omega
  have hzero : ∀ a ∈ Finset.Icc 1 (2 * V_top), a ∉ T →
      |doubleCancelMoebiusWeight V_top a| / (a : ℝ) = 0 := by
    intro a ha haT
    simp only [Finset.mem_Icc] at ha
    simp only [T, Finset.mem_insert, Finset.mem_Ico] at haT
    have hnot1 : ¬(1 ≤ a ∧ a < V_top) := fun h ↦ by omega
    have hnot2 : a ≠ V_top := by omega
    have hnot3 : a ≠ 2 * V_top := by omega
    have hval : doubleCancelMoebiusWeight V_top a = 0 := by
      unfold doubleCancelMoebiusWeight
      simp [hnot1, hnot2, hnot3]
    simp [hval]
  rw [← Finset.sum_subset hsub hzero]
  have h2V_notmem : 2 * V_top ∉ insert V_top (Finset.Ico 1 V_top) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hV_notmem : V_top ∉ Finset.Ico 1 V_top := by simp
  dsimp [T]
  rw [Finset.sum_insert h2V_notmem, Finset.sum_insert hV_notmem]
  have hV_pos : (0 : ℝ) < (V_top : ℝ) := by positivity
  have h2V_le : |doubleCancelMoebiusWeight V_top (2 * V_top)| / ((2 * V_top : ℕ) : ℝ) ≤ 8 := by
    have h1 := abs_doubleCancelMoebiusWeight_le hVt (2 * V_top)
    have h2 : ((2 * V_top : ℕ) : ℝ) = 2 * (V_top : ℝ) := by push_cast; ring
    rw [h2, div_le_iff₀ (by positivity)]
    linarith
  have hV_le : |doubleCancelMoebiusWeight V_top V_top| / (V_top : ℝ) ≤ 16 := by
    have h1 := abs_doubleCancelMoebiusWeight_le hVt V_top
    rw [div_le_iff₀ hV_pos]
    linarith
  have hIco_le : ∑ a ∈ Finset.Ico 1 V_top, |doubleCancelMoebiusWeight V_top a| / (a : ℝ) ≤
      1 + Real.log (U : ℝ) := by
    have hIco_eq : Finset.Ico 1 V_top = Finset.Icc 1 (V_top - 1) := by
      ext a
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hsum1 :
        ∑ a ∈ Finset.Ico 1 V_top, |doubleCancelMoebiusWeight V_top a| / (a : ℝ) ≤
          ∑ a ∈ Finset.Icc 1 (V_top - 1), (1 : ℝ) / (a : ℝ) := by
      rw [← hIco_eq]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [Finset.mem_Ico] at ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hval : doubleCancelMoebiusWeight V_top a = (ArithmeticFunction.moebius a : ℝ) := by
        unfold doubleCancelMoebiusWeight
        simp [ha.1, ha.2]
      rw [hval]
      refine div_le_div_of_nonneg_right ?_ ha_pos.le
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
    have hharm : (∑ a ∈ Finset.Icc 1 (V_top - 1), (1 : ℝ) / (a : ℝ)) = (harmonic (V_top - 1) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [one_div]
    have hharm_le : (harmonic (V_top - 1) : ℝ) ≤ 1 + Real.log ((V_top - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (V_top - 1)
    have hlog_le : Real.log ((V_top - 1 : ℕ) : ℝ) ≤ Real.log (U : ℝ) := by
      refine Real.log_le_log ?_ ?_
      · exact_mod_cast (by omega : 0 < V_top - 1)
      · exact_mod_cast (by omega : V_top - 1 ≤ U)
    linarith
  linarith

private lemma abs_doubleCancelTypeI1_sub_span_le {n V_top : ℕ}
    (hVt2 : 2 ≤ V_top) (hVtp : 2 * V_top ≤ nthPrime n) :
    |(∑ k ∈ counterexampleInterval n,
        ∑ ab ∈ k.divisorsAntidiagonal,
          doubleCancelMoebiusWeight V_top ab.1 * Real.log (ab.2 : ℝ)) -
        (andricaSpan n : ℝ)| ≤
      (36 / 7 : ℝ) * (25 + Real.log (counterexampleUpper n : ℝ)) +
        (1 + Real.log (counterexampleUpper n : ℝ)) * (33 * (V_top : ℝ)) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set μ_tilde := doubleCancelMoebiusWeight V_top
  have hp_prime : p.Prime := nthPrime_prime n
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : 4 ≤ p := by omega
    have hp4_eq : p = 4 := by omega
    have hnp : ¬ Nat.Prime 4 := by norm_num
    exact hnp (hp4_eq ▸ hp_prime)
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hpU : p ≤ U := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hH_le_p : H ≤ p := andricaSpan_le_nthPrime_of_five_le hp5
  have hH_sq_le : (H : ℝ) ^ 2 ≤ (36 / 7 : ℝ) * (p : ℝ) := andricaSpan_sq_le_of_five_le hp5
  have hw := doubleCancelMoebiusWeight_properties hVt2
  have hw_sum0 : (∑ a ∈ Finset.Icc 1 (2 * V_top), μ_tilde a / (a : ℝ)) = 0 := hw.1
  have hw_sum1 : (∑ a ∈ Finset.Icc 1 (2 * V_top), μ_tilde a * Real.log (a : ℝ) / (a : ℝ)) = -1 := hw.2.1
  have hw_supp : ∀ a : ℕ, 2 * V_top < a → μ_tilde a = 0 := hw.2.2.1
  have hT₁_swap :
      (∑ k ∈ counterexampleInterval n,
        ∑ ab ∈ k.divisorsAntidiagonal, μ_tilde ab.1 * Real.log (ab.2 : ℝ)) =
      ∑ a ∈ Finset.Icc 1 (2 * V_top), μ_tilde a * ∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ) := by
    rw [counterexampleInterval]
    have hswap := sum_Ioc_divisorsAntidiagonal_eq_sum_Icc_Ioc p U (2 * V_top)
      (fun a b ↦ μ_tilde a * Real.log (b : ℝ)) (fun a _ ha ↦ by rw [hw_supp a ha, zero_mul])
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  have hH_eq :
      (H : ℝ) = ∑ a ∈ Finset.Icc 1 (2 * V_top),
        μ_tilde a * (((H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))) := by
    have h1 :
        ∑ a ∈ Finset.Icc 1 (2 * V_top),
            μ_tilde a * (((H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))) =
          (H : ℝ) * Real.log (p : ℝ) * (∑ a ∈ Finset.Icc 1 (2 * V_top), μ_tilde a / (a : ℝ)) -
            (H : ℝ) * (∑ a ∈ Finset.Icc 1 (2 * V_top), μ_tilde a * Real.log (a : ℝ) / (a : ℝ)) := by
      have hcongr :
          ∑ a ∈ Finset.Icc 1 (2 * V_top),
              μ_tilde a * (((H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))) =
            ∑ a ∈ Finset.Icc 1 (2 * V_top),
              ((H : ℝ) * Real.log (p : ℝ) * (μ_tilde a / (a : ℝ)) -
                (H : ℝ) * (μ_tilde a * Real.log (a : ℝ) / (a : ℝ))) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_Icc] at ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        rw [Real.log_div hp_pos.ne' ha_pos.ne']
        ring
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, hw_sum0, hw_sum1]
    ring
  have hT₁_sub_eq :
      (∑ k ∈ counterexampleInterval n,
          ∑ ab ∈ k.divisorsAntidiagonal, μ_tilde ab.1 * Real.log (ab.2 : ℝ)) - (H : ℝ) =
        ∑ a ∈ Finset.Icc 1 (2 * V_top),
          μ_tilde a *
            ((∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
              ((H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))) := by
    rw [hT₁_swap]
    conv_lhs => rhs; rw [hH_eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hT₁_term_bound :
      ∀ a ∈ Finset.Icc 1 (2 * V_top),
        |(∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
            ((H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))| ≤
          ((H : ℝ) ^ 2 / (p : ℝ)) / (a : ℝ) + (H : ℝ) / (p : ℝ) + Real.log (U : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hpa_ge1 : 1 ≤ (p : ℝ) / (a : ℝ) := by
      rw [one_le_div ha_pos]
      exact_mod_cast (le_trans ha.2 hVtp)
    have hpa_le_U : (p : ℝ) / (a : ℝ) ≤ (U : ℝ) := by
      calc
        (p : ℝ) / (a : ℝ) ≤ (p : ℝ) / 1 := by
              refine div_le_div_of_nonneg_left hp_pos.le (by norm_num) ?_
              exact_mod_cast ha.1
        _ = (p : ℝ) := div_one _
        _ ≤ (U : ℝ) := by exact_mod_cast hpU
    have hlog_pa_nonneg : 0 ≤ Real.log ((p : ℝ) / (a : ℝ)) := Real.log_nonneg hpa_ge1
    have hlog_pa_le_U : Real.log ((p : ℝ) / (a : ℝ)) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by positivity) hpa_le_U
    have hcard_eq : ((U / a - p / a : ℕ) : ℝ) =
        (H : ℝ) / (a : ℝ) - ((((U % a : ℕ) : ℝ) - ((p % a : ℕ) : ℝ)) / (a : ℝ)) := by
      have hsub_cast : ((U / a - p / a : ℕ) : ℝ) = ((U / a : ℕ) : ℝ) - ((p / a : ℕ) : ℝ) :=
        Nat.cast_sub (Nat.div_le_div_right hpU)
      have hU_dm : (a : ℝ) * ((U / a : ℕ) : ℝ) + ((U % a : ℕ) : ℝ) = (U : ℝ) := by
        exact_mod_cast Nat.div_add_mod U a
      have hp_dm : (a : ℝ) * ((p / a : ℕ) : ℝ) + ((p % a : ℕ) : ℝ) = (p : ℝ) := by
        exact_mod_cast Nat.div_add_mod p a
      have hUpH : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      rw [hsub_cast]
      field_simp [ha_pos.ne']
      linarith only [hU_dm, hp_dm, hUpH]
    have hrem_abs : |(((U % a : ℕ) : ℝ) - ((p % a : ℕ) : ℝ)) / (a : ℝ)| ≤ 1 := by
      have hUm : ((U % a : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast Nat.mod_lt U (by omega : 0 < a)
      have hpm : ((p % a : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast Nat.mod_lt p (by omega : 0 < a)
      rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos, abs_le]
      exact ⟨by linarith only [hUm, hpm], by linarith only [hUm, hpm]⟩
    have hcard_le : ((U / a - p / a : ℕ) : ℝ) ≤ (H : ℝ) / (a : ℝ) + 1 := by
      have h1 := (abs_le.mp hrem_abs).1
      linarith only [hcard_eq, h1]
    have hlog_Up_le : Real.log ((U : ℝ) / (p : ℝ)) ≤ (H : ℝ) / (p : ℝ) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hU_pos hp_pos)
      have hUpH : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      have hdiv : (U : ℝ) / (p : ℝ) - 1 = (H : ℝ) / (p : ℝ) := by
        field_simp [hp_pos.ne']
        linarith only [hUpH]
      linarith only [hle, hdiv]
    have hsum_log_diff :
        |(∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
            ((U / a - p / a : ℕ) : ℝ) * Real.log ((p : ℝ) / (a : ℝ))| ≤
          ((U / a - p / a : ℕ) : ℝ) * ((H : ℝ) / (p : ℝ)) := by
      have hconst :
          ((U / a - p / a : ℕ) : ℝ) * Real.log ((p : ℝ) / (a : ℝ)) =
            ∑ _b ∈ Finset.Ioc (p / a) (U / a), Real.log ((p : ℝ) / (a : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      rw [hconst, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le :
          ∀ b ∈ Finset.Ioc (p / a) (U / a),
            |Real.log (b : ℝ) - Real.log ((p : ℝ) / (a : ℝ))| ≤ (H : ℝ) / (p : ℝ) := by
        intro b hb
        rw [Finset.mem_Ioc] at hb
        have hpa_lt_b : (p : ℝ) / (a : ℝ) < (b : ℝ) := by
          rw [div_lt_iff₀ ha_pos]
          exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega : 0 < a)).mp hb.1
        have hb_le_Ua : (b : ℝ) ≤ (U : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]
          exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hb.2
        have hb_pos : (0 : ℝ) < (b : ℝ) := lt_trans (by positivity) hpa_lt_b
        have hdiff_nonneg : 0 ≤ Real.log (b : ℝ) - Real.log ((p : ℝ) / (a : ℝ)) :=
          sub_nonneg.mpr (Real.log_le_log (by positivity) hpa_lt_b.le)
        have hdiff_le :
            Real.log (b : ℝ) - Real.log ((p : ℝ) / (a : ℝ)) ≤ Real.log ((U : ℝ) / (p : ℝ)) := by
          have hlog_b_le : Real.log (b : ℝ) ≤ Real.log ((U : ℝ) / (a : ℝ)) :=
            Real.log_le_log hb_pos hb_le_Ua
          have hlog_eq :
              Real.log ((U : ℝ) / (a : ℝ)) - Real.log ((p : ℝ) / (a : ℝ)) =
                Real.log ((U : ℝ) / (p : ℝ)) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1
            field_simp [ha_pos.ne', hp_pos.ne']
          linarith only [hlog_b_le, hlog_eq]
        rw [abs_of_nonneg hdiff_nonneg]
        exact hdiff_le.trans hlog_Up_le
      calc
        ∑ b ∈ Finset.Ioc (p / a) (U / a), |Real.log (b : ℝ) - Real.log ((p : ℝ) / (a : ℝ))|
            ≤ ∑ _b ∈ Finset.Ioc (p / a) (U / a), (H : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm_le
        _ = ((U / a - p / a : ℕ) : ℝ) * ((H : ℝ) / (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    have hsplit_eq :
        (∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
            ((H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ)) =
          ((∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
              ((U / a - p / a : ℕ) : ℝ) * Real.log ((p : ℝ) / (a : ℝ))) +
            (((U / a - p / a : ℕ) : ℝ) - (H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ)) := by
      ring
    have hpart1 :
        ((U / a - p / a : ℕ) : ℝ) * ((H : ℝ) / (p : ℝ)) ≤
          ((H : ℝ) ^ 2 / (p : ℝ)) / (a : ℝ) + (H : ℝ) / (p : ℝ) := by
      have h1 : ((U / a - p / a : ℕ) : ℝ) * ((H : ℝ) / (p : ℝ)) ≤
          ((H : ℝ) / (a : ℝ) + 1) * ((H : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have h2 : ((H : ℝ) / (a : ℝ) + 1) * ((H : ℝ) / (p : ℝ)) =
          ((H : ℝ) ^ 2 / (p : ℝ)) / (a : ℝ) + (H : ℝ) / (p : ℝ) := by
        field_simp [ha_pos.ne', hp_pos.ne']
      linarith only [h1, h2]
    have hpart2 :
        |(((U / a - p / a : ℕ) : ℝ) - (H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))| ≤
          Real.log (U : ℝ) := by
      have hdiff_abs : |((U / a - p / a : ℕ) : ℝ) - (H : ℝ) / (a : ℝ)| ≤ 1 := by
        have hsub : ((U / a - p / a : ℕ) : ℝ) - (H : ℝ) / (a : ℝ) =
            -((((U % a : ℕ) : ℝ) - ((p % a : ℕ) : ℝ)) / (a : ℝ)) := by linarith only [hcard_eq]
        rw [hsub, abs_neg]
        exact hrem_abs
      rw [abs_mul, abs_of_nonneg hlog_pa_nonneg]
      calc
        |((U / a - p / a : ℕ) : ℝ) - (H : ℝ) / (a : ℝ)| * Real.log ((p : ℝ) / (a : ℝ))
            ≤ 1 * Real.log (U : ℝ) := mul_le_mul hdiff_abs hlog_pa_le_U hlog_pa_nonneg zero_le_one
        _ = Real.log (U : ℝ) := one_mul _
    rw [hsplit_eq]
    calc
      |((∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
            ((U / a - p / a : ℕ) : ℝ) * Real.log ((p : ℝ) / (a : ℝ))) +
          (((U / a - p / a : ℕ) : ℝ) - (H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))|
          ≤ |(∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
              ((U / a - p / a : ℕ) : ℝ) * Real.log ((p : ℝ) / (a : ℝ))| +
            |(((U / a - p / a : ℕ) : ℝ) - (H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ))| :=
            abs_add_le _ _
      _ ≤ ((H : ℝ) ^ 2 / (p : ℝ)) / (a : ℝ) + (H : ℝ) / (p : ℝ) + Real.log (U : ℝ) := by
            linarith only [hsum_log_diff, hpart1, hpart2]
  rw [hT₁_sub_eq]
  have htri :
      |∑ a ∈ Finset.Icc 1 (2 * V_top),
          μ_tilde a *
            ((∑ b ∈ Finset.Ioc (p / a) (U / a), Real.log (b : ℝ)) -
              ((H : ℝ) / (a : ℝ)) * Real.log ((p : ℝ) / (a : ℝ)))| ≤
        ∑ a ∈ Finset.Icc 1 (2 * V_top),
          |μ_tilde a| *
            (((H : ℝ) ^ 2 / (p : ℝ)) / (a : ℝ) + (H : ℝ) / (p : ℝ) + Real.log (U : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hT₁_term_bound a ha) (abs_nonneg _)
  have hsum_expand :
      (∑ a ∈ Finset.Icc 1 (2 * V_top),
          |μ_tilde a| *
            (((H : ℝ) ^ 2 / (p : ℝ)) / (a : ℝ) + (H : ℝ) / (p : ℝ) + Real.log (U : ℝ))) =
        ((H : ℝ) ^ 2 / (p : ℝ)) * (∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a| / (a : ℝ)) +
          ((H : ℝ) / (p : ℝ) + Real.log (U : ℝ)) * (∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a|) := by
    have hcongr :
        ∑ a ∈ Finset.Icc 1 (2 * V_top),
            |μ_tilde a| *
              (((H : ℝ) ^ 2 / (p : ℝ)) / (a : ℝ) + (H : ℝ) / (p : ℝ) + Real.log (U : ℝ)) =
          ∑ a ∈ Finset.Icc 1 (2 * V_top),
            (((H : ℝ) ^ 2 / (p : ℝ)) * (|μ_tilde a| / (a : ℝ)) +
              ((H : ℝ) / (p : ℝ) + Real.log (U : ℝ)) * |μ_tilde a|) := by
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hHp_le1 : (H : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast hH_le_p
  have hH2p_le : (H : ℝ) ^ 2 / (p : ℝ) ≤ 36 / 7 := by
    rw [div_le_iff₀ hp_pos]
    exact hH_sq_le
  have hL1 : ∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a| ≤ 33 * (V_top : ℝ) :=
    sum_abs_doubleCancelMoebiusWeight_le hVt2
  have hL1_div : ∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a| / (a : ℝ) ≤ 25 + Real.log (U : ℝ) :=
    sum_abs_doubleCancelMoebiusWeight_div_le hVt2 (by omega : V_top ≤ U)
  have hsum1_nonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum2_nonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a| / (a : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hlogU_nonneg : 0 ≤ Real.log (U : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
  have hA :
      ((H : ℝ) ^ 2 / (p : ℝ)) * (∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a| / (a : ℝ)) ≤
        (36 / 7 : ℝ) * (25 + Real.log (U : ℝ)) :=
    mul_le_mul hH2p_le hL1_div hsum2_nonneg (by norm_num)
  have hB :
      ((H : ℝ) / (p : ℝ) + Real.log (U : ℝ)) * (∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a|) ≤
        (1 + Real.log (U : ℝ)) * (33 * (V_top : ℝ)) :=
    mul_le_mul (by linarith only [hHp_le1]) hL1 hsum1_nonneg (by linarith only [hlogU_nonneg])
  linarith only [htri, hsum_expand, hA, hB]

private lemma abs_doubleCancelTypeI2_le {n V V_top : ℕ}
    (hV1 : 1 ≤ V) (hVt2 : 2 ≤ V_top) (hVp : V ≤ nthPrime n) :
    |∑ k ∈ counterexampleInterval n,
        ∑ cm ∈ k.divisorsAntidiagonal,
          genVaughanTypeICoeff V (doubleCancelMoebiusWeight V_top) cm.1| ≤
      33 * (V_top : ℝ) * (V : ℝ) * Real.log (counterexampleUpper n : ℝ) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set μ_tilde := doubleCancelMoebiusWeight V_top
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hpU : p ≤ U := by omega
  have hw := doubleCancelMoebiusWeight_properties hVt2
  have hw_supp : ∀ a : ℕ, 2 * V_top < a → μ_tilde a = 0 := hw.2.2.1
  have hI_coeff_supp : ∀ c : ℕ, 2 * V_top * V < c → genVaughanTypeICoeff V μ_tilde c = 0 := by
    intro c hc
    unfold genVaughanTypeICoeff
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hab
    by_cases ha : ab.1 ≤ 2 * V_top
    · exfalso
      nlinarith only [hab.1.1, hab.2, ha, hc]
    · rw [hw_supp ab.1 (Nat.lt_of_not_ge ha), zero_mul]
  have hT₂_swap :
      (∑ k ∈ counterexampleInterval n,
          ∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1) =
        ∑ c ∈ Finset.Icc 1 (2 * V_top * V),
          genVaughanTypeICoeff V μ_tilde c * (((U / c : ℕ) : ℝ) - ((p / c : ℕ) : ℝ)) := by
    rw [counterexampleInterval]
    have hswap := sum_Ioc_divisorsAntidiagonal_eq_sum_Icc_Ioc p U (2 * V_top * V)
      (fun c _ ↦ genVaughanTypeICoeff V μ_tilde c)
      (fun c _ hc ↦ hI_coeff_supp c hc)
    rw [hswap]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub (Nat.div_le_div_right hpU)]
    ring
  have hT₂_rem :
      (∑ k ∈ counterexampleInterval n,
          ∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1) =
        ∑ c ∈ Finset.Icc 1 (2 * V_top * V),
          -genVaughanTypeICoeff V μ_tilde c *
            ((((U % c : ℕ) : ℝ) - ((p % c : ℕ) : ℝ)) / (c : ℝ)) := by
    have hmain0 :
        (∑ c ∈ Finset.Icc 1 (2 * V_top * V),
          genVaughanTypeICoeff V μ_tilde c * ((H : ℝ) / (c : ℝ))) = 0 := by
      have hcongr :
          ∑ c ∈ Finset.Icc 1 (2 * V_top * V),
              genVaughanTypeICoeff V μ_tilde c * ((H : ℝ) / (c : ℝ)) =
            (H : ℝ) * ∑ c ∈ Finset.Icc 1 (2 * V_top * V),
              genVaughanTypeICoeff V μ_tilde c / (c : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hcongr, sum_genVaughanTypeICoeff_doubleCancel_div_eq_zero hV1 hVt2, mul_zero]
    have hcongr2 :
        (∑ k ∈ counterexampleInterval n,
            ∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1) =
          (∑ c ∈ Finset.Icc 1 (2 * V_top * V),
              genVaughanTypeICoeff V μ_tilde c * ((H : ℝ) / (c : ℝ))) +
            ∑ c ∈ Finset.Icc 1 (2 * V_top * V),
              -genVaughanTypeICoeff V μ_tilde c *
                ((((U % c : ℕ) : ℝ) - ((p % c : ℕ) : ℝ)) / (c : ℝ)) := by
      rw [hT₂_swap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_Icc] at hc
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hU_dm : (c : ℝ) * ((U / c : ℕ) : ℝ) + ((U % c : ℕ) : ℝ) = (U : ℝ) := by
        exact_mod_cast Nat.div_add_mod U c
      have hp_dm : (c : ℝ) * ((p / c : ℕ) : ℝ) + ((p % c : ℕ) : ℝ) = (p : ℝ) := by
        exact_mod_cast Nat.div_add_mod p c
      have hUpH : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
      have hdiff :
          ((U / c : ℕ) : ℝ) - ((p / c : ℕ) : ℝ) =
            (H : ℝ) / (c : ℝ) - ((((U % c : ℕ) : ℝ) - ((p % c : ℕ) : ℝ)) / (c : ℝ)) := by
        field_simp [hc_pos.ne']
        linarith only [hU_dm, hp_dm, hUpH]
      rw [hdiff]
      ring
    rw [hcongr2, hmain0, zero_add]
  rw [hT₂_rem]
  have htri1 :
      |∑ c ∈ Finset.Icc 1 (2 * V_top * V),
          -genVaughanTypeICoeff V μ_tilde c *
            ((((U % c : ℕ) : ℝ) - ((p % c : ℕ) : ℝ)) / (c : ℝ))| ≤
        ∑ c ∈ Finset.Icc 1 (2 * V_top * V), |genVaughanTypeICoeff V μ_tilde c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc ↦ ?_)
    rw [Finset.mem_Icc] at hc
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hrem : |(((U % c : ℕ) : ℝ) - ((p % c : ℕ) : ℝ)) / (c : ℝ)| ≤ 1 := by
      have hUm : ((U % c : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast Nat.mod_lt U (by omega : 0 < c)
      have hpm : ((p % c : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast Nat.mod_lt p (by omega : 0 < c)
      rw [abs_div, abs_of_pos hc_pos, div_le_one hc_pos, abs_le]
      exact ⟨by linarith only [hUm, hpm], by linarith only [hUm, hpm]⟩
    rw [abs_mul, abs_neg]
    calc
      |genVaughanTypeICoeff V μ_tilde c| * |(((U % c : ℕ) : ℝ) - ((p % c : ℕ) : ℝ)) / (c : ℝ)|
          ≤ |genVaughanTypeICoeff V μ_tilde c| * 1 :=
            mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
      _ = |genVaughanTypeICoeff V μ_tilde c| := mul_one _
  have hterm_le :
      ∑ c ∈ Finset.Icc 1 (2 * V_top * V), |genVaughanTypeICoeff V μ_tilde c| ≤
        ∑ c ∈ Finset.Icc 1 (2 * V_top * V),
          ∑ ab ∈ c.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ 2 * V_top ∧ ab.2 ≤ V),
            |μ_tilde ab.1| * ArithmeticFunction.vonMangoldt ab.2 := by
    refine Finset.sum_le_sum fun c _ ↦ ?_
    unfold genVaughanTypeICoeff
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun ab _ ↦ ?_
    by_cases hb : ab.2 ≤ V
    · by_cases ha : ab.1 ≤ 2 * V_top
      · simp [hb, ha, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · have hw0 : μ_tilde ab.1 = 0 := hw_supp ab.1 (Nat.lt_of_not_ge ha)
        simp [hb, ha, hw0]
    · simp [hb]
  have hprod_eq :
      (∑ c ∈ Finset.Icc 1 (2 * V_top * V),
          ∑ ab ∈ c.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ 2 * V_top ∧ ab.2 ≤ V),
            |μ_tilde ab.1| * ArithmeticFunction.vonMangoldt ab.2) =
        (∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a|) *
          (∑ b ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt b) := by
    have hcongr_c :
        ∀ c ∈ Finset.Icc 1 (2 * V_top * V),
          (∑ ab ∈ c.divisorsAntidiagonal.filter (fun ab ↦ ab.1 ≤ 2 * V_top ∧ ab.2 ≤ V),
              |μ_tilde ab.1| * ArithmeticFunction.vonMangoldt ab.2) =
            ∑ ab ∈ (Finset.Icc 1 (2 * V_top) ×ˢ Finset.Icc 1 V).filter (fun ab ↦ ab.1 * ab.2 = c),
              |μ_tilde ab.1| * ArithmeticFunction.vonMangoldt ab.2 := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      have hc0 : c ≠ 0 := by omega
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ab
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hmul, _⟩, ha, hb⟩
        have ha1 : 1 ≤ ab.1 := Nat.pos_of_ne_zero (fun h ↦ hc0 (by simpa [h] using hmul.symm))
        have hb1 : 1 ≤ ab.2 := Nat.pos_of_ne_zero (fun h ↦ hc0 (by simpa [h] using hmul.symm))
        exact ⟨⟨⟨ha1, ha⟩, ⟨hb1, hb⟩⟩, hmul⟩
      · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hmul⟩
        exact ⟨⟨hmul, hc0⟩, ha, hb⟩
    rw [Finset.sum_congr rfl hcongr_c]
    rw [Finset.sum_fiberwise_of_maps_to (fun ab hab ↦ ?_)]
    · rw [Finset.sum_product]
      dsimp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    · simp only [Finset.mem_product, Finset.mem_Icc] at hab ⊢
      exact ⟨Nat.mul_pos hab.1.1 hab.2.1, Nat.mul_le_mul hab.1.2 hab.2.2⟩
  have hsum_lam :
      ∑ b ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt b ≤ (V : ℝ) * Real.log (U : ℝ) := by
    calc
      ∑ b ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt b
          ≤ ∑ _b ∈ Finset.Icc 1 V, Real.log (U : ℝ) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            rw [Finset.mem_Icc] at hb
            have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
            have hbU : (b : ℝ) ≤ (U : ℝ) := by exact_mod_cast (le_trans hb.2 (le_trans hVp hpU))
            exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hb_pos hbU)
      _ = (V : ℝ) * Real.log (U : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have hcard : V + 1 - 1 = V := by omega
            rw [hcard]
  have hL1 : ∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a| ≤ 33 * (V_top : ℝ) :=
    sum_abs_doubleCancelMoebiusWeight_le hVt2
  have hlam_nonneg : 0 ≤ ∑ b ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt b :=
    Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hmul_le :
      (∑ a ∈ Finset.Icc 1 (2 * V_top), |μ_tilde a|) *
          (∑ b ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt b) ≤
        (33 * (V_top : ℝ)) * ((V : ℝ) * Real.log (U : ℝ)) :=
    mul_le_mul hL1 hsum_lam hlam_nonneg (by positivity)
  linarith only [htri1, hterm_le, hprod_eq, hmul_le]

/-- **T140.2 (Explicit All-`n` PNT-Free Double-Cancellation Short-Interval Vaughan Identity)**:
For all `n : ℕ` and `1 ≤ V ≤ p_n`, `2 ≤ V_top`, `2 * V_top ≤ p_n`, both Type-I main terms cancel/evaluate
to `+H` identically, leaving `|(ψ(U_n) - ψ(p_n)) - H + doubleCancelTypeIISum n V V_top| ≤ 100 * V_top * V * (log U_n + 1)`. -/
theorem abs_psi_sub_span_add_doubleCancel_typeII_le {n V V_top : ℕ}
    (hV1 : 1 ≤ V) (hVt2 : 2 ≤ V_top) (hVp : V ≤ nthPrime n) (hVtp : 2 * V_top ≤ nthPrime n) :
    |(Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ)) -
        (andricaSpan n : ℝ) + doubleCancelTypeIISum n V V_top| ≤
      100 * (V_top : ℝ) * (V : ℝ) * (Real.log (counterexampleUpper n : ℝ) + 1) := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set μ_tilde := doubleCancelMoebiusWeight V_top
  have hpU : p ≤ U := by
    dsimp [U, p]
    rw [counterexampleUpper_eq]
    omega
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hU1 : 1 ≤ U := by omega
  have hw := doubleCancelMoebiusWeight_properties hVt2
  have hw_zero : μ_tilde 0 = 0 := doubleCancelMoebiusWeight_zero hVt2
  have hw_beta : ∀ v : ℕ, 1 ≤ v → v < V_top → genVaughanBeta μ_tilde v = 0 := hw.2.2.2
  have hpsi_eq :
      Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) =
        ∑ k ∈ counterexampleInterval n, ArithmeticFunction.vonMangoldt k := by
    rw [counterexampleInterval]
    exact (psi_Ioc_sub_eq hpU).symm
  have hpoint :
      ∀ k ∈ counterexampleInterval n,
        ArithmeticFunction.vonMangoldt k +
            (∑ uv ∈ k.divisorsAntidiagonal.filter (fun uv ↦ V < uv.1 ∧ V_top ≤ uv.2),
              ArithmeticFunction.vonMangoldt uv.1 * genVaughanBeta μ_tilde uv.2) =
          (∑ ab ∈ k.divisorsAntidiagonal, μ_tilde ab.1 * Real.log (ab.2 : ℝ)) -
            (∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1) := by
    intro k hk
    rw [counterexampleInterval, Finset.mem_Ioc] at hk
    have hk_gt : V < k := lt_of_le_of_lt hVp hk.1
    have hk0 : k ≠ 0 := by omega
    have hv := gen_vaughan_vonMangoldt_eq μ_tilde hw_zero hk_gt
    have hbeta_eq :
        (∑ uv ∈ k.divisorsAntidiagonal.filter (fun uv ↦ V < uv.1),
          ArithmeticFunction.vonMangoldt uv.1 * genVaughanBeta μ_tilde uv.2) =
        ∑ uv ∈ k.divisorsAntidiagonal.filter (fun uv ↦ V < uv.1 ∧ V_top ≤ uv.2),
          ArithmeticFunction.vonMangoldt uv.1 * genVaughanBeta μ_tilde uv.2 := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      rw [Nat.mem_divisorsAntidiagonal] at huv
      have hv1 : 1 ≤ uv.2 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using huv.1.symm))
      by_cases hu : V < uv.1
      · by_cases hv_ge : V_top ≤ uv.2
        · simp [hu, hv_ge]
        · have hv0 : genVaughanBeta μ_tilde uv.2 = 0 := hw_beta uv.2 hv1 (Nat.lt_of_not_ge hv_ge)
          simp [hu, hv_ge, hv0]
      · simp [hu]
    linarith only [hv, hbeta_eq]
  set T₁ : ℝ :=
    ∑ k ∈ counterexampleInterval n, ∑ ab ∈ k.divisorsAntidiagonal, μ_tilde ab.1 * Real.log (ab.2 : ℝ)
  set T₂ : ℝ :=
    ∑ k ∈ counterexampleInterval n, ∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1
  have hsum_id :
      (Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ)) - (H : ℝ) + doubleCancelTypeIISum n V V_top =
        (T₁ - (H : ℝ)) - T₂ := by
    have hsum_k :
        (∑ k ∈ counterexampleInterval n, ArithmeticFunction.vonMangoldt k) +
            doubleCancelTypeIISum n V V_top =
          T₁ - T₂ := by
      unfold doubleCancelTypeIISum
      rw [← Finset.sum_add_distrib]
      calc
        ∑ k ∈ counterexampleInterval n,
            (ArithmeticFunction.vonMangoldt k +
              ∑ uv ∈ k.divisorsAntidiagonal.filter (fun uv ↦ V < uv.1 ∧ V_top ≤ uv.2),
                ArithmeticFunction.vonMangoldt uv.1 * genVaughanBeta μ_tilde uv.2)
            = ∑ k ∈ counterexampleInterval n,
                ((∑ ab ∈ k.divisorsAntidiagonal, μ_tilde ab.1 * Real.log (ab.2 : ℝ)) -
                  (∑ cm ∈ k.divisorsAntidiagonal, genVaughanTypeICoeff V μ_tilde cm.1)) :=
              Finset.sum_congr rfl hpoint
        _ = T₁ - T₂ := by dsimp [T₁, T₂]; rw [Finset.sum_sub_distrib]
    rw [hpsi_eq]
    linarith only [hsum_k]
  have hT₁_abs :
      |T₁ - (H : ℝ)| ≤
        (36 / 7 : ℝ) * (25 + Real.log (U : ℝ)) + (1 + Real.log (U : ℝ)) * (33 * (V_top : ℝ)) :=
    abs_doubleCancelTypeI1_sub_span_le hVt2 hVtp
  have hT₂_abs : |T₂| ≤ 33 * (V_top : ℝ) * (V : ℝ) * Real.log (U : ℝ) :=
    abs_doubleCancelTypeI2_le hV1 hVt2 hVp
  have hVtR : (2 : ℝ) ≤ (V_top : ℝ) := by exact_mod_cast hVt2
  have hVR : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
  have hlogU_nonneg : 0 ≤ Real.log (U : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hU1)
  have hVtV : (V_top : ℝ) ≤ (V_top : ℝ) * (V : ℝ) := le_mul_of_one_le_right (by positivity) hVR
  have h2VtV : (2 : ℝ) ≤ (V_top : ℝ) * (V : ℝ) := le_trans hVtR hVtV
  have hconst_part :
      (36 / 7 : ℝ) * 25 + 33 * (V_top : ℝ) ≤ 100 * (V_top : ℝ) * (V : ℝ) := by
    nlinarith only [hVtV, h2VtV]
  have hlog_part :
      (36 / 7 : ℝ) * Real.log (U : ℝ) + 33 * (V_top : ℝ) * Real.log (U : ℝ) +
          33 * (V_top : ℝ) * (V : ℝ) * Real.log (U : ℝ) ≤
        100 * (V_top : ℝ) * (V : ℝ) * Real.log (U : ℝ) := by
    have hsum_coeff :
        (36 / 7 : ℝ) + 33 * (V_top : ℝ) + 33 * (V_top : ℝ) * (V : ℝ) ≤
          100 * (V_top : ℝ) * (V : ℝ) := by
      linarith only [hVtV, h2VtV]
    have hmul := mul_le_mul_of_nonneg_right hsum_coeff hlogU_nonneg
    linarith only [hmul]
  rw [hsum_id]
  calc
    |(T₁ - (H : ℝ)) - T₂| ≤ |T₁ - (H : ℝ)| + |T₂| := abs_sub _ _
    _ ≤ ((36 / 7 : ℝ) * (25 + Real.log (U : ℝ)) + (1 + Real.log (U : ℝ)) * (33 * (V_top : ℝ))) +
          33 * (V_top : ℝ) * (V : ℝ) * Real.log (U : ℝ) := add_le_add hT₁_abs hT₂_abs
    _ = ((36 / 7 : ℝ) * 25 + 33 * (V_top : ℝ)) +
          ((36 / 7 : ℝ) * Real.log (U : ℝ) + 33 * (V_top : ℝ) * Real.log (U : ℝ) +
            33 * (V_top : ℝ) * (V : ℝ) * Real.log (U : ℝ)) := by ring
    _ ≤ 100 * (V_top : ℝ) * (V : ℝ) + 100 * (V_top : ℝ) * (V : ℝ) * Real.log (U : ℝ) :=
          add_le_add hconst_part hlog_part
    _ = 100 * (V_top : ℝ) * (V : ℝ) * (Real.log (U : ℝ) + 1) := by ring

private lemma psi_sub_le_two_log_sq_add_log_of_not_andricaAt {n : ℕ}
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
    rw [← psi_Ioc_sub_eq hU1_le_U]
    have hIoc : Finset.Ioc U1 U = {U} := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hIoc, Finset.sum_singleton]
  have hstep_le : ArithmeticFunction.vonMangoldt U ≤ Real.log (U : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  linarith only [hpsi1, hlog_U1_le, hstep, hstep_le]

private lemma eventually_two_log_sq_add_log_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      2 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 + Real.log (counterexampleUpper n : ℝ) <
        (ε / 2) * (andricaSpan n : ℝ) := by
  let M : ℕ := Nat.ceil ((272 / ε) ^ (4 : ℕ)) + 3
  rw [Filter.eventually_atTop]
  refine ⟨M, fun n hn ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  have hp_ge_n : n + 2 ≤ p := Nat.add_two_le_nth_prime n
  have hM_ge : (272 / ε) ^ (4 : ℕ) < (p : ℝ) := by
    have h1 : (272 / ε) ^ (4 : ℕ) ≤ (Nat.ceil ((272 / ε) ^ (4 : ℕ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((272 / ε) ^ (4 : ℕ)) : ℝ) + 3 ≤ (M : ℝ) := by exact_mod_cast le_rfl
    have h3 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4 : (n : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hp_ge_n
    linarith only [h1, h2, h3, h4]
  have hp5 : 5 ≤ p := by
    have hM3 : 3 ≤ M := by omega
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hU_eq : U = p + andricaSpan n := by
    dsimp [U, p]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hU_le_2p : (U : ℝ) ≤ 2 * (p : ℝ) := by
    have hH : andricaSpan n ≤ p := andricaSpan_le_nthPrime_of_five_le hp5
    exact_mod_cast (by omega : U ≤ 2 * p)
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
    have hsq : (Real.log (U : ℝ)) ^ 2 ≤ (8 * q8) ^ 2 := sq_le_sq' (by linarith only [hlogU_nonneg, hlogU_le]) hlogU_le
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

/-- **T140.3 (Endgame Gateway `3V` — PNT-Free, GRH-Free Pure Bilinear Type-II Short-Interval Gateway)**:
Whenever `V_top n * V n * (log U_n + 1) = o(H)` (e.g. `V_top * V ≤ p_n^{1/2 - δ}`), bounding the pure
bilinear Type-II sum `doubleCancelTypeIISum n (V n) (V_top n) ≤ (1 - ε) * H` implies `∀ᶠ n in atTop, AndricaAt n`. -/
theorem exists_doubleCancel_pure_typeII_shortInterval_gateway
    (V V_top : ℕ → ℕ)
    (hV : ∀ᶠ n in Filter.atTop,
      1 ≤ V n ∧ 2 ≤ V_top n ∧ V n ≤ nthPrime n ∧ 2 * V_top n ≤ nthPrime n)
    (herr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop,
      (V_top n : ℝ) * (V n : ℝ) * (Real.log (counterexampleUpper n : ℝ) + 1) ≤
        δ * (andricaSpan n : ℝ))
    (htypeII : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop,
      doubleCancelTypeIISum n (V n) (V_top n) ≤ (1 - ε) * (andricaSpan n : ℝ)) :
    ∀ᶠ n in Filter.atTop, AndricaAt n := by
  obtain ⟨ε, hε, hT2⟩ := htypeII
  have herr_eps := herr (ε / 200) (by positivity)
  have hlog_eps := eventually_two_log_sq_add_log_lt hε
  filter_upwards [hV, herr_eps, hT2, hlog_eps] with n hnV hner hnT2 hnlog
  by_contra hnot
  have hvaughan :=
    abs_psi_sub_span_add_doubleCancel_typeII_le hnV.1 hnV.2.1 hnV.2.2.1 hnV.2.2.2
  have hvaughan_low :
      -(100 * (V_top n : ℝ) * (V n : ℝ) * (Real.log (counterexampleUpper n : ℝ) + 1)) ≤
        (Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ)) -
          (andricaSpan n : ℝ) + doubleCancelTypeIISum n (V n) (V_top n) :=
    (abs_le.mp hvaughan).1
  have h100_le :
      100 * (V_top n : ℝ) * (V n : ℝ) * (Real.log (counterexampleUpper n : ℝ) + 1) ≤
        (ε / 2) * (andricaSpan n : ℝ) := by
    linarith only [hner]
  have hpsi_upper := psi_sub_le_two_log_sq_add_log_of_not_andricaAt hnot
  linarith only [hvaughan_low, h100_le, hnT2, hnlog, hpsi_upper]

end Andrica
