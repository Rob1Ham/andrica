import Andrica.ContextualBitCollarsAndEqualWings
import Andrica.DisjointHolderFourthMomentAndProductCototient
import Andrica.DoubleCancelShortIntervalVaughan
import Andrica.KusminLandauAndWeylDiff

/-!
# Task `T182` — Short-Interval Quartic 4-Point Stirling Expansion, `2M`-Complement Cosine Pairing & Narrow Sub-Band `[14/30, 1/2]` Split

Isolated Neon proof task (`Andrica/Tasks/T182_NarrowSubBandQuarticAndMidpointCosine.lean`).
Read `Andrica/ContextualBitCollarsAndEqualWings.lean` (`T160.5`: `midpoint_pair_cos_phase_decomp`),
`Andrica/DisjointHolderFourthMomentAndProductCototient.lean` (`T165.2`: `sum_mul_disjoint_cofactor_window_pow_four_le_holder`),
`Andrica/DoubleCancelShortIntervalVaughan.lean` (`T140`, lines `19–132`: `doubleCancelTypeIISum`,
`sum_Ioc_divisorsAntidiagonal_eq_sum_Icc_Ioc`), and `Andrica/KusminLandauAndWeylDiff.lean` (`Andrica.Vendor.e`) first!

Gate-0 verified with **`0` violations** (`v_stirling = 0, v_exp_pair = 0`) in
`research/scratch/wave38_gate0_17_30_and_semiprime_sieve.py`:

### Exact Step-by-Step Proof Blueprint:
1. **`T182.1` (`pow_four_card_eq_stirling_binomials`)**:
   For any `k : ℕ`, `(k : ℝ) ^ 4 = (k : ℝ) + 14 * (Nat.choose k 2 : ℝ) + 36 * (Nat.choose k 3 : ℝ) + 24 * (Nat.choose k 4 : ℝ)`!
   *15-Line Proof*:
   - Prove the falling-factorial identities in `ℕ` by induction on `k` (or `Nat.descFactorial_eq_factorial_mul_choose`!):
     `2 * Nat.choose k 2 = k * (k - 1)`, `6 * Nat.choose k 3 = k * (k - 1) * (k - 2)`,
     `24 * Nat.choose k 4 = k * (k - 1) * (k - 2) * (k - 3)` (`check: Nat.choose_zero_right / Nat.choose_succ_succ` by induction on `k`, OR for `k < 4` check `interval_cases k <;> norm_num`, and for `4 ≤ k` cast `Nat.descFactorial k r = r! * k.choose r` via `Nat.descFactorial_eq_factorial_mul_choose k r` where `descFactorial k 4 = k * (k - 1) * (k - 2) * (k - 3)`!)!
   - Cast to `ℝ` (`for 4 ≤ k`, `Nat.cast_sub` converts `k - 1, k - 2, k - 3` to `(k : ℝ) - 1, (k : ℝ) - 2, (k : ℝ) - 3`), and close by `ring`!
2. **`T182.2` (`sum_disjoint_cofactor_window_indicator_pow_four_eq`)**:
   - Direct `Finset.sum_congr` + `Finset.sum_add_distrib` + `Finset.mul_sum` application of `T182.1` to
     `A u := (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P`, decomposing the fourth moment in `T165.2`
     into exact 1-point, 2-point, 3-point, and 4-point short-interval coincidence counts!
3. **`T182.3` (`midpoint_pair_exp_eq_two_mul_exp_mul_cos`)**:
   - Let `φ_avg := y / M + y * j ^ 2 / (M * (M ^ 2 - j ^ 2))` and `φ_diff := y * j / (M ^ 2 - j ^ 2)`.
   - By `midpoint_pair_cos_phase_decomp y hM hm hp` (`T160.5`),
     `y / (M - j) = φ_avg + φ_diff` and `y / (M + j) = φ_avg - φ_diff` (`by linarith` from `sum = 2 * φ_avg` and `diff = 2 * φ_diff`!)!
   - Rewrite `Andrica.Vendor.e (φ_avg + φ_diff) = Andrica.Vendor.e φ_avg * Andrica.Vendor.e φ_diff` and
     `Andrica.Vendor.e (φ_avg - φ_diff) = Andrica.Vendor.e φ_avg * Andrica.Vendor.e (-φ_diff)` (`Andrica.Vendor.e_add`),
   - Unfold `Andrica.Vendor.e` (`Andrica.Vendor.Prelim.LS.e x = Complex.exp (2 * Real.pi * x * Complex.I)` — check exact def in
     `Andrica/Vendor/` via `read_file`!) and apply `Complex.cos` (`2 * Complex.cos z = Complex.exp (z * I) + Complex.exp (-z * I)`
     and `Complex.ofReal_cos`)!
4. **`T182.4` (`doubleCancelTypeIISum_split_around_subband`)**:
   - Unfold `doubleCancelTypeIISum n V V_top`, swap `∑ k ∈ counterexampleInterval n, ∑ uv ∈ k.divisorsAntidiagonal.filter ...`
     with `∑ u ∈ Finset.Ioc V U_n, Λ(u) * ∑ v ∈ (Finset.Ioc (p_n / u) (U_n / u)).filter (V_top ≤ ·), ...`
     (`using Finset.sum_sigma'` + `Finset.sum_bij'` on `(k, (u, v)) ↔ (u, v)` with `k = u * v`, just like lines `84–132` of
     `DoubleCancelShortIntervalVaughan.lean`!),
   - Partition `Finset.Ioc V (counterexampleUpper n)` into three disjoint pieces (`u < V_lo`, `V_lo ≤ u ∧ u ≤ V_hi`, `V_hi < u`)
     via `Finset.sum_filter_add_sum_filter_not` (`when V ≤ V_lo ≤ V_hi ≤ counterexampleUpper n`, `(Finset.Ioc V U_n).filter ...`
     equals `Finset.Ioc V (V_lo - 1)`? Even cleaner: state the three pieces with `Finset.Ioc V V_lo`, `Finset.Ioc V_lo V_hi`,
     `Finset.Ioc V_hi (counterexampleUpper n)` for `V ≤ V_lo` and `V_lo ≤ V_hi` and `V_hi ≤ counterexampleUpper n`, using
     `Finset.Ioc_union_Ioc_eq_Ioc` + `Finset.sum_union` (`Finset.Ioc_disjoint_Ioc_of_le`) — 15 lines total!)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma pow_two_eq_stirling_binomials (k : ℕ) :
    (k : ℝ) ^ 2 = (k : ℝ) + 2 * (Nat.choose k 2 : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hpow : ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by
        push_cast; ring
      rw [hpow, ih, Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      linarith

private lemma pow_three_eq_stirling_binomials (k : ℕ) :
    (k : ℝ) ^ 3 = (k : ℝ) + 6 * (Nat.choose k 2 : ℝ) + 6 * (Nat.choose k 3 : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h2 := pow_two_eq_stirling_binomials k
      have hpow : ((k + 1 : ℕ) : ℝ) ^ 3 =
          (k : ℝ) ^ 3 + 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1 := by
        push_cast; ring
      rw [hpow, ih, h2, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      linarith

/-- **T182.1 (Exact 4-Point Stirling–Binomial Expansion of `k^4`)**:
For every `k : ℕ`, `(k : ℝ)^4 = k + 14 * C(k, 2) + 36 * C(k, 3) + 24 * C(k, 4)`. -/
theorem pow_four_card_eq_stirling_binomials (k : ℕ) :
    (k : ℝ) ^ 4 =
      (k : ℝ) +
        14 * (Nat.choose k 2 : ℝ) +
        36 * (Nat.choose k 3 : ℝ) +
        24 * (Nat.choose k 4 : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have h2 := pow_two_eq_stirling_binomials k
      have h3 := pow_three_eq_stirling_binomials k
      have hpow : ((k + 1 : ℕ) : ℝ) ^ 4 =
          (k : ℝ) ^ 4 + 4 * (k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1 := by
        push_cast; ring
      rw [hpow, ih, h3, h2, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ,
        Nat.choose_one_right]
      push_cast
      linarith

/-- **T182.2 (Exact 4-Point Coincidence Expansion of Disjoint Cofactor-Window Fourth Moments)**:
Expands the indicator fourth moment in `T165.2` into 1-, 2-, 3-, and 4-tuple short-interval coincidence sums. -/
theorem sum_disjoint_cofactor_window_indicator_pow_four_eq
    (n : ℕ) (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ u ∈ S, (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card : ℝ) ^ 4) =
      (∑ u ∈ S, (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card : ℝ)) +
      14 * (∑ u ∈ S,
        (Nat.choose (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card) 2 : ℝ)) +
      36 * (∑ u ∈ S,
        (Nat.choose (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card) 3 : ℝ)) +
      24 * (∑ u ∈ S,
        (Nat.choose (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card) 4 : ℝ)) := by
  have hcongr :
      (∑ u ∈ S, (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card : ℝ) ^ 4) =
        ∑ u ∈ S,
          ((((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card : ℝ) +
            14 * (Nat.choose (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card) 2 : ℝ) +
            36 * (Nat.choose (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card) 3 : ℝ) +
            24 * (Nat.choose (((Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter P).card) 4 : ℝ)) :=
    Finset.sum_congr rfl fun u _ ↦ pow_four_card_eq_stirling_binomials _
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **T182.3 (Exact `2M`-Complement Hyperbolic Exponential-to-Cosine Linearization)**:
Pairing `M - j` and `M + j` factors out the flat midpoint phase and isolates the real cosine factor
`2 * cos(2π y j / (M^2 - j^2))`. -/
theorem midpoint_pair_exp_eq_two_mul_exp_mul_cos {M j : ℝ} (y : ℝ)
    (hM : M ≠ 0) (hm : M - j ≠ 0) (hp : M + j ≠ 0) :
    Andrica.Vendor.e (y / (M - j)) + Andrica.Vendor.e (y / (M + j)) =
      2 * Andrica.Vendor.e (y / M + y * j ^ 2 / (M * (M ^ 2 - j ^ 2))) *
        (Real.cos (2 * Real.pi * (y * j / (M ^ 2 - j ^ 2))) : ℂ) := by
  obtain ⟨hadd, hsub⟩ := midpoint_pair_cos_phase_decomp y hM hm hp
  set φ_avg : ℝ := y / M + y * j ^ 2 / (M * (M ^ 2 - j ^ 2))
  set φ_diff : ℝ := y * j / (M ^ 2 - j ^ 2)
  have hadd' : y / (M - j) + y / (M + j) = 2 * φ_avg := by
    dsimp [φ_avg]
    rw [hadd]
    ring
  have hsub' : y / (M - j) - y / (M + j) = 2 * φ_diff := by
    dsimp [φ_diff]
    rw [hsub]
    ring
  have hm_eq : y / (M - j) = φ_avg + φ_diff := by linarith
  have hp_eq : y / (M + j) = φ_avg - φ_diff := by linarith
  rw [hm_eq, hp_eq, sub_eq_add_neg, Andrica.Vendor.e_add φ_avg φ_diff,
    Andrica.Vendor.e_add φ_avg (-φ_diff)]
  have hcos : Andrica.Vendor.e φ_diff + Andrica.Vendor.e (-φ_diff) =
      2 * (Real.cos (2 * Real.pi * φ_diff) : ℂ) := by
    unfold Andrica.Vendor.e
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (φ_diff : ℂ) =
          ((2 * Real.pi * φ_diff : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-φ_diff : ℝ) : ℂ) =
          ((-(2 * Real.pi * φ_diff) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos]
    ring
  rw [← mul_add, hcos]
  ring

/-- **T182.4 (Exact Narrow Sub-Band `(V_lo, V_hi]` Cofactor-Window Isolation in `doubleCancelTypeIISum`)**:
Decomposes `doubleCancelTypeIISum n V V_top` (`T140`) cleanly into `(V, V_lo]`, the target narrow sub-band
`(V_lo, V_hi]` (`e.g. [⌊p_n^{14/30}⌋, p_n / H]`), and `(V_hi, U_n]` in disjoint cofactor-window form. -/
theorem doubleCancelTypeIISum_split_around_subband {n V V_top V_lo V_hi : ℕ}
    (hV_lo : V ≤ V_lo) (hlo_hi : V_lo ≤ V_hi) (hhi_U : V_hi ≤ counterexampleUpper n) :
    doubleCancelTypeIISum n V V_top =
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
            genVaughanBeta (doubleCancelMoebiusWeight V_top) v) := by
  have hswap : doubleCancelTypeIISum n V V_top =
      ∑ u ∈ Finset.Ioc V (counterexampleUpper n),
        ArithmeticFunction.vonMangoldt u *
          ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
            genVaughanBeta (doubleCancelMoebiusWeight V_top) v := by
    unfold doubleCancelTypeIISum counterexampleInterval
    have hmul :
        (∑ u ∈ Finset.Ioc V (counterexampleUpper n),
          ArithmeticFunction.vonMangoldt u *
            ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
              genVaughanBeta (doubleCancelMoebiusWeight V_top) v) =
          ∑ u ∈ Finset.Ioc V (counterexampleUpper n),
            ∑ v ∈ (Finset.Ioc (nthPrime n / u) (counterexampleUpper n / u)).filter (fun v ↦ V_top ≤ v),
              ArithmeticFunction.vonMangoldt u *
                genVaughanBeta (doubleCancelMoebiusWeight V_top) v := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
    rw [hmul, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun x _ ↦ ⟨x.2.1, x.2.2⟩)
      (fun y _ ↦ ⟨y.1 * y.2, (y.1, y.2)⟩)
      (fun x hx ↦ ?_)
      (fun y hy ↦ ?_)
      (fun x hx ↦ ?_)
      (fun y _ ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
        Nat.mem_divisorsAntidiagonal] at hx ⊢
      rcases hx with ⟨⟨hp_lt, hk_le⟩, ⟨hmul_k, hk0⟩, hVu, hVt_le⟩
      have hu_pos : 0 < x.2.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using hmul_k.symm))
      have hv_pos : 1 ≤ x.2.2 := Nat.pos_of_ne_zero (fun h ↦ hk0 (by simpa [h] using hmul_k.symm))
      have hu_le : x.2.1 ≤ counterexampleUpper n := by
        calc
          x.2.1 = x.2.1 * 1 := (mul_one _).symm
          _ ≤ x.2.1 * x.2.2 := Nat.mul_le_mul_left _ hv_pos
          _ = x.1 := hmul_k
          _ ≤ counterexampleUpper n := hk_le
      have hp_mul : nthPrime n < x.2.2 * x.2.1 := by
        simpa [mul_comm] using hmul_k.symm ▸ hp_lt
      have hU_mul : x.2.2 * x.2.1 ≤ counterexampleUpper n := by
        simpa [mul_comm] using hmul_k.symm ▸ hk_le
      exact ⟨⟨hVu, hu_le⟩,
        ⟨⟨(Nat.div_lt_iff_lt_mul hu_pos).mpr hp_mul, (Nat.le_div_iff_mul_le hu_pos).mpr hU_mul⟩,
          hVt_le⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter,
        Nat.mem_divisorsAntidiagonal] at hy ⊢
      rcases hy with ⟨⟨hVu, hu_le⟩, ⟨⟨hp_div, hU_div⟩, hVt_le⟩⟩
      have hu_pos : 0 < y.1 := Nat.lt_of_le_of_lt (Nat.zero_le V) hVu
      have hp_lt : nthPrime n < y.1 * y.2 := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hu_pos).mp hp_div
      have hk_le : y.1 * y.2 ≤ counterexampleUpper n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hu_pos).mp hU_div
      have hk0 : y.1 * y.2 ≠ 0 := by omega
      exact ⟨⟨hp_lt, hk_le⟩, ⟨trivial, hk0⟩, hVu, hVt_le⟩
    · rcases x with ⟨k, ⟨u, v⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
      have hmul_k : u * v = k := hx.2.1.1
      simp [hmul_k]
    · simp
  have hdisj1 : Disjoint (Finset.Ioc V V_lo) (Finset.Ioc V_lo V_hi) :=
    Finset.Ioc_disjoint_Ioc_of_le (le_refl V_lo)
  have hunion1 : Finset.Ioc V V_lo ∪ Finset.Ioc V_lo V_hi = Finset.Ioc V V_hi :=
    Finset.Ioc_union_Ioc_eq_Ioc hV_lo hlo_hi
  have hdisj2 : Disjoint (Finset.Ioc V V_hi) (Finset.Ioc V_hi (counterexampleUpper n)) :=
    Finset.Ioc_disjoint_Ioc_of_le (le_refl V_hi)
  have hunion2 : Finset.Ioc V V_hi ∪ Finset.Ioc V_hi (counterexampleUpper n) =
      Finset.Ioc V (counterexampleUpper n) :=
    Finset.Ioc_union_Ioc_eq_Ioc (hV_lo.trans hlo_hi) hhi_U
  rw [hswap, ← hunion2, Finset.sum_union hdisj2, ← hunion1, Finset.sum_union hdisj1]

end Andrica
