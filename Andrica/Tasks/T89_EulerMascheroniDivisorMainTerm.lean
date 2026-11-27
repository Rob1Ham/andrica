import Andrica.SymmetricDivisorSumIdentity
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Task `T89` — Exact Euler–Mascheroni Short-Interval Divisor Main Term `H * (log p_n + 2γ)` & Fractional Reduction

Isolated Neon proof task (`Andrica/Tasks/T89_EulerMascheroniDivisorMainTerm.lean`).
Read `Andrica/SymmetricDivisorSumIdentity.lean` (`sum_card_divisors_counterexampleInterval_eq`, `T79.2`),
`Mathlib.NumberTheory.Harmonic.EulerMascheroni` (`Real.eulerMascheroniConstant`,
`Real.eulerMascheroniSeq_lt_eulerMascheroniConstant`, `Real.eulerMascheroniConstant_lt_eulerMascheroniSeq'`),
and `Mathlib.NumberTheory.Harmonic.Bounds` (`harmonic_eq_sum_Icc`) first!

Connects our exact discrete symmetric hyperbola divisor identity `T79.2` directly to Mathlib's
`Real.eulerMascheroniConstant` (`γ`):
1. `abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le`: For every `N ≥ 1`,
   `|(∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) - Real.log (N : ℝ) - Real.eulerMascheroniConstant| ≤ 1 / (N : ℝ)`.
2. `andricaDivisorFracSum`: Defines `F_div(n) := ∑ d ∈ Finset.Icc 2 (s + 1), (((U_n % d : ℝ) - (p_n % d : ℝ)) / d)`.
3. `abs_sum_card_divisors_sub_mainTerm_le_abs_frac`: For every `n : ℕ` with `7 ≤ nthPrime n`,
   `|(∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) - (andricaSpan n : ℝ) * (Real.log (nthPrime n : ℝ) + 2 * Real.eulerMascheroniConstant)| ≤ 2 * |andricaDivisorFracSum n| + 16`!

Hint for `T89.2`:
- From `sum_card_divisors_counterexampleInterval_eq` (`1 ≤ n` since `7 ≤ nthPrime n`),
  `∑ m ∈ I_n, (m.divisors.card : ℝ) = 2 * H + 2 * ∑ d ∈ Finset.Icc 2 (s + 1), ((U_n / d - p_n / d : ℕ) : ℝ) - corr` (`corr ∈ {1, 3}`).
- For each `d ∈ Finset.Icc 2 (s + 1)`, `((U_n / d - p_n / d : ℕ) : ℝ) = (H : ℝ) / d - ((U_n % d : ℝ) - (p_n % d : ℝ)) / d`
  (via `Nat.div_add_mod U_n d`, `Nat.div_add_mod p_n d`, and `U_n = p_n + H`).
- Thus `2 * H + 2 * ∑_{d=2}^{s+1} (H / d) = 2 * H * (∑_{d=1}^{s+1} 1 / d)`.
- By `T89.1` at `N = s + 1`, `|(∑_{d=1}^{s+1} 1 / d) - Real.log (s + 1) - γ| ≤ 1 / (s + 1)`.
- Compare `2 * Real.log (s + 1)` with `Real.log p_n`: since `s ^ 2 ≤ p_n < (s + 1) ^ 2` (`2 ≤ s`),
  `0 < 2 * Real.log (s + 1) - Real.log p_n = Real.log ((s + 1) ^ 2 / p_n) ≤ Real.log ((s + 1) ^ 2 / s ^ 2) = 2 * Real.log (1 + 1 / s) ≤ 2 / s`!
- Since `H = 1 + Nat.sqrt (4 * p_n) ≤ 1 + 2 * (s + 1) ≤ 3 * (s + 1)` and `2 ≤ s`, `2 * H * (1 / (s + 1)) ≤ 6`
  and `H * (2 / s) ≤ 3 * (s + 1) * (2 / s) ≤ 9` (for `2 ≤ s`, `(s + 1) / s ≤ 3 / 2`, so `6 * 3 / 2 = 9`), and `|corr| ≤ 3`?
  Check: `6 + 9 + 3 = 18` — or notice `0 < ((harmonic (s + 1) : ℝ) - Real.log (s + 1) - γ)` AND `0 < 2 * Real.log (s + 1) - Real.log p_n` ARE BOTH POSITIVE while `-corr < 0`! Even without sign cancellation, `6 + 9 + 3 = 18` (`≤ 20`), so we state `≤ 2 * |andricaDivisorFracSum n| + 20` for effortless `linarith` closure!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- Short-interval divisor fractional-part sum
`F_div(n) = ∑_{d=2}^{s+1} ((U_n % d) - (p_n % d)) / d`. -/
noncomputable def andricaDivisorFracSum (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
    ((((counterexampleUpper n % d : ℕ) : ℝ) - ((nthPrime n % d : ℕ) : ℝ)) / (d : ℝ))

/-- **T89.1 (Explicit `1 / N` Harmonic–Logarithm–Euler–Mascheroni Bound)**:
For every `N ≥ 1`, `0 ≤ (∑_{d=1}^N 1/d) - log N - γ ≤ 1 / N`, hence its absolute value is `≤ 1 / N`. -/
theorem abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) - Real.log (N : ℝ) -
        Real.eulerMascheroniConstant| ≤ 1 / (N : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum : (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [one_div]
  have hseq' : Real.eulerMascheroniSeq' N = (harmonic N : ℝ) - Real.log (N : ℝ) := by
    simp [Real.eulerMascheroniSeq', hN0]
  have hlow : 0 < (harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant := by
    have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
    linarith
  have hupp_seq : (harmonic N : ℝ) - Real.log ((N : ℝ) + 1) < Real.eulerMascheroniConstant := by
    simpa [Real.eulerMascheroniSeq] using Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  have hlog_diff : Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
    rw [← Real.log_div (by positivity) hN_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hN_pos)
    have hdiv : ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  rw [hsum]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **T89.2 (Exact Short-Interval Divisor Asymptotic Reduction to `andricaDivisorFracSum`)**:
For every `n : ℕ` with `7 ≤ nthPrime n`, `∑_{m ∈ I_n} τ(m)` equals `H * (log p_n + 2 * γ)` up to
`2 * |andricaDivisorFracSum n| + 20`. -/
theorem abs_sum_card_divisors_sub_mainTerm_le_abs_frac {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    |(∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) -
        (andricaSpan n : ℝ) * (Real.log (nthPrime n : ℝ) + 2 * Real.eulerMascheroniConstant)| ≤
      2 * |andricaDivisorFracSum n| + 20 := by
  set p := nthPrime n
  set U := counterexampleUpper n
  set s := Nat.sqrt p
  set H := andricaSpan n
  have hn : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    have hp2 : p = 2 := by
      dsimp [p, nthPrime]
      rw [h0, Nat.nth_prime_zero_eq_two]
    omega
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt_succ_sq : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hUp_real : (U : ℝ) - (p : ℝ) = (H : ℝ) := by
    have h : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
    linarith
  have hp_le_U : p ≤ U := by omega
  have hH_pos : 1 ≤ H := by
    dsimp [H, andricaSpan]
    omega
  have hH_le : H ≤ 2 * (s + 1) := by
    have hp_real_lt : (p : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hp_lt_succ_sq
    have hsqrt_lt : Real.sqrt (p : ℝ) < (s : ℝ) + 1 := by
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      simpa using hp_real_lt
    have h2sqrt_lt : 2 * Real.sqrt (p : ℝ) < ((2 * (s + 1) : ℕ) : ℝ) := by
      push_cast
      linarith
    have hfloor_lt : ⌊2 * Real.sqrt (p : ℝ)⌋₊ < 2 * (s + 1) :=
      (Nat.floor_lt (by positivity)).mpr h2sqrt_lt
    change 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ ≤ 2 * (s + 1)
    omega
  have hH_le_R : (H : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast hH_le
  have hid := sum_card_divisors_counterexampleInterval_eq hn
  change (∑ m ∈ counterexampleInterval n, m.divisors.card) =
      2 * (∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d)) -
        (if p < s * (s + 1) then 3 else 1) at hid
  set corr : ℕ := if p < s * (s + 1) then 3 else 1
  have hcorr_le3 : corr ≤ 3 := by
    dsimp [corr]
    split_ifs <;> omega
  have h1_mem : 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hIcc_split : Finset.Icc 1 (s + 1) = insert 1 (Finset.Icc 2 (s + 1)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : 1 ∉ Finset.Icc 2 (s + 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum_ge_H : H ≤ ∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d) := by
    have hsingle : U / 1 - p / 1 ≤ ∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d) :=
      Finset.single_le_sum (f := fun d ↦ U / d - p / d) (fun _ _ ↦ Nat.zero_le _) h1_mem
    simpa [Nat.div_one, hU_eq] using hsingle
  have hH_ge4 : 4 ≤ H := by
    have h16 : (16 : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast (by omega : 16 ≤ 4 * p)
    have h2s : (4 : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hsq : (4 : ℝ) ≤ Real.sqrt (4 * (p : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        norm_num
        exact h16
      have h4p : Real.sqrt (4 * (p : ℝ)) = 2 * Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have hfl : 4 ≤ ⌊2 * Real.sqrt (p : ℝ)⌋₊ := Nat.le_floor h2s
    change 4 ≤ 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊
    omega
  have hcorr_le_sum : corr ≤ 2 * ∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d) := by omega
  have hid_real :
      (∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) =
        2 * (∑ d ∈ Finset.Icc 1 (s + 1), (((U / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ))) -
          (corr : ℝ) := by
    have hcast_eq :
        ((∑ m ∈ counterexampleInterval n, m.divisors.card : ℕ) : ℝ) =
          ((2 * (∑ d ∈ Finset.Icc 1 (s + 1), (U / d - p / d)) - corr : ℕ) : ℝ) := by
      exact_mod_cast hid
    rw [Nat.cast_sum] at hcast_eq
    rw [hcast_eq, Nat.cast_sub hcorr_le_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    congr 2
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact Nat.cast_sub (Nat.div_le_div_right hp_le_U)
  have hterm_frac : ∀ d ∈ Finset.Icc 2 (s + 1),
      ((U / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ) =
        (H : ℝ) * ((1 : ℝ) / (d : ℝ)) -
          ((((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ)) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hU_dm : (d : ℝ) * ((U / d : ℕ) : ℝ) + ((U % d : ℕ) : ℝ) = (U : ℝ) := by
      exact_mod_cast Nat.div_add_mod U d
    have hp_dm : (d : ℝ) * ((p / d : ℕ) : ℝ) + ((p % d : ℕ) : ℝ) = (p : ℝ) := by
      exact_mod_cast Nat.div_add_mod p d
    field_simp [hd_ne]
    linarith
  have hsum_Icc_eq :
      (∑ d ∈ Finset.Icc 1 (s + 1), (((U / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ))) =
        (H : ℝ) * (∑ d ∈ Finset.Icc 1 (s + 1), (1 : ℝ) / (d : ℝ)) -
          andricaDivisorFracSum n := by
    rw [hIcc_split, Finset.sum_insert h1_not_mem, Finset.sum_insert h1_not_mem]
    have h1_term : ((U / 1 : ℕ) : ℝ) - ((p / 1 : ℕ) : ℝ) = (H : ℝ) * ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by
      simp [Nat.div_one, hUp_real]
    have htail :
        (∑ d ∈ Finset.Icc 2 (s + 1), (((U / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ))) =
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 (s + 1), (1 : ℝ) / (d : ℝ)) -
            andricaDivisorFracSum n := by
      calc
        (∑ d ∈ Finset.Icc 2 (s + 1), (((U / d : ℕ) : ℝ) - ((p / d : ℕ) : ℝ)))
            = ∑ d ∈ Finset.Icc 2 (s + 1),
                ((H : ℝ) * ((1 : ℝ) / (d : ℝ)) -
                  ((((U % d : ℕ) : ℝ) - ((p % d : ℕ) : ℝ)) / (d : ℝ))) :=
              Finset.sum_congr rfl hterm_frac
        _ = (H : ℝ) * (∑ d ∈ Finset.Icc 2 (s + 1), (1 : ℝ) / (d : ℝ)) -
              andricaDivisorFracSum n := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            rfl
    rw [h1_term, htail]
    ring
  set S_harm : ℝ := ∑ d ∈ Finset.Icc 1 (s + 1), (1 : ℝ) / (d : ℝ)
  set E₁ : ℝ := S_harm - Real.log ((s + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant
  set E₂ : ℝ := 2 * Real.log ((s + 1 : ℕ) : ℝ) - Real.log (p : ℝ)
  have hE₁_bound : |E₁| ≤ 1 / ((s + 1 : ℕ) : ℝ) :=
    abs_sum_Icc_inv_sub_log_sub_eulerMascheroni_le (by omega : 1 ≤ s + 1)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hE₂_nonneg : 0 ≤ E₂ := by
    dsimp [E₂]
    have hp_le_sq : (p : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
      exact_mod_cast hp_lt_succ_sq.le
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (((s : ℝ) + 1) ^ 2) :=
      Real.log_le_log hp_pos hp_le_sq
    have hlog_sq : Real.log (((s : ℝ) + 1) ^ 2) = 2 * Real.log ((s + 1 : ℕ) : ℝ) := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hE₂_le : E₂ ≤ 2 / (s : ℝ) := by
    dsimp [E₂]
    have hsq_le_p : (s : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hs_sq
    have hlog_p : Real.log ((s : ℝ) ^ 2) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hsq_le_p
    have hlog_s2 : Real.log ((s : ℝ) ^ 2) = 2 * Real.log (s : ℝ) := by
      rw [Real.log_pow]
      ring
    have hlog_step : Real.log ((s + 1 : ℕ) : ℝ) - Real.log (s : ℝ) ≤ 1 / (s : ℝ) := by
      have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
      rw [hcast, ← Real.log_div hs1_pos.ne' hs_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hs1_pos hs_pos)
      have hdiv : ((s : ℝ) + 1) / (s : ℝ) - 1 = 1 / (s : ℝ) := by
        field_simp [hs_pos.ne']
        ring
      linarith
    have h2div : 2 * (1 / (s : ℝ)) = 2 / (s : ℝ) := by ring
    linarith
  have hE₂_abs : |E₂| ≤ 2 / (s : ℝ) := abs_le.mpr ⟨by linarith, hE₂_le⟩
  have hdiff_id :
      (∑ m ∈ counterexampleInterval n, (m.divisors.card : ℝ)) -
          (H : ℝ) * (Real.log (p : ℝ) + 2 * Real.eulerMascheroniConstant) =
        2 * (H : ℝ) * E₁ + (H : ℝ) * E₂ - 2 * andricaDivisorFracSum n - (corr : ℝ) := by
    rw [hid_real, hsum_Icc_eq]
    dsimp [E₁, E₂, S_harm]
    ring
  have hHE₁_bound : |2 * (H : ℝ) * E₁| ≤ 4 := by
    have hmul : |2 * (H : ℝ) * E₁| = 2 * (H : ℝ) * |E₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [hmul]
    have h1 : 2 * (H : ℝ) * |E₁| ≤ 2 * (H : ℝ) * (1 / ((s + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hE₁_bound (by positivity)
    have h2 : 2 * (H : ℝ) * (1 / ((s + 1 : ℕ) : ℝ)) ≤
        2 * (2 * ((s : ℝ) + 1)) * (1 / ((s : ℝ) + 1)) := by
      have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      gcongr
    have h3 : 2 * (2 * ((s : ℝ) + 1)) * (1 / ((s : ℝ) + 1)) = 4 := by
      field_simp [hs1_pos.ne']
      norm_num
    linarith
  have hHE₂_bound : |(H : ℝ) * E₂| ≤ 6 := by
    have hmul : |(H : ℝ) * E₂| = (H : ℝ) * |E₂| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [hmul]
    have h1 : (H : ℝ) * |E₂| ≤ 2 * ((s : ℝ) + 1) * (2 / (s : ℝ)) := by
      gcongr
    have hs2_R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have h2 : 2 * ((s : ℝ) + 1) * (2 / (s : ℝ)) ≤ 6 := by
      rw [div_eq_mul_inv, ← mul_assoc]
      have hle_num : 2 * ((s : ℝ) + 1) * 2 ≤ 6 * (s : ℝ) := by linarith
      calc
        2 * ((s : ℝ) + 1) * 2 * (s : ℝ)⁻¹ ≤ (6 * (s : ℝ)) * (s : ℝ)⁻¹ := by gcongr
        _ = 6 := by field_simp [hs_pos.ne']
    linarith
  have hcorr_abs : |(corr : ℝ)| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hcorr_le3
  rw [hdiff_id]
  calc
    |2 * (H : ℝ) * E₁ + (H : ℝ) * E₂ - 2 * andricaDivisorFracSum n - (corr : ℝ)|
        ≤ |2 * (H : ℝ) * E₁ + (H : ℝ) * E₂ - 2 * andricaDivisorFracSum n| + |(corr : ℝ)| :=
          abs_sub _ _
    _ ≤ (|2 * (H : ℝ) * E₁ + (H : ℝ) * E₂| + |2 * andricaDivisorFracSum n|) + |(corr : ℝ)| := by
          gcongr
          exact abs_sub _ _
    _ ≤ ((|2 * (H : ℝ) * E₁| + |(H : ℝ) * E₂|) + 2 * |andricaDivisorFracSum n|) + |(corr : ℝ)| := by
          have h2f : |2 * andricaDivisorFracSum n| = 2 * |andricaDivisorFracSum n| := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
          rw [h2f]
          gcongr
          exact abs_add_le _ _
    _ ≤ (4 + 6 + 2 * |andricaDivisorFracSum n|) + 3 := by linarith
    _ ≤ 2 * |andricaDivisorFracSum n| + 20 := by linarith

end Andrica
