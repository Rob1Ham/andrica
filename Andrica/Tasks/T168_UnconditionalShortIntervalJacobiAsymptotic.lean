import Andrica.ChiFourTwistedHyperbolaAndOneModFourBounds
import Andrica.WeylOneSixthExpPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Leibniz

/-!
# Task `T168` — Unconditional `O(p_n^{23/48})` Short-Interval Jacobi / Sierpiński `π`-Annulus Lattice Theorem

Isolated Neon proof task (`Andrica/Tasks/T168_UnconditionalShortIntervalJacobiAsymptotic.lean`).
Read `Andrica/ChiFourTwistedHyperbolaAndOneModFourBounds.lean` (`T164.1`: `chiFourReal_mul_and_period_four_sum`),
`Andrica/JacksonFejerSawtoothMajorant.lean` (`T92.1`: `abs_sum_fract_sub_half_le_trig_sum`),
`Andrica/WeylOneSixthExpPair.lean` (`T111.1`: `norm_sum_e_div_dyadic_weyl_one_sixth_all_pos_le`), and
`Andrica/AllScaleSawtoothAndDisjointCofactors.lean` (`T127.3` for the dyadic sawtooth template) first!

Gate-0 verified across **all `664,579` primes `< 10^7`** (`0` violations, max empirical constant `0.5896`) in
`research/scratch/wave36_gate0_t167_t170.py`:
Proves **unconditionally (100% GRH-free!)** that the discrete Gaussian lattice / Jacobi two-square sum across
`counterexampleInterval n` equals `(π / 4) * andricaSpan n + O(p_n^{23/48})` (`so ∑_{m ∈ I_n} r₂(m) = π * H + O(p_n^{23/48})`,
matching `MidpointSagittaGateway`'s geometric `π`-annulus area with polynomial power saving `< 1/2`), AND equals
`(π / 8) * andricaSpan n + O(p_n^{23/48})` on the odd subset `(counterexampleInterval n).filter Odd`!

Step-by-Step Proof Blueprint:
1. **`T168.1` (`abs_sum_chiFourReal_div_sub_pi_div_four_le`)**:
   - Let `g (i : ℕ) : ℝ := (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)` and `L (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, g i`.
   - Check `Real.tendsto_sum_pi_div_four : Filter.Tendsto L Filter.atTop (nhds (Real.pi / 4))` (in `Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan` — run `python3 scripts/kb_search.py "pi_div_four"` if needed!).
   - Show by induction on `k` that `∑ d ∈ Finset.Icc 1 (2 * k), chiFourReal d / (d : ℝ) = L k` (`since 2*k+2` has `chiFourReal = 0`, and `2*k+1` has `chiFourReal (2*k+1) = (-1)^k`!).
   - Standard Leibniz alternating bound (`15` lines): `L (2 * m)` is monotone increasing (`L (2*m+2) - L (2*m) = 1/(4m+1) - 1/(4m+3) ≥ 0`), `L (2 * m + 1)` is monotone decreasing, and `L (2 * m) ≤ L (2 * m + 1)`. Using `le_of_tendsto` / `ge_of_tendsto` with `Real.tendsto_sum_pi_div_four`, `L (2 * m) ≤ Real.pi / 4 ≤ L (2 * m + 1)`, so `|L k - Real.pi / 4| ≤ 1 / (2 * (k : ℝ) + 1)` for ALL `k : ℕ` (`check k = 2*m` and `k = 2*m + 1`)!
   - Deduce `|(∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) - Real.pi / 4| ≤ 2 / (D : ℝ)` for all `1 ≤ D` (`write D = 2 * (D / 2) + D % 2`)!
2. **`T168.2` (`exists_abs_sum_shifted_quarter_fract_le_rpow`)**:
   - Observe for `1 ≤ k`: `((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) = ((X : ℝ) / 4) / (k : ℝ) + (c : ℝ) / 4` (`by push_cast; field_simp; ring`).
   - For `(X : ℝ) < (2 : ℝ) ^ (96 : ℝ)`, bound trivially by `(K : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 12 : ℝ) ≤ 2 * (2 ^ 96) ^ (5 / 48) * (X : ℝ) ^ (23 / 48 : ℝ)`.
   - For `(2 : ℝ) ^ (96 : ℝ) ≤ (X : ℝ)`: split `Finset.Icc 1 K` at `K₀ := Nat.floor ((X : ℝ) ^ (5 / 12 : ℝ))` (`≥ 5`).
     * On `Finset.Icc 1 (min K K₀)`, `|Int.fract ... - 1 / 2| ≤ 1 / 2`, so sum is `≤ K₀ ≤ (X : ℝ) ^ (5 / 12 : ℝ) ≤ (X : ℝ) ^ (23 / 48 : ℝ)`.
     * On `S_band := Finset.Ioc K₀ K` (`when K₀ < K`): apply `abs_sum_fract_sub_half_le_trig_sum` (`T92.1`) with `J := Nat.floor ((X : ℝ) ^ (1 / 8 : ℝ))` (`≥ 2`).
     * For each `h ∈ Finset.Icc 1 (2 * J)`: rewrite `Andrica.Vendor.e ((h : ℝ) * (((X : ℝ) / 4) / (k : ℝ) + (c : ℝ) / 4)) = Andrica.Vendor.e ((h : ℝ) * (c : ℝ) / 4) * Andrica.Vendor.e (((h : ℝ) * (X : ℝ) / 4) / (k : ℝ))` via `mul_add` and `Andrica.Vendor.e_add`! Factor out the constant `Andrica.Vendor.e ((h : ℝ) * (c : ℝ) / 4)` (`norm = 1` via `Andrica.Vendor.norm_e`)!
     * Break `Finset.Ioc K₀ K = Finset.Ico (K₀ + 1) (K + 1)` into `≤ 2 * (1 + Real.log X)` dyadic blocks `Finset.Ico D' B'` (`5 ≤ K₀ + 1 ≤ D'`, `B' ≤ 2 * D'`) and apply `norm_sum_e_div_dyadic_weyl_one_sixth_all_pos_le` (`T111.1`) at `y := (h : ℝ) * (X : ℝ) / 4 > 0`:
       - `(D' : ℝ) ^ 2 / y ≤ 4 * (2 * X ^ (7 / 12)) ^ 2 / X = 16 * X ^ (1 / 6) ≤ 16 * X ^ (11 / 24)`,
       - `y ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤ (J * X) ^ (1 / 6) * (2 * X ^ (7 / 12)) ^ (1 / 3) ≤ 2 * X ^ (3 / 16 + 7 / 36) = 2 * X ^ (55 / 144) ≤ 2 * X ^ (11 / 24)`!
     * Sum `1 / (h : ℝ)` over `h ≤ 2 * J` (`≤ 4 * (1 + Real.log X)`), and absorb `(1 + Real.log X) ^ 2 ≤ 96 ^ 2 * X ^ (1 / 48)` (`since 11 / 24 + 1 / 48 = 23 / 48`)!
3. **`T168.3` (`exists_abs_sum_Ioc_divisor_chiFourReal_sub_pi_div_four_le`)**:
   - Asymmetric hyperbola at `D := Nat.floor ((L : ℝ) ^ (5 / 12 : ℝ))` (`for L ≥ 2 ^ 96`, trivial divisor bound `≤ (U - L) * 2 * √U` for `L < 2 ^ 96`):
     `∑ m ∈ Finset.Ioc L U, ∑ d ∈ m.divisors, chiFourReal d = (∑ d ∈ Finset.Icc 1 D, chiFourReal d * (((U / d : ℕ) : ℝ) - ((L / d : ℕ) : ℝ))) + ∑ k ∈ Finset.Icc 1 (U / (D + 1)), ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) - (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))`!
   - Notice: for `k > U / (D + 1)`? No, `d > D` and `d * k ≤ U` implies `k ≤ U / (D + 1)`! And for `k ≤ L / (D + 1)`, `max D (L / k) = L / k`, while for `k ∈ (L / (D + 1), U / (D + 1)]`, there are at most `(U - L) / (D + 1) + 1 ≤ 3 * L ^ (1 / 12) + 1` values of `k`, each contributing `|S₄(...) - S₄(...)| ≤ 2` (`since S₄(M) ∈ {0, 1}` by `T164.1`!)!!
     **HOLD ON! THAT MEANS YOU DON'T EVEN NEED `max D (L / k)` IN THE SAWTOOTH SUM**: replace `max D (L / k)` by `L / k` on ALL `k ∈ Finset.Icc 1 (U / (D + 1))` with error at most `2 * ((U - L) / (D + 1) + 1) = O(L ^ (1 / 12))`!
   - Rewrite `S₄(X / k) = (((X + 3 * k) / (4 * k) : ℕ) : ℝ) - (((X + k) / (4 * k) : ℕ) : ℝ) = 1 / 2 - (Int.fract (((X + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) + (Int.fract (((X + k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)` (`using T164.1`), notice `1 / 2 - 1 / 2 = 0` in `S₄(U / k) - S₄(L / k)`, and apply `T168.2` (`c = 1, 3`) at `U` and `L`!
   - On `d ≤ D`: write `((U / d : ℕ) : ℝ) - ((L / d : ℕ) : ℝ) = ((U - L : ℕ) : ℝ) / (d : ℝ) - (Int.fract (U / d) - Int.fract (L / d))`, bound the fractional error trivially by `D ≤ L ^ (5 / 12)`, and apply `T168.1` (`|(U - L) * (2 / D)| ≤ 6 * L ^ (1 / 12)`)!
4. **`T168.4` (`exists_short_interval_jacobi_and_odd_asymptotic`)**:
   - Part 1: apply `T168.3` at `(p_n, U_n)`.
   - Part 2: prove the 8-line identity `∑ d ∈ (2 * m).divisors, chiFourReal d = ∑ d ∈ m.divisors, chiFourReal d` (`∀ m ≥ 1`), biject `(counterexampleInterval n).filter Even` with `Finset.Ioc (nthPrime n / 2) (counterexampleUpper n / 2)` via `m' ↦ 2 * m'`, apply `T168.3` to `(p_n / 2, U_n / 2)` (`for p_n ≥ 16`), and subtract from Part 1!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private noncomputable def leibnizTerm (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)

private noncomputable def leibnizSum (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, leibnizTerm i

private lemma chiFourReal_two_mul_add_two (k : ℕ) : chiFourReal (2 * k + 2) = 0 := by
  unfold chiFourReal
  have h2 : (2 * k + 2) % 2 = 0 := by omega
  simp [h2]

private lemma chiFourReal_two_mul_add_one (k : ℕ) :
    chiFourReal (2 * k + 1) = (-1 : ℝ) ^ k := by
  unfold chiFourReal
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h4 : (2 * (m + m) + 1) % 4 = 1 := by omega
    have hev : Even (m + m) := ⟨m, rfl⟩
    simp [h2, h4, hev.neg_one_pow]
  · have h4 : (2 * (2 * m + 1) + 1) % 4 = 3 := by omega
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp [h2, h4, hodd.neg_one_pow]

private lemma sum_Icc_chiFourReal_div_two_mul (k : ℕ) :
    ∑ d ∈ Finset.Icc 1 (2 * k), chiFourReal d / (d : ℝ) = leibnizSum k := by
  induction k with
  | zero =>
    simp [leibnizSum]
  | succ k ih =>
    have hIcc1 : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc2 : Finset.Icc 1 (2 * k + 1) =
        insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2 : 2 * k + 2 ∉ Finset.Icc 1 (2 * k + 1) := by simp
    have hnot1 : 2 * k + 1 ∉ Finset.Icc 1 (2 * k) := by simp
    rw [hIcc1, Finset.sum_insert hnot2, hIcc2, Finset.sum_insert hnot1, ih,
      chiFourReal_two_mul_add_two, zero_div, zero_add, chiFourReal_two_mul_add_one]
    dsimp only [leibnizSum]
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    dsimp [leibnizTerm]
    push_cast
    ring

private lemma leibnizSum_even_mono {m n : ℕ} (hmn : m ≤ n) :
    leibnizSum (2 * m) ≤ leibnizSum (2 * n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine le_trans ih ?_
    have hstep : leibnizSum (2 * (n + 1)) - leibnizSum (2 * n) =
        1 / (4 * (n : ℝ) + 1) - 1 / (4 * (n : ℝ) + 3) := by
      have h1 : leibnizSum (2 * (n + 1)) =
          leibnizSum (2 * n) + leibnizTerm (2 * n) + leibnizTerm (2 * n + 1) := by
        dsimp only [leibnizSum]
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ]
      rw [h1]
      dsimp only [leibnizTerm]
      have hev : Even (2 * n) := ⟨n, by ring⟩
      have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
      rw [hev.neg_one_pow, hodd.neg_one_pow]
      push_cast
      ring
    have hnn : 0 ≤ 1 / (4 * (n : ℝ) + 1) - 1 / (4 * (n : ℝ) + 3) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [])
    linarith only [hstep, hnn]

private lemma leibnizSum_odd_anti {m n : ℕ} (hmn : m ≤ n) :
    leibnizSum (2 * n + 1) ≤ leibnizSum (2 * m + 1) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine le_trans ?_ ih
    have hstep : leibnizSum (2 * n + 1) - leibnizSum (2 * (n + 1) + 1) =
        1 / (4 * (n : ℝ) + 3) - 1 / (4 * (n : ℝ) + 5) := by
      have h1 : leibnizSum (2 * (n + 1) + 1) =
          leibnizSum (2 * n + 1) + leibnizTerm (2 * n + 1) + leibnizTerm (2 * n + 2) := by
        dsimp only [leibnizSum]
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ]
      rw [h1]
      dsimp only [leibnizTerm]
      have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
      have hev : Even (2 * n + 2) := ⟨n + 1, by ring⟩
      rw [hodd.neg_one_pow, hev.neg_one_pow]
      push_cast
      ring
    have hnn : 0 ≤ 1 / (4 * (n : ℝ) + 3) - 1 / (4 * (n : ℝ) + 5) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [])
    linarith only [hstep, hnn]

private lemma abs_leibnizSum_sub_pi_div_four (k : ℕ) :
    |leibnizSum k - Real.pi / 4| ≤ 1 / (2 * (k : ℝ) + 1) := by
  have htend : Filter.Tendsto leibnizSum Filter.atTop (nhds (Real.pi / 4)) := by
    unfold leibnizSum leibnizTerm
    exact Real.tendsto_sum_pi_div_four
  have h2_atTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h21_atTop : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have htend2 : Filter.Tendsto (fun n : ℕ ↦ leibnizSum (2 * n)) Filter.atTop (nhds (Real.pi / 4)) :=
    htend.comp h2_atTop
  have htend21 : Filter.Tendsto (fun n : ℕ ↦ leibnizSum (2 * n + 1)) Filter.atTop (nhds (Real.pi / 4)) :=
    htend.comp h21_atTop
  have heven_le : ∀ m : ℕ, leibnizSum (2 * m) ≤ Real.pi / 4 := fun m ↦
    ge_of_tendsto htend2 (Filter.eventually_atTop.mpr ⟨m, fun _ hn ↦ leibnizSum_even_mono hn⟩)
  have hpi_le_odd : ∀ m : ℕ, Real.pi / 4 ≤ leibnizSum (2 * m + 1) := fun m ↦
    le_of_tendsto htend21 (Filter.eventually_atTop.mpr ⟨m, fun _ hn ↦ leibnizSum_odd_anti hn⟩)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm_eq : m + m = 2 * m := by ring
    rw [hm_eq]
    have hlo : leibnizSum (2 * m) ≤ Real.pi / 4 := heven_le m
    have hhi : Real.pi / 4 ≤ leibnizSum (2 * m + 1) := hpi_le_odd m
    have hdiff : leibnizSum (2 * m + 1) - leibnizSum (2 * m) = 1 / (2 * ((2 * m : ℕ) : ℝ) + 1) := by
      have h1 : leibnizSum (2 * m + 1) = leibnizSum (2 * m) + leibnizTerm (2 * m) := by
        dsimp only [leibnizSum]
        rw [Finset.sum_range_succ]
      rw [h1]
      dsimp only [leibnizTerm]
      have hev : Even (2 * m) := ⟨m, by ring⟩
      rw [hev.neg_one_pow]
      push_cast
      ring
    rw [abs_le]
    exact ⟨by linarith only [hlo, hhi, hdiff], by linarith only [hlo, hhi, hdiff]⟩
  · have hlo : leibnizSum (2 * (m + 1)) ≤ Real.pi / 4 := heven_le (m + 1)
    have hhi : Real.pi / 4 ≤ leibnizSum (2 * m + 1) := hpi_le_odd m
    have hdiff : leibnizSum (2 * m + 1) - leibnizSum (2 * (m + 1)) =
        1 / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) := by
      have h1 : leibnizSum (2 * (m + 1)) = leibnizSum (2 * m + 1) + leibnizTerm (2 * m + 1) := by
        dsimp only [leibnizSum]
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ]
      rw [h1]
      dsimp only [leibnizTerm]
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [hodd.neg_one_pow]
      push_cast
      ring
    rw [abs_le]
    exact ⟨by linarith only [hlo, hhi, hdiff], by linarith only [hlo, hhi, hdiff]⟩

/-- **T168.1 (Explicit Leibniz `O(1 / D)` Convergence of `∑_{d=1}^D χ_{-4}(d) / d` to `π / 4`)**:
For every `1 ≤ D`, `|(∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) - Real.pi / 4| ≤ 2 / (D : ℝ)`. -/
theorem abs_sum_chiFourReal_div_sub_pi_div_four_le {D : ℕ} (hD : 1 ≤ D) :
    |(∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) - Real.pi / 4| ≤ 2 / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rcases Nat.even_or_odd D with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk_eq : k + k = 2 * k := by ring
    rw [hk_eq, sum_Icc_chiFourReal_div_two_mul]
    have h1 := abs_leibnizSum_sub_pi_div_four k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have h2 : 1 / (2 * (k : ℝ) + 1) ≤ 2 / ((2 * k : ℕ) : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hk1]
    exact h1.trans h2
  · have hIcc : Finset.Icc 1 (2 * k + 1) = insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : 2 * k + 1 ∉ Finset.Icc 1 (2 * k) := by simp
    have hsum_eq :
        ∑ d ∈ Finset.Icc 1 (2 * k + 1), chiFourReal d / (d : ℝ) = leibnizSum (k + 1) := by
      rw [hIcc, Finset.sum_insert hnot, sum_Icc_chiFourReal_div_two_mul,
        chiFourReal_two_mul_add_one]
      dsimp only [leibnizSum]
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      dsimp [leibnizTerm]
      push_cast
      ring
    rw [hsum_eq]
    have h1 := abs_leibnizSum_sub_pi_div_four (k + 1)
    have h2 : 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hk0]
    exact h1.trans h2

private lemma sum_Ico_dyadic_prefix_t168 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top) (g : ℕ → ℂ) (k : ℕ) :
    ∑ d ∈ Finset.Ico D₀ (min B_top (2 ^ k * D₀)), g d =
      ∑ m ∈ Finset.range k,
        ∑ d ∈ Finset.Ico (min B_top (2 ^ m * D₀)) (min B_top (2 ^ (m + 1) * D₀)), g d := by
  induction k with
  | zero =>
    simp [min_eq_right hDB]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : D₀ ≤ min B_top (2 ^ k * D₀) :=
      le_min hDB (Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) k))
    have h2 : min B_top (2 ^ k * D₀) ≤ min B_top (2 ^ (k + 1) * D₀) :=
      min_le_min_left B_top
        (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
    exact (Finset.sum_Ico_consecutive g h1 h2).symm

private lemma sum_Ico_dyadic_prefix_real_t168 (D₀ B_top : ℕ) (hDB : D₀ ≤ B_top) (g : ℕ → ℝ) (k : ℕ) :
    ∑ d ∈ Finset.Ico D₀ (min B_top (2 ^ k * D₀)), g d =
      ∑ m ∈ Finset.range k,
        ∑ d ∈ Finset.Ico (min B_top (2 ^ m * D₀)) (min B_top (2 ^ (m + 1) * D₀)), g d := by
  induction k with
  | zero =>
    simp [min_eq_right hDB]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : D₀ ≤ min B_top (2 ^ k * D₀) :=
      le_min hDB (Nat.le_mul_of_pos_left D₀ (pow_pos (by norm_num) k))
    have h2 : min B_top (2 ^ k * D₀) ≤ min B_top (2 ^ (k + 1) * D₀) :=
      min_le_min_left B_top
        (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
    exact (Finset.sum_Ico_consecutive g h1 h2).symm

private lemma sum_Icc_inv_le_log2_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ h ∈ Finset.Icc 1 N, (1 / (h : ℝ)) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  set L := Nat.log 2 N
  have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  have hdy := sum_Ico_dyadic_prefix_real_t168 1 (N + 1) (by omega) (fun h ↦ 1 / (h : ℝ)) (L + 1)
  have hmin : min (N + 1) (2 ^ (L + 1) * 1) = N + 1 := by
    rw [mul_one]
    exact min_eq_left (by omega)
  rw [hmin] at hdy
  rw [hdy]
  have hblock : ∀ j ∈ Finset.range (L + 1),
      ∑ h ∈ Finset.Ico (min (N + 1) (2 ^ j * 1)) (min (N + 1) (2 ^ (j + 1) * 1)),
        (1 / (h : ℝ)) ≤ 1 := by
    intro j _
    rw [mul_one, mul_one]
    by_cases hj : N + 1 ≤ 2 ^ j
    · rw [min_eq_left hj, min_eq_left (hj.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))),
        Finset.Ico_self, Finset.sum_empty]
      norm_num
    · have hj_lt : 2 ^ j < N + 1 := Nat.lt_of_not_le hj
      rw [min_eq_right hj_lt.le]
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hsub_le : min (N + 1) (2 ^ (j + 1)) - 2 ^ j ≤ 2 ^ j := by
        have hmin_le : min (N + 1) (2 ^ (j + 1)) ≤ 2 ^ (j + 1) := min_le_right _ _
        calc min (N + 1) (2 ^ (j + 1)) - 2 ^ j
            ≤ 2 ^ (j + 1) - 2 ^ j := Nat.sub_le_sub_right hmin_le _
          _ = 2 ^ j := by rw [pow_succ']; omega
      calc ∑ h ∈ Finset.Ico (2 ^ j) (min (N + 1) (2 ^ (j + 1))), (1 / (h : ℝ))
          ≤ ∑ _h ∈ Finset.Ico (2 ^ j) (min (N + 1) (2 ^ (j + 1))), (1 / ((2 : ℝ) ^ j)) := by
            refine Finset.sum_le_sum fun h hh ↦ ?_
            rw [Finset.mem_Ico] at hh
            exact one_div_le_one_div_of_le h2j_pos (by exact_mod_cast hh.1)
        _ = ((min (N + 1) (2 ^ (j + 1)) - 2 ^ j : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ j)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ((2 ^ j : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsub_le) (by positivity)
        _ = 1 := by
            push_cast
            field_simp [h2j_pos.ne']
  calc ∑ j ∈ Finset.range (L + 1),
        ∑ h ∈ Finset.Ico (min (N + 1) (2 ^ j * 1)) (min (N + 1) (2 ^ (j + 1) * 1)),
          (1 / (h : ℝ))
      ≤ ∑ _j ∈ Finset.range (L + 1), (1 : ℝ) := Finset.sum_le_sum hblock
    _ = ((L + 1 : ℕ) : ℝ) := by simp

private lemma natLog_add_one_le_rpow_ninety_sixth {B X : ℕ} (hX : 1 ≤ X) (hBX : B ≤ X) :
    ((Nat.log 2 B + 1 : ℕ) : ℝ) ≤ 96 * (X : ℝ) ^ (1 / 96 : ℝ) := by
  by_cases hB0 : B = 0
  · subst hB0
    simp only [Nat.log_zero_right, zero_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 96 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    linarith only [h1]
  · set k := Nat.log 2 B
    set r := k / 96
    have hr_bound : k + 1 ≤ 96 * (r + 1) := by omega
    have hr_pow : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
    have h2r_pow : (2 ^ r) ^ 96 ≤ B := by
      have hr96 : r * 96 ≤ k := Nat.div_mul_le_self k 96
      calc (2 ^ r) ^ 96 = 2 ^ (r * 96) := (pow_mul 2 r 96).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hr96
        _ ≤ B := Nat.pow_log_le_self 2 hB0
    have h2r_le_X : ((2 ^ r : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 96 : ℝ) := by
      have hpow_le : (((2 ^ r : ℕ) : ℝ) ^ (96 : ℝ)) ≤ (X : ℝ) := by
        have hnat : (2 ^ r) ^ 96 ≤ X := h2r_pow.trans hBX
        have hcast : ((2 ^ r : ℕ) : ℝ) ^ (96 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hnat
        have hexp : ((96 : ℕ) : ℝ) = (96 : ℝ) := by norm_num
        rwa [← hexp, Real.rpow_natCast]
      calc ((2 ^ r : ℕ) : ℝ)
          = ((((2 ^ r : ℕ) : ℝ) ^ (96 : ℝ)) ^ (1 / 96 : ℝ)) := by
            rw [← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ (X : ℝ) ^ (1 / 96 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hpow_le (by norm_num)
    have hnat_le : k + 1 ≤ 96 * 2 ^ r := le_trans hr_bound (Nat.mul_le_mul_left 96 hr_pow)
    have hcast_le : ((k + 1 : ℕ) : ℝ) ≤ 96 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hnat_le
    linarith only [hcast_le, h2r_le_X]

private lemma two_pow_96_rpow_le_of_le {X : ℕ} (h : 2 ^ 96 ≤ X) :
    (2 : ℝ) ^ (96 : ℝ) ≤ (X : ℝ) := by
  have hcast : ((2 : ℝ) ^ (96 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast h
  have hexp : ((96 : ℕ) : ℝ) = (96 : ℝ) := by norm_num
  rwa [← hexp, Real.rpow_natCast]

private lemma le_two_pow_96_rpow_of_le {X : ℕ} (h : X ≤ 2 ^ 96) :
    (X : ℝ) ≤ (2 : ℝ) ^ (96 : ℝ) := by
  have hcast : (X : ℝ) ≤ (2 : ℝ) ^ (96 : ℕ) := by exact_mod_cast h
  have hexp : ((96 : ℕ) : ℝ) = (96 : ℝ) := by norm_num
  rwa [← hexp, Real.rpow_natCast]

private lemma abs_sum_shifted_quarter_fract_large_X {c X K : ℕ}
    (hX : 2 ^ 96 ≤ X) (hK : (K : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 12 : ℝ)) :
    |∑ k ∈ Finset.Icc 1 K,
      (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| ≤
      72194458401 * (X : ℝ) ^ (23 / 48 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_ge_2_96 : (2 : ℝ) ^ (96 : ℝ) ≤ (X : ℝ) := two_pow_96_rpow_le_of_le hX
  set K₀ : ℕ := Nat.floor ((X : ℝ) ^ (5 / 12 : ℝ))
  have hX512_ge : (2 : ℝ) ^ (40 : ℝ) ≤ (X : ℝ) ^ (5 / 12 : ℝ) := by
    calc (2 : ℝ) ^ (40 : ℝ) = ((2 : ℝ) ^ (96 : ℝ)) ^ (5 / 12 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (X : ℝ) ^ (5 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hX_ge_2_96 (by norm_num)
  have h2_40 : (5 : ℝ) ≤ (2 : ℝ) ^ (40 : ℝ) := by
    have h1 : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hK₀_ge5 : 5 ≤ K₀ := Nat.le_floor (h2_40.trans hX512_ge)
  have hK₀_le : (K₀ : ℝ) ≤ (X : ℝ) ^ (5 / 12 : ℝ) := Nat.floor_le (by positivity)
  have h512_le_2348 : (X : ℝ) ^ (5 / 12 : ℝ) ≤ (X : ℝ) ^ (23 / 48 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hfract_half : ∀ k : ℕ,
      |Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2| ≤ 1 / 2 := by
    intro k
    have h0 := Int.fract_nonneg (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ))
    have h1 := Int.fract_lt_one (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ))
    exact abs_le.mpr ⟨by linarith only [h0], by linarith only [h1]⟩
  have hprefix_bd : ∀ M : ℕ, M ≤ K₀ →
      |∑ k ∈ Finset.Icc 1 M,
        (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| ≤
        (X : ℝ) ^ (23 / 48 : ℝ) := by
    intro M hM
    calc |∑ k ∈ Finset.Icc 1 M,
          (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)|
        ≤ ∑ k ∈ Finset.Icc 1 M,
            |Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 M, (1 / 2 : ℝ) := Finset.sum_le_sum fun k _ ↦ hfract_half k
      _ = (M : ℝ) * (1 / 2) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ (K₀ : ℝ) := by
          have hMK : (M : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hM
          have hK₀_nn : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
          linarith only [hMK, hK₀_nn]
      _ ≤ (X : ℝ) ^ (5 / 12 : ℝ) := hK₀_le
      _ ≤ (X : ℝ) ^ (23 / 48 : ℝ) := h512_le_2348
  by_cases hK_le : K ≤ K₀
  · refine (hprefix_bd K hK_le).trans ?_
    have hnn : 0 ≤ (X : ℝ) ^ (23 / 48 : ℝ) := by positivity
    linarith only [hnn]
  · have hK₀_lt_K : K₀ < K := Nat.lt_of_not_le hK_le
    have hsplit : Finset.Icc 1 K = Finset.Icc 1 K₀ ∪ Finset.Ico (K₀ + 1) (K + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Icc 1 K₀) (Finset.Ico (K₀ + 1) (K + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    set S_band := Finset.Ico (K₀ + 1) (K + 1)
    set J : ℕ := Nat.floor ((X : ℝ) ^ (1 / 8 : ℝ))
    have hX18_ge : (2 : ℝ) ^ (12 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
      calc (2 : ℝ) ^ (12 : ℝ) = ((2 : ℝ) ^ (96 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hX_ge_2_96 (by norm_num)
    have h2_12 : (2 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hJ2 : 2 ≤ J := Nat.le_floor (h2_12.trans hX18_ge)
    have hJ_le : (J : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    have hX18_le_2J : (X : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * (J : ℝ) := by
      have hlt : (X : ℝ) ^ (1 / 8 : ℝ) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
      linarith only [hlt, hJ1]
    have hsaw := abs_sum_fract_sub_half_le_trig_sum S_band
      (fun k ↦ ((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) hJ2
    have hterm1 : 200 * ((S_band.card : ℝ) / (J : ℝ)) ≤ 800 * (X : ℝ) ^ (23 / 48 : ℝ) := by
      have hcard_le : (S_band.card : ℝ) ≤ (K : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (by omega : K + 1 - (K₀ + 1) ≤ K)
      have h1 : (S_band.card : ℝ) / (J : ℝ) ≤
          (2 * (X : ℝ) ^ (7 / 12 : ℝ)) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) :=
        div_le_div₀ (by positivity) (hcard_le.trans hK) (by positivity)
          (by linarith only [hX18_le_2J])
      have h2 : (2 * (X : ℝ) ^ (7 / 12 : ℝ)) / ((X : ℝ) ^ (1 / 8 : ℝ) / 2) =
          4 * (X : ℝ) ^ (11 / 24 : ℝ) := by
        rw [div_div_eq_mul_div, mul_comm _ 2, ← mul_assoc, mul_div_assoc,
          ← Real.rpow_sub hX_pos]
        norm_num
      have h11_23 : (X : ℝ) ^ (11 / 24 : ℝ) ≤ (X : ℝ) ^ (23 / 48 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith only [h1, h2, h11_23]
    set D₀ : ℕ := K₀ + 1
    set q : ℕ := K / D₀
    have hD₀5 : 5 ≤ D₀ := by omega
    have hD₀_le_K : D₀ ≤ K := hK₀_lt_K
    have hq1 : 1 ≤ q := Nat.div_pos hD₀_le_K (by omega)
    set lq := Nat.log 2 q
    set M := lq + 1
    have h2lq_le_q : 2 ^ lq ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hq_lt_2M : q < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) q
    have h2lqD₀_le_K : 2 ^ lq * D₀ ≤ K :=
      (Nat.mul_le_mul_right D₀ h2lq_le_q).trans (Nat.div_mul_le_self K D₀)
    have hK1_le_2MD₀ : K + 1 ≤ 2 ^ M * D₀ := by
      have h1 : K < (q + 1) * D₀ := by
        have hdm := Nat.div_add_mod K D₀
        have hmod := Nat.mod_lt K (by omega : 0 < D₀)
        dsimp [q] at hdm ⊢
        nlinarith only [hdm, hmod]
      have h2 : (q + 1) * D₀ ≤ 2 ^ M * D₀ := Nat.mul_le_mul_right D₀ hq_lt_2M
      omega
    have hK_le_X : K ≤ X := by
      have h2_le_40 : (2 : ℝ) ≤ (2 : ℝ) ^ (40 : ℝ) := by linarith only [h2_40]
      have h2_le_X512 : (2 : ℝ) ≤ (X : ℝ) ^ (5 / 12 : ℝ) := h2_le_40.trans hX512_ge
      have hK_le_XR : (K : ℝ) ≤ (X : ℝ) := by
        calc (K : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 12 : ℝ) := hK
          _ ≤ (X : ℝ) ^ (5 / 12 : ℝ) * (X : ℝ) ^ (7 / 12 : ℝ) :=
              mul_le_mul_of_nonneg_right h2_le_X512 (by positivity)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos]
              norm_num
      exact_mod_cast hK_le_XR
    have hq_le_X : q ≤ X := le_trans (Nat.div_le_self K D₀) hK_le_X
    have hM_le : (M : ℝ) ≤ 96 * (X : ℝ) ^ (1 / 96 : ℝ) :=
      natLog_add_one_le_rpow_ninety_sixth (by omega) hq_le_X
    have h2J_le_X : 2 * J ≤ X := by
      have h2_le_X78 : (2 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
        have h2_84 : (2 : ℝ) ≤ (2 : ℝ) ^ (84 : ℝ) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (84 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        calc (2 : ℝ) ≤ (2 : ℝ) ^ (84 : ℝ) := h2_84
          _ = ((2 : ℝ) ^ (96 : ℝ)) ^ (7 / 8 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ (X : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hX_ge_2_96 (by norm_num)
      have h2J_le_XR : ((2 * J : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast
        calc 2 * (J : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 8 : ℝ) := by linarith only [hJ_le]
          _ ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right h2_le_X78 (by positivity)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos]
              norm_num
      exact_mod_cast h2J_le_XR
    have hH_sum_le : ∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ)) ≤ 96 * (X : ℝ) ^ (1 / 96 : ℝ) :=
      (sum_Icc_inv_le_log2_add_one (by omega)).trans
        (natLog_add_one_le_rpow_ninety_sixth (by omega) h2J_le_X)
    have hinner_bd : ∀ h ∈ Finset.Icc 1 (2 * J),
        ‖∑ k ∈ S_band,
            Andrica.Vendor.e ((h : ℝ) * (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)))‖ ≤
          (M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ)) := by
      intro h hh
      have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hh2 : h ≤ 2 * J := (Finset.mem_Icc.mp hh).2
      have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      set y : ℝ := (h : ℝ) * (X : ℝ) / 4
      have hy0 : 0 < y := by positivity
      have hphase_eq :
          (∑ k ∈ S_band,
              Andrica.Vendor.e ((h : ℝ) * (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)))) =
            Andrica.Vendor.e ((h : ℝ) * (c : ℝ) / 4) *
              ∑ k ∈ S_band, Andrica.Vendor.e (y / (k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := by
          simp only [S_band, Finset.mem_Ico] at hk
          omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hfrac : ((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) =
            ((X : ℝ) / 4) / (k : ℝ) + (c : ℝ) / 4 := by
          push_cast
          field_simp [hk_pos.ne']
        rw [hfrac, mul_add, Andrica.Vendor.e_add, mul_comm (Andrica.Vendor.e _)]
        congr 1
        · congr 1; ring
        · congr 1; dsimp [y]; ring
      rw [hphase_eq, norm_mul, Andrica.Vendor.norm_e, one_mul]
      have hdy := sum_Ico_dyadic_prefix_t168 D₀ (K + 1) (by omega)
        (fun k ↦ Andrica.Vendor.e (y / (k : ℝ))) M
      rw [min_eq_left hK1_le_2MD₀] at hdy
      change ‖∑ k ∈ Finset.Ico D₀ (K + 1), Andrica.Vendor.e (y / (k : ℝ))‖ ≤ _
      rw [hdy]
      have hblk_bd : ∀ m ∈ Finset.range M,
          ‖∑ k ∈ Finset.Ico (min (K + 1) (2 ^ m * D₀)) (min (K + 1) (2 ^ (m + 1) * D₀)),
              Andrica.Vendor.e (y / (k : ℝ))‖ ≤
            6528 * (X : ℝ) ^ (11 / 24 : ℝ) := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hm_le_lq : m ≤ lq := by omega
        have hDm_le_K : 2 ^ m * D₀ ≤ K :=
          (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) hm_le_lq)).trans
            h2lqD₀_le_K
        rw [min_eq_right (by omega : 2 ^ m * D₀ ≤ K + 1)]
        set D' := 2 ^ m * D₀
        set B' := min (K + 1) (2 ^ (m + 1) * D₀)
        have hD'5 : 5 ≤ D' := by
          dsimp [D']
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
          nlinarith only [hD₀5, hpow]
        have hD'B' : D' ≤ B' :=
          le_min (by omega)
            (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))
        have hB'2 : B' ≤ 2 * D' := by
          refine (min_le_right _ _).trans_eq ?_
          dsimp [D']
          ring
        have hweyl := norm_sum_e_div_dyadic_weyl_one_sixth_all_pos_le hD'5 hD'B' hB'2 hy0
        have hD'_le_2X712 : (D' : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 12 : ℝ) :=
          (by exact_mod_cast hDm_le_K : (D' : ℝ) ≤ (K : ℝ)).trans hK
        have htermA : 8 * ((D' : ℝ) ^ 2 / y) ≤ 128 * (X : ℝ) ^ (11 / 24 : ℝ) := by
          have hy_lb : (X : ℝ) / 4 ≤ y := by
            dsimp [y]
            have : (X : ℝ) / 4 = 1 * (X : ℝ) / 4 := by ring
            rw [this]
            gcongr
          have hD'sq : (D' : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ (7 / 6 : ℝ) := by
            calc (D' : ℝ) ^ 2 ≤ (2 * (X : ℝ) ^ (7 / 12 : ℝ)) ^ 2 := by gcongr
              _ = 4 * ((X : ℝ) ^ (7 / 12 : ℝ)) ^ 2 := by ring
              _ = 4 * (X : ℝ) ^ (7 / 6 : ℝ) := by
                  rw [← Real.rpow_natCast ((X : ℝ) ^ (7 / 12 : ℝ)) 2,
                    ← Real.rpow_mul hX_pos.le]
                  norm_num
          have hdiv1 : (D' : ℝ) ^ 2 / y ≤ (4 * (X : ℝ) ^ (7 / 6 : ℝ)) / ((X : ℝ) / 4) :=
            div_le_div₀ (by positivity) hD'sq (by positivity) hy_lb
          have hdiv2 : (4 * (X : ℝ) ^ (7 / 6 : ℝ)) / ((X : ℝ) / 4) =
              16 * (X : ℝ) ^ (1 / 6 : ℝ) := by
            have hX76_div : (X : ℝ) ^ (7 / 6 : ℝ) / (X : ℝ) = (X : ℝ) ^ (1 / 6 : ℝ) := by
              calc (X : ℝ) ^ (7 / 6 : ℝ) / (X : ℝ)
                  = (X : ℝ) ^ (7 / 6 : ℝ) * (X : ℝ) ^ (-1 : ℝ) := by
                    rw [div_eq_mul_inv, Real.rpow_neg_one]
                _ = (X : ℝ) ^ (1 / 6 : ℝ) := by
                    rw [← Real.rpow_add hX_pos]
                    norm_num
            calc (4 * (X : ℝ) ^ (7 / 6 : ℝ)) / ((X : ℝ) / 4)
                = 16 * ((X : ℝ) ^ (7 / 6 : ℝ) / (X : ℝ)) := by ring
              _ = 16 * (X : ℝ) ^ (1 / 6 : ℝ) := by rw [hX76_div]
          have h16_1124 : (X : ℝ) ^ (1 / 6 : ℝ) ≤ (X : ℝ) ^ (11 / 24 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          linarith only [hdiv1, hdiv2, h16_1124]
        have htermB : 4000 * y ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤
            6400 * (X : ℝ) ^ (11 / 24 : ℝ) := by
          have hy_ub : y ≤ (X : ℝ) ^ (9 / 8 : ℝ) := by
            dsimp [y]
            have hh2R : (h : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hh2
            have hnn : 0 ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) := by positivity
            calc (h : ℝ) * (X : ℝ) / 4
                ≤ (2 * (J : ℝ)) * (X : ℝ) / 4 := by gcongr
              _ ≤ (2 * (X : ℝ) ^ (1 / 8 : ℝ)) * (X : ℝ) / 4 := by gcongr
              _ ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) := by linarith only [hnn]
              _ = (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (X : ℝ) ^ (9 / 8 : ℝ) := by
                  rw [← Real.rpow_add hX_pos]
                  norm_num
          have hy16 : y ^ (1 / 6 : ℝ) ≤ (X : ℝ) ^ (3 / 16 : ℝ) := by
            calc y ^ (1 / 6 : ℝ) ≤ ((X : ℝ) ^ (9 / 8 : ℝ)) ^ (1 / 6 : ℝ) :=
                  Real.rpow_le_rpow hy0.le hy_ub (by norm_num)
              _ = (X : ℝ) ^ (3 / 16 : ℝ) := by
                  rw [← Real.rpow_mul hX_pos.le]
                  norm_num
          have hD'13 : (D' : ℝ) ^ (1 / 3 : ℝ) ≤ (8 / 5 : ℝ) * (X : ℝ) ^ (7 / 36 : ℝ) := by
            have h2_13 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 8 / 5 := by
              have hpow3 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (8 / 5 : ℝ) ^ (3 : ℕ) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 3,
                  ← Real.rpow_mul (by norm_num)]
                norm_num
              exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hpow3
            calc (D' : ℝ) ^ (1 / 3 : ℝ) ≤ (2 * (X : ℝ) ^ (7 / 12 : ℝ)) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hD'_le_2X712 (by norm_num)
              _ = (2 : ℝ) ^ (1 / 3 : ℝ) * ((X : ℝ) ^ (7 / 12 : ℝ)) ^ (1 / 3 : ℝ) :=
                  Real.mul_rpow (by norm_num) (by positivity)
              _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (7 / 36 : ℝ) := by
                  rw [← Real.rpow_mul hX_pos.le]
                  norm_num
              _ ≤ (8 / 5 : ℝ) * (X : ℝ) ^ (7 / 36 : ℝ) :=
                  mul_le_mul_of_nonneg_right h2_13 (by positivity)
          have hprod : y ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ) ≤
              (8 / 5 : ℝ) * (X : ℝ) ^ (11 / 24 : ℝ) := by
            calc y ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ)
                ≤ (X : ℝ) ^ (3 / 16 : ℝ) * ((8 / 5 : ℝ) * (X : ℝ) ^ (7 / 36 : ℝ)) :=
                  mul_le_mul hy16 hD'13 (by positivity) (by positivity)
              _ = (8 / 5 : ℝ) * ((X : ℝ) ^ (3 / 16 : ℝ) * (X : ℝ) ^ (7 / 36 : ℝ)) := by ring
              _ = (8 / 5 : ℝ) * (X : ℝ) ^ (55 / 144 : ℝ) := by
                  rw [← Real.rpow_add hX_pos]
                  norm_num
              _ ≤ (8 / 5 : ℝ) * (X : ℝ) ^ (11 / 24 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) (by norm_num)
          calc 4000 * y ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ)
              = 4000 * (y ^ (1 / 6 : ℝ) * (D' : ℝ) ^ (1 / 3 : ℝ)) := by ring
            _ ≤ 4000 * ((8 / 5 : ℝ) * (X : ℝ) ^ (11 / 24 : ℝ)) := by gcongr
            _ = 6400 * (X : ℝ) ^ (11 / 24 : ℝ) := by ring
        linarith only [hweyl, htermA, htermB]
      calc ‖∑ m ∈ Finset.range M,
              ∑ k ∈ Finset.Ico (min (K + 1) (2 ^ m * D₀)) (min (K + 1) (2 ^ (m + 1) * D₀)),
                Andrica.Vendor.e (y / (k : ℝ))‖
          ≤ ∑ m ∈ Finset.range M,
              ‖∑ k ∈ Finset.Ico (min (K + 1) (2 ^ m * D₀)) (min (K + 1) (2 ^ (m + 1) * D₀)),
                  Andrica.Vendor.e (y / (k : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.range M, (6528 * (X : ℝ) ^ (11 / 24 : ℝ)) := Finset.sum_le_sum hblk_bd
        _ = (M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hterm2 :
        1200 * ∑ h ∈ Finset.Icc 1 (2 * J),
          (1 / (h : ℝ)) *
            ‖∑ k ∈ S_band,
              Andrica.Vendor.e ((h : ℝ) * (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)))‖ ≤
          72194457600 * (X : ℝ) ^ (23 / 48 : ℝ) := by
      have hsum_le :
          ∑ h ∈ Finset.Icc 1 (2 * J),
            (1 / (h : ℝ)) *
              ‖∑ k ∈ S_band,
                Andrica.Vendor.e ((h : ℝ) * (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)))‖ ≤
          (96 * (X : ℝ) ^ (1 / 96 : ℝ)) * ((M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ))) := by
        calc ∑ h ∈ Finset.Icc 1 (2 * J),
              (1 / (h : ℝ)) *
                ‖∑ k ∈ S_band,
                  Andrica.Vendor.e ((h : ℝ) * (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)))‖
            ≤ ∑ h ∈ Finset.Icc 1 (2 * J),
                (1 / (h : ℝ)) * ((M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ))) := by
              refine Finset.sum_le_sum fun h hh ↦ ?_
              exact mul_le_mul_of_nonneg_left (hinner_bd h hh) (by positivity)
          _ = (∑ h ∈ Finset.Icc 1 (2 * J), (1 / (h : ℝ))) *
                ((M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ))) := by
              rw [← Finset.sum_mul]
          _ ≤ (96 * (X : ℝ) ^ (1 / 96 : ℝ)) * ((M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ))) :=
              mul_le_mul_of_nonneg_right hH_sum_le (by positivity)
      have hM_mul : (96 * (X : ℝ) ^ (1 / 96 : ℝ)) * ((M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ))) ≤
          60162048 * (X : ℝ) ^ (23 / 48 : ℝ) := by
        calc (96 * (X : ℝ) ^ (1 / 96 : ℝ)) * ((M : ℝ) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ)))
            ≤ (96 * (X : ℝ) ^ (1 / 96 : ℝ)) *
                ((96 * (X : ℝ) ^ (1 / 96 : ℝ)) * (6528 * (X : ℝ) ^ (11 / 24 : ℝ))) := by
              gcongr
          _ = 60162048 * ((X : ℝ) ^ (1 / 96 : ℝ) * (X : ℝ) ^ (1 / 96 : ℝ) *
                (X : ℝ) ^ (11 / 24 : ℝ)) := by ring
          _ = 60162048 * (X : ℝ) ^ (23 / 48 : ℝ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              norm_num
      have hmul_1200 : 1200 * (60162048 * (X : ℝ) ^ (23 / 48 : ℝ)) =
          72194457600 * (X : ℝ) ^ (23 / 48 : ℝ) := by ring
      linarith only [hsum_le, hM_mul, hmul_1200]
    have hband_bd :
        |∑ k ∈ S_band,
            (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| ≤
          72194458400 * (X : ℝ) ^ (23 / 48 : ℝ) := by
      linarith only [hsaw, hterm1, hterm2]
    have hpref := hprefix_bd K₀ le_rfl
    calc |∑ k ∈ Finset.Icc 1 K₀,
            (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) +
          ∑ k ∈ S_band,
            (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)|
        ≤ |∑ k ∈ Finset.Icc 1 K₀,
            (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| +
          |∑ k ∈ S_band,
            (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| :=
          abs_add_le _ _
      _ ≤ (X : ℝ) ^ (23 / 48 : ℝ) + 72194458400 * (X : ℝ) ^ (23 / 48 : ℝ) :=
          add_le_add hpref hband_bd
      _ = 72194458401 * (X : ℝ) ^ (23 / 48 : ℝ) := by ring

/-- **T168.2 (Unconditional `O(X^{23/48})` Shifted-Quarter Sawtooth Sum Up To `2 * X^{7/12}`)**:
Uses `(1/6, 2/3)` Weyl (`T111.1`) + Jackson–Fejér (`T92.1`) after factoring out the unit constant `e(h c / 4)`. -/
theorem exists_abs_sum_shifted_quarter_fract_le_rpow (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X K : ℕ, 1 ≤ X →
      (K : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 12 : ℝ) →
        |∑ k ∈ Finset.Icc 1 K,
          (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| ≤
          C * (X : ℝ) ^ (23 / 48 : ℝ) := by
  refine ⟨72194458401, by norm_num, fun X K hX hK ↦ ?_⟩
  by_cases hX_small : X < 2 ^ 96
  · have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hX_le : (X : ℝ) ≤ (2 : ℝ) ^ (96 : ℝ) := le_two_pow_96_rpow_of_le hX_small.le
    have hfract_half : ∀ k : ℕ,
        |Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2| ≤ 1 / 2 := by
      intro k
      have h0 := Int.fract_nonneg (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ))
      have h1 := Int.fract_lt_one (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ))
      exact abs_le.mpr ⟨by linarith only [h0], by linarith only [h1]⟩
    have hsum_le :
        |∑ k ∈ Finset.Icc 1 K,
          (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| ≤
          (K : ℝ) := by
      calc |∑ k ∈ Finset.Icc 1 K,
            (Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)|
          ≤ ∑ k ∈ Finset.Icc 1 K,
              |Int.fract (((X + c * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 K, (1 / 2 : ℝ) := Finset.sum_le_sum fun k _ ↦ hfract_half k
        _ = (K : ℝ) * (1 / 2) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
        _ ≤ (K : ℝ) := by linarith only [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have hX548 : (X : ℝ) ^ (5 / 48 : ℝ) ≤ 1024 := by
      calc (X : ℝ) ^ (5 / 48 : ℝ) ≤ ((2 : ℝ) ^ (96 : ℝ)) ^ (5 / 48 : ℝ) :=
            Real.rpow_le_rpow hX_pos.le hX_le (by norm_num)
        _ = 1024 := by
            rw [← Real.rpow_mul (by norm_num)]
            norm_num
    have hX712 : (X : ℝ) ^ (7 / 12 : ℝ) ≤ 1024 * (X : ℝ) ^ (23 / 48 : ℝ) := by
      have hsplit : (X : ℝ) ^ (7 / 12 : ℝ) = (X : ℝ) ^ (5 / 48 : ℝ) * (X : ℝ) ^ (23 / 48 : ℝ) := by
        rw [← Real.rpow_add hX_pos]
        norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hX548 (by positivity)
    have hnn : 0 ≤ (X : ℝ) ^ (23 / 48 : ℝ) := by positivity
    linarith only [hsum_le, hK, hX712, hnn]
  · exact abs_sum_shifted_quarter_fract_large_X (by omega) hK

private lemma nat_div_cast_eq_div_sub_fract (A B : ℕ) (hB : 0 < B) :
    ((A / B : ℕ) : ℝ) = (A : ℝ) / (B : ℝ) - Int.fract ((A : ℝ) / (B : ℝ)) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  have hdm : B * (A / B) + A % B = A := Nat.div_add_mod A B
  have hdmR : (B : ℝ) * ((A / B : ℕ) : ℝ) + ((A % B : ℕ) : ℝ) = (A : ℝ) := by
    exact_mod_cast hdm
  field_simp [hB_pos.ne']
  linarith only [hdmR]

private lemma period_four_sum_rewrite (X k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Finset.Icc 1 (X / k), chiFourReal d =
      1 / 2 -
        (Int.fract (((X + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) +
        (Int.fract (((X + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) := by
  have hS4 := chiFourReal_mul_and_period_four_sum.2.1 (X / k)
  have hdiv3 := chiFourReal_mul_and_period_four_sum.2.2 X k 3 hk
  have hdiv1 := chiFourReal_mul_and_period_four_sum.2.2 X k 1 hk
  rw [hS4, hdiv3, hdiv1, nat_div_cast_eq_div_sub_fract (X + 3 * k) (4 * k) (by omega),
    nat_div_cast_eq_div_sub_fract (X + 1 * k) (4 * k) (by omega)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  push_cast
  field_simp [hk_pos.ne']
  ring

private lemma period_four_sum_bounds (M : ℕ) :
    0 ≤ (∑ d ∈ Finset.Icc 1 M, chiFourReal d) ∧
      (∑ d ∈ Finset.Icc 1 M, chiFourReal d) ≤ 1 := by
  rw [chiFourReal_mul_and_period_four_sum.2.1 M]
  have hM4 : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
  rcases hM4 with h | h | h | h
  · have : (M + 3) / 4 = (M + 1) / 4 := by omega
    rw [this]; norm_num
  · have : (M + 3) / 4 = (M + 1) / 4 + 1 := by omega
    rw [this]; push_cast; norm_num
  · have : (M + 3) / 4 = (M + 1) / 4 + 1 := by omega
    rw [this]; push_cast; norm_num
  · have : (M + 3) / 4 = (M + 1) / 4 := by omega
    rw [this]; norm_num

private lemma asymmetric_hyperbola_chiFourReal {L U D : ℕ}
    (hL : 1 ≤ L) (hLU : L ≤ U) (hD : 1 ≤ D) :
    (∑ m ∈ Finset.Ioc L U, ∑ d ∈ m.divisors, chiFourReal d) =
      (∑ d ∈ Finset.Icc 1 D, chiFourReal d * (((U / d : ℕ) : ℝ) - ((L / d : ℕ) : ℝ))) +
        ∑ k ∈ Finset.Icc 1 (U / (D + 1)),
          ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
            (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)) := by
  rw [Finset.sum_sigma']
  set S0 := (Finset.Ioc L U).sigma (fun m ↦ m.divisors)
  set Pairs := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U)).filter
    (fun dk : ℕ × ℕ ↦ L < dk.1 * dk.2 ∧ dk.1 * dk.2 ≤ U)
  have hbij_pairs :
      (∑ x ∈ S0, chiFourReal x.2) = ∑ dk ∈ Pairs, chiFourReal dk.1 := by
    refine Finset.sum_bij'
      (fun x _ ↦ (x.2, x.1 / x.2))
      (fun dk _ ↦ ⟨dk.1 * dk.2, dk.1⟩)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨hLm, hmU⟩, hd_dvd, _⟩
      have hd_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hd_dvd
      have hd_le : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hd_dvd
      have hk_pos : 0 < x.1 / x.2 := Nat.div_pos hd_le hd_pos
      have hk_le : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, ?_⟩
      · rw [hmul]; exact hLm
      · rw [hmul]; exact hmU
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨hd1, _⟩, ⟨hk1, _⟩⟩, hLm, hmU⟩
      simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
      exact ⟨⟨hLm, hmU⟩, dvd_mul_right dk.1 dk.2, by omega⟩
    · simp only [S0, Finset.mem_sigma, Nat.mem_divisors] at hx
      ext <;> simp [Nat.mul_div_cancel' hx.2.1]
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      ext <;> simp [Nat.mul_div_cancel_left _ (by omega : 0 < dk.1)]
  rw [hbij_pairs]
  set P_le := Pairs.filter (fun dk : ℕ × ℕ ↦ dk.1 ≤ D)
  set P_gt := Pairs.filter (fun dk : ℕ × ℕ ↦ D < dk.1)
  have hP_union : Pairs = P_le ∪ P_gt := by
    ext dk
    simp only [Finset.mem_union, P_le, P_gt, Finset.mem_filter]
    constructor
    · intro h
      rcases le_or_gt dk.1 D with hdD | hdD
      · exact Or.inl ⟨h, hdD⟩
      · exact Or.inr ⟨h, hdD⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint P_le P_gt := by
    rw [Finset.disjoint_left]
    intro dk h1 h2
    simp only [P_le, P_gt, Finset.mem_filter] at h1 h2
    omega
  rw [hP_union, Finset.sum_union hdisj]
  have hsum_le :
      (∑ dk ∈ P_le, chiFourReal dk.1) =
        ∑ d ∈ Finset.Icc 1 D, chiFourReal d * (((U / d : ℕ) : ℝ) - ((L / d : ℕ) : ℝ)) := by
    set S_le := (Finset.Icc 1 D).sigma (fun d ↦ Finset.Ioc (L / d) (U / d))
    have hbij_le : (∑ dk ∈ P_le, chiFourReal dk.1) = ∑ x ∈ S_le, chiFourReal x.1 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.1, dk.2⟩)
        (fun x _ ↦ (x.1, x.2))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_le, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨hd1, _⟩, ⟨_, _⟩⟩, hLm, hmU⟩, hdD⟩
        have hLd : L / dk.1 < dk.2 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.1)).mpr (by rw [mul_comm]; exact hLm)
        have hUd : dk.2 ≤ U / dk.1 :=
          (Nat.le_div_iff_mul_le (by omega : 0 < dk.1)).mpr (by rw [mul_comm]; exact hmU)
        simp only [S_le, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hd1, hdD⟩, ⟨hLd, hUd⟩⟩
      · simp only [S_le, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hd1, hdD⟩, ⟨hLd, hUd⟩⟩
        have hLm : L < x.1 * x.2 := by
          rw [mul_comm]
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hLd
        have hmU : x.1 * x.2 ≤ U := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hUd
        have hk1 : 1 ≤ x.2 := by
          by_contra hk0
          have : x.2 = 0 := by omega
          rw [this, mul_zero] at hLm
          omega
        have hdU : x.1 ≤ U := Nat.le_trans (Nat.le_mul_of_pos_right x.1 hk1) hmU
        have hkU : x.2 ≤ U := le_trans hUd (Nat.div_le_self U x.1)
        simp only [P_le, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, hdU⟩, ⟨hk1, hkU⟩⟩, hLm, hmU⟩, hdD⟩
    rw [hbij_le]
    dsimp only [S_le]
    rw [← Finset.sum_sigma' (f := fun d _ ↦ chiFourReal d)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]
    congr 1
    exact Nat.cast_sub (Nat.div_le_div_right hLU)
  have hsum_gt :
      (∑ dk ∈ P_gt, chiFourReal dk.1) =
        ∑ k ∈ Finset.Icc 1 (U / (D + 1)),
          ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
            (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)) := by
    set S_gt := (Finset.Icc 1 (U / (D + 1))).sigma (fun k ↦ Finset.Ioc (max D (L / k)) (U / k))
    have hbij_gt : (∑ dk ∈ P_gt, chiFourReal dk.1) = ∑ x ∈ S_gt, chiFourReal x.2 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.2, dk.1⟩)
        (fun x _ ↦ (x.2, x.1))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_gt, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨_, _⟩, ⟨hk1, _⟩⟩, hLm, hmU⟩, hdD⟩
        have hk_le : dk.2 ≤ U / (D + 1) := by
          refine (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mpr ?_
          nlinarith only [hdD, hmU]
        have hLk : L / dk.2 < dk.1 := by
          refine (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.2)).mpr ?_
          nlinarith only [hLm]
        have hUk : dk.1 ≤ U / dk.2 := by
          refine (Nat.le_div_iff_mul_le (by omega : 0 < dk.2)).mpr ?_
          nlinarith only [hmU]
        simp only [S_gt, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hk1, hk_le⟩, ⟨max_lt hdD hLk, hUk⟩⟩
      · simp only [S_gt, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hk1, _⟩, ⟨hmax, hUk⟩⟩
        have hdD : D < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
        have hLk : L / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
        have hLm : L < x.2 * x.1 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hLk
        have hmU : x.2 * x.1 ≤ U :=
          (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hUk
        have hdU : x.2 ≤ U := le_trans hUk (Nat.div_le_self U x.1)
        have hkU : x.1 ≤ U := Nat.le_trans (Nat.le_mul_of_pos_left x.1 (by omega)) hmU
        simp only [P_gt, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, hdU⟩, ⟨hk1, hkU⟩⟩, hLm, hmU⟩, hdD⟩
    rw [hbij_gt]
    dsimp only [S_gt]
    rw [← Finset.sum_sigma' (f := fun _ d ↦ chiFourReal d)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hD_le_Uk : D ≤ U / k := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr ?_
      have hk_mul : k * (D + 1) ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mp hk.2
      nlinarith only [hk_mul]
    have hL_le_Uk : L / k ≤ U / k := Nat.div_le_div_right hLU
    have hsub : Finset.Icc 1 (max D (L / k)) ⊆ Finset.Icc 1 (U / k) :=
      Finset.Icc_subset_Icc_right (max_le hD_le_Uk hL_le_Uk)
    have hsdiff : Finset.Icc 1 (U / k) \ Finset.Icc 1 (max D (L / k)) =
        Finset.Ioc (max D (L / k)) (U / k) := by
      ext d
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hsum := Finset.sum_sdiff hsub (f := chiFourReal)
    rw [hsdiff] at hsum
    linarith only [hsum]
  rw [hsum_le, hsum_gt]

/-- **T168.3 (General Unconditional `O(L^{23/48})` Short-Interval Jacobi Divisor Asymptotic)**:
For all `1 ≤ L ≤ U` with `U - L ≤ 3 * √L`, `∑_{m ∈ (L, U]} ∑_{d ∣ m} χ_{-4}(d) = (π / 4) * (U - L) + O(L^{23/48})`. -/
theorem exists_abs_sum_Ioc_divisor_chiFourReal_sub_pi_div_four_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L U : ℕ, 1 ≤ L → L ≤ U →
      ((U - L : ℕ) : ℝ) ≤ 3 * Real.sqrt (L : ℝ) →
        |(∑ m ∈ Finset.Ioc L U, ∑ d ∈ m.divisors, chiFourReal d) -
          (Real.pi / 4) * ((U - L : ℕ) : ℝ)| ≤
          C * (L : ℝ) ^ (23 / 48 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_sum_shifted_quarter_fract_le_rpow 1
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_abs_sum_shifted_quarter_fract_le_rpow 3
  set C_small : ℝ := (3 * (2 : ℝ) ^ (48 : ℝ)) * (4 * (2 : ℝ) ^ (96 : ℝ) + 1)
  set C_tot : ℝ := max C_small (18 + 3 * C₁ + 3 * C₃)
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_tot, hC_tot_pos, fun L U hL hLU hspan ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  by_cases hL_small : L < 2 ^ 96
  · have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ (96 : ℝ) := le_two_pow_96_rpow_of_le hL_small.le
    have hsqrt_le : Real.sqrt (L : ℝ) ≤ (2 : ℝ) ^ (48 : ℝ) := by
      calc Real.sqrt (L : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (96 : ℝ)) := Real.sqrt_le_sqrt hL_le
        _ = Real.sqrt (((2 : ℝ) ^ (48 : ℝ)) ^ (2 : ℕ)) := by
            congr 1
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (48 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ = (2 : ℝ) ^ (48 : ℝ) := Real.sqrt_sq (by positivity)
    have hUL_le : ((U - L : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ (48 : ℝ) :=
      hspan.trans (by linarith only [hsqrt_le])
    have hU_le : (U : ℝ) ≤ 4 * (2 : ℝ) ^ (96 : ℝ) := by
      have hU_eq : (U : ℝ) = (L : ℝ) + ((U - L : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_cancel' hLU).symm
      have h48_96 : 3 * (2 : ℝ) ^ (48 : ℝ) ≤ 3 * (2 : ℝ) ^ (96 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by norm_num)
      linarith only [hU_eq, hL_le, hUL_le, h48_96]
    have hchi_abs : ∀ d : ℕ, |chiFourReal d| ≤ 1 := by
      intro d
      unfold chiFourReal
      split_ifs <;> norm_num
    have hdiv_bd : ∀ m ∈ Finset.Ioc L U,
        |∑ d ∈ m.divisors, chiFourReal d| ≤ (U : ℝ) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have hm_pos : 0 < m := by omega
      have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦ by
        rw [Nat.mem_divisors] at hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos hd.1 hm_pos, Nat.le_of_dvd hm_pos hd.1⟩
      calc |∑ d ∈ m.divisors, chiFourReal d|
          ≤ ∑ d ∈ m.divisors, |chiFourReal d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ hchi_abs d
        _ = (m.divisors.card : ℝ) := by simp
        _ ≤ (m : ℝ) := by
            have hcard : m.divisors.card ≤ m := by
              calc m.divisors.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
                _ = m := by rw [Nat.card_Icc]; omega
            exact_mod_cast hcard
        _ ≤ (U : ℝ) := by exact_mod_cast hm.2
    have hsum_bd : |∑ m ∈ Finset.Ioc L U, ∑ d ∈ m.divisors, chiFourReal d| ≤
        ((U - L : ℕ) : ℝ) * (U : ℝ) := by
      calc |∑ m ∈ Finset.Ioc L U, ∑ d ∈ m.divisors, chiFourReal d|
          ≤ ∑ m ∈ Finset.Ioc L U, |∑ d ∈ m.divisors, chiFourReal d| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Ioc L U, (U : ℝ) := Finset.sum_le_sum hdiv_bd
        _ = ((U - L : ℕ) : ℝ) * (U : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have hpi_bd : |(Real.pi / 4) * ((U - L : ℕ) : ℝ)| ≤ ((U - L : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity [Real.pi_pos]),
        abs_of_nonneg (Nat.cast_nonneg _)]
      have hpi4 : Real.pi / 4 ≤ 1 := by linarith only [Real.pi_lt_four]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hpi4
    have hLrpow_ge1 : 1 ≤ (L : ℝ) ^ (23 / 48 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    calc |(∑ m ∈ Finset.Ioc L U, ∑ d ∈ m.divisors, chiFourReal d) -
            (Real.pi / 4) * ((U - L : ℕ) : ℝ)|
        ≤ |∑ m ∈ Finset.Ioc L U, ∑ d ∈ m.divisors, chiFourReal d| +
            |(Real.pi / 4) * ((U - L : ℕ) : ℝ)| := abs_sub _ _
      _ ≤ ((U - L : ℕ) : ℝ) * ((U : ℝ) + 1) := by linarith only [hsum_bd, hpi_bd]
      _ ≤ C_small := by
          dsimp [C_small]
          exact mul_le_mul hUL_le (by linarith only [hU_le]) (by positivity) (by positivity)
      _ ≤ C_small * (L : ℝ) ^ (23 / 48 : ℝ) := le_mul_of_one_le_right (by positivity) hLrpow_ge1
      _ ≤ C_tot * (L : ℝ) ^ (23 / 48 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hL96 : 2 ^ 96 ≤ L := by omega
    have hL_ge_2_96 : (2 : ℝ) ^ (96 : ℝ) ≤ (L : ℝ) := two_pow_96_rpow_le_of_le hL96
    set D : ℕ := Nat.floor ((L : ℝ) ^ (5 / 12 : ℝ))
    have hL512_ge : (2 : ℝ) ^ (40 : ℝ) ≤ (L : ℝ) ^ (5 / 12 : ℝ) := by
      calc (2 : ℝ) ^ (40 : ℝ) = ((2 : ℝ) ^ (96 : ℝ)) ^ (5 / 12 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (L : ℝ) ^ (5 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hL_ge_2_96 (by norm_num)
    have h2_40 : (9 : ℝ) ≤ (2 : ℝ) ^ (40 : ℝ) := by
      have h1 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have hD1 : 1 ≤ D := Nat.le_floor (by linarith only [h2_40, hL512_ge])
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have hD_le : (D : ℝ) ≤ (L : ℝ) ^ (5 / 12 : ℝ) := Nat.floor_le (by positivity)
    have hL512_lt_D1 : (L : ℝ) ^ (5 / 12 : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have hL512_le_2D : (L : ℝ) ^ (5 / 12 : ℝ) ≤ 2 * (D : ℝ) := by
      have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      linarith only [hL512_lt_D1, hD1R]
    have hU_le_2L : U ≤ 2 * L := by
      have hsqrt_le_L3 : Real.sqrt (L : ℝ) ≤ (L : ℝ) / 3 := by
        refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
        have h9_96 : (9 : ℝ) ≤ (2 : ℝ) ^ (96 : ℝ) := by
          have h1 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
        have h9L : (9 : ℝ) ≤ (L : ℝ) := h9_96.trans hL_ge_2_96
        nlinarith only [h9L]
      have hUL_R : ((U - L : ℕ) : ℝ) ≤ (L : ℝ) :=
        hspan.trans (by linarith only [hsqrt_le_L3, hL_pos])
      have hUL_nat : U - L ≤ L := by exact_mod_cast hUL_R
      omega
    have hU_le_2L_R : (U : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hU_le_2L
    have hU_rpow : (U : ℝ) ^ (23 / 48 : ℝ) ≤ 2 * (L : ℝ) ^ (23 / 48 : ℝ) := by
      calc (U : ℝ) ^ (23 / 48 : ℝ) ≤ (2 * (L : ℝ)) ^ (23 / 48 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hU_le_2L_R (by norm_num)
        _ = (2 : ℝ) ^ (23 / 48 : ℝ) * (L : ℝ) ^ (23 / 48 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (L : ℝ) ^ (23 / 48 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (23 / 48 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hhyp := asymmetric_hyperbola_chiFourReal hL hLU hD1
    rw [hhyp]
    set K : ℕ := U / (D + 1)
    have hK_le_2L712 : (K : ℝ) ≤ 2 * (L : ℝ) ^ (7 / 12 : ℝ) := by
      have hK_div : (K : ℝ) ≤ (U : ℝ) / ((D + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self U (D + 1)
      have hD1_ge : (L : ℝ) ^ (5 / 12 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by
        push_cast
        exact hL512_lt_D1.le
      have hL_div_512 : (L : ℝ) / (L : ℝ) ^ (5 / 12 : ℝ) = (L : ℝ) ^ (7 / 12 : ℝ) := by
        calc (L : ℝ) / (L : ℝ) ^ (5 / 12 : ℝ)
            = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(5 / 12 : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_neg hL_pos.le, div_eq_mul_inv]
          _ = (L : ℝ) ^ (7 / 12 : ℝ) := by
              rw [← Real.rpow_add hL_pos]
              norm_num
      calc (K : ℝ) ≤ (U : ℝ) / ((D + 1 : ℕ) : ℝ) := hK_div
        _ ≤ (2 * (L : ℝ)) / (L : ℝ) ^ (5 / 12 : ℝ) :=
            div_le_div₀ (by positivity) hU_le_2L_R (by positivity) hD1_ge
        _ = 2 * ((L : ℝ) / (L : ℝ) ^ (5 / 12 : ℝ)) := by ring
        _ = 2 * (L : ℝ) ^ (7 / 12 : ℝ) := by rw [hL_div_512]
    have hK_le_2U712 : (K : ℝ) ≤ 2 * (U : ℝ) ^ (7 / 12 : ℝ) :=
      hK_le_2L712.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hL_pos.le (by exact_mod_cast hLU) (by norm_num)) (by norm_num))
    have hchi_abs : ∀ d : ℕ, |chiFourReal d| ≤ 1 := by
      intro d; unfold chiFourReal; split_ifs <;> norm_num
    have hmain_d :
        |(∑ d ∈ Finset.Icc 1 D, chiFourReal d * (((U / d : ℕ) : ℝ) - ((L / d : ℕ) : ℝ))) -
            (Real.pi / 4) * ((U - L : ℕ) : ℝ)| ≤
          13 * (L : ℝ) ^ (23 / 48 : ℝ) := by
      have hd_eq :
          (∑ d ∈ Finset.Icc 1 D, chiFourReal d * (((U / d : ℕ) : ℝ) - ((L / d : ℕ) : ℝ))) =
            ((U - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) -
              ∑ d ∈ Finset.Icc 1 D,
                chiFourReal d * (Int.fract ((U : ℝ) / (d : ℝ)) - Int.fract ((L : ℝ) / (d : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        rw [nat_div_cast_eq_div_sub_fract U d hd1, nat_div_cast_eq_div_sub_fract L d hd1]
        have hUL_cast : ((U - L : ℕ) : ℝ) = (U : ℝ) - (L : ℝ) := Nat.cast_sub hLU
        rw [hUL_cast]
        field_simp [hd_pos.ne']
        ring
      rw [hd_eq]
      have hpart1 :
          |((U - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) -
              (Real.pi / 4) * ((U - L : ℕ) : ℝ)| ≤
            12 * (L : ℝ) ^ (23 / 48 : ℝ) := by
        have hfac :
            ((U - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) -
                (Real.pi / 4) * ((U - L : ℕ) : ℝ) =
              ((U - L : ℕ) : ℝ) * ((∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) - Real.pi / 4) := by
          ring
        rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hleib := abs_sum_chiFourReal_div_sub_pi_div_four_le hD1
        have h2D_le : 2 / (D : ℝ) ≤ 4 / (L : ℝ) ^ (5 / 12 : ℝ) := by
          rw [div_le_div_iff₀ hD_pos (by positivity)]
          linarith only [hL512_le_2D]
        have hsqrt_eq : Real.sqrt (L : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        calc ((U - L : ℕ) : ℝ) * |(∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ)) - Real.pi / 4|
            ≤ (3 * (L : ℝ) ^ (1 / 2 : ℝ)) * (4 / (L : ℝ) ^ (5 / 12 : ℝ)) := by
              rw [← hsqrt_eq]
              exact mul_le_mul hspan (hleib.trans h2D_le) (abs_nonneg _) (by positivity)
          _ = 12 * ((L : ℝ) ^ (1 / 2 : ℝ) / (L : ℝ) ^ (5 / 12 : ℝ)) := by ring
          _ = 12 * (L : ℝ) ^ (1 / 12 : ℝ) := by
              congr 1
              rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
              norm_num
          _ ≤ 12 * (L : ℝ) ^ (23 / 48 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)) (by norm_num)
      have hpart2 :
          |∑ d ∈ Finset.Icc 1 D,
              chiFourReal d * (Int.fract ((U : ℝ) / (d : ℝ)) - Int.fract ((L : ℝ) / (d : ℝ)))| ≤
            (L : ℝ) ^ (23 / 48 : ℝ) := by
        have hterm : ∀ d ∈ Finset.Icc 1 D,
            |chiFourReal d * (Int.fract ((U : ℝ) / (d : ℝ)) - Int.fract ((L : ℝ) / (d : ℝ)))| ≤ 1 := by
          intro d _
          rw [abs_mul]
          have h1 : |chiFourReal d| ≤ 1 := hchi_abs d
          have h2 : |Int.fract ((U : ℝ) / (d : ℝ)) - Int.fract ((L : ℝ) / (d : ℝ))| ≤ 1 := by
            have hu0 := Int.fract_nonneg ((U : ℝ) / (d : ℝ))
            have hu1 := Int.fract_lt_one ((U : ℝ) / (d : ℝ))
            have hl0 := Int.fract_nonneg ((L : ℝ) / (d : ℝ))
            have hl1 := Int.fract_lt_one ((L : ℝ) / (d : ℝ))
            exact abs_le.mpr ⟨by linarith only [hu0, hl1], by linarith only [hu1, hl0]⟩
          have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          linarith only [hmul]
        calc |∑ d ∈ Finset.Icc 1 D,
                chiFourReal d * (Int.fract ((U : ℝ) / (d : ℝ)) - Int.fract ((L : ℝ) / (d : ℝ)))|
            ≤ ∑ d ∈ Finset.Icc 1 D,
                |chiFourReal d * (Int.fract ((U : ℝ) / (d : ℝ)) - Int.fract ((L : ℝ) / (d : ℝ)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ Finset.Icc 1 D, (1 : ℝ) := Finset.sum_le_sum hterm
          _ = (D : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          _ ≤ (L : ℝ) ^ (5 / 12 : ℝ) := hD_le
          _ ≤ (L : ℝ) ^ (23 / 48 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      set P1 := ((U - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, chiFourReal d / (d : ℝ))
      set P2 := ∑ d ∈ Finset.Icc 1 D,
        chiFourReal d * (Int.fract ((U : ℝ) / (d : ℝ)) - Int.fract ((L : ℝ) / (d : ℝ)))
      set P3 := (Real.pi / 4) * ((U - L : ℕ) : ℝ)
      have hrearr : P1 - P2 - P3 = (P1 - P3) - P2 := by ring
      rw [hrearr]
      calc |(P1 - P3) - P2| ≤ |P1 - P3| + |P2| := abs_sub _ _
        _ ≤ 12 * (L : ℝ) ^ (23 / 48 : ℝ) + (L : ℝ) ^ (23 / 48 : ℝ) := add_le_add hpart1 hpart2
        _ = 13 * (L : ℝ) ^ (23 / 48 : ℝ) := by ring
    have htail_k :
        |∑ k ∈ Finset.Icc 1 K,
            ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
              (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))| ≤
          (5 + 3 * C₁ + 3 * C₃) * (L : ℝ) ^ (23 / 48 : ℝ) := by
      have hsplit_sum :
          (∑ k ∈ Finset.Icc 1 K,
              ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))) =
            (∑ k ∈ Finset.Icc 1 K,
                ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d))) +
              (∑ k ∈ Finset.Icc 1 K,
                ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit_sum]
      have hsaw_part :
          |∑ k ∈ Finset.Icc 1 K,
              ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d))| ≤
            (3 * C₁ + 3 * C₃) * (L : ℝ) ^ (23 / 48 : ℝ) := by
        have hrew :
            (∑ k ∈ Finset.Icc 1 K,
                ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d))) =
              - (∑ k ∈ Finset.Icc 1 K,
                    (Int.fract (((U + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)) +
                (∑ k ∈ Finset.Icc 1 K,
                    (Int.fract (((U + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)) +
                (∑ k ∈ Finset.Icc 1 K,
                    (Int.fract (((L + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)) -
                (∑ k ∈ Finset.Icc 1 K,
                    (Int.fract (((L + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)) := by
          have hterm : ∀ k ∈ Finset.Icc 1 K,
              (∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) =
                -(Int.fract (((U + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) +
                  (Int.fract (((U + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) +
                  (Int.fract (((L + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) -
                  (Int.fract (((L + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2) := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [period_four_sum_rewrite U k hk1, period_four_sum_rewrite L k hk1]
            ring
          rw [Finset.sum_congr rfl hterm]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [hrew]
        have hU3 := hC₃ U K (by omega) hK_le_2U712
        have hU1 := hC₁ U K (by omega) hK_le_2U712
        have hL3 := hC₃ L K hL hK_le_2L712
        have hL1 := hC₁ L K hL hK_le_2L712
        have hU3' : |∑ k ∈ Finset.Icc 1 K,
            (Int.fract (((U + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| ≤
            2 * C₃ * (L : ℝ) ^ (23 / 48 : ℝ) := by
          calc _ ≤ C₃ * (U : ℝ) ^ (23 / 48 : ℝ) := hU3
            _ ≤ C₃ * (2 * (L : ℝ) ^ (23 / 48 : ℝ)) := mul_le_mul_of_nonneg_left hU_rpow hC₃_pos.le
            _ = 2 * C₃ * (L : ℝ) ^ (23 / 48 : ℝ) := by ring
        have hU1' : |∑ k ∈ Finset.Icc 1 K,
            (Int.fract (((U + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)| ≤
            2 * C₁ * (L : ℝ) ^ (23 / 48 : ℝ) := by
          calc _ ≤ C₁ * (U : ℝ) ^ (23 / 48 : ℝ) := hU1
            _ ≤ C₁ * (2 * (L : ℝ) ^ (23 / 48 : ℝ)) := mul_le_mul_of_nonneg_left hU_rpow hC₁_pos.le
            _ = 2 * C₁ * (L : ℝ) ^ (23 / 48 : ℝ) := by ring
        set A := ∑ k ∈ Finset.Icc 1 K,
          (Int.fract (((U + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)
        set B := ∑ k ∈ Finset.Icc 1 K,
          (Int.fract (((U + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)
        set E := ∑ k ∈ Finset.Icc 1 K,
          (Int.fract (((L + 3 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)
        set F := ∑ k ∈ Finset.Icc 1 K,
          (Int.fract (((L + 1 * k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ)) - 1 / 2)
        have htri1 : |-A + B + E - F| ≤ |A| + |B| + |E| + |F| := by
          calc |-A + B + E - F| ≤ |-A + B + E| + |F| := abs_sub _ _
            _ ≤ (|-A + B| + |E|) + |F| := add_le_add (abs_add_le _ _) le_rfl
            _ ≤ ((|-A| + |B|) + |E|) + |F| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
            _ = |A| + |B| + |E| + |F| := by rw [abs_neg]
        linarith only [htri1, hU3', hU1', hL3, hL1]
      have hmax_part :
          |∑ k ∈ Finset.Icc 1 K,
              ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))| ≤
            5 * (L : ℝ) ^ (23 / 48 : ℝ) := by
        set K_L := L / (D + 1)
        have hterm_zero : ∀ k ∈ Finset.Icc 1 K, k ≤ K_L →
            (∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
              (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d) = 0 := by
          intro k hk hkle
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hmul : k * (D + 1) ≤ L := (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mp hkle
          have hD_le : D ≤ L / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by nlinarith only [hmul])
          rw [max_eq_right hD_le, sub_self]
        have hterm_one : ∀ k : ℕ,
            |(∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
              (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)| ≤ 1 := by
          intro k
          have h1 := period_four_sum_bounds (L / k)
          have h2 := period_four_sum_bounds (max D (L / k))
          exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
        have hsub_eq :
            ∑ k ∈ Finset.Icc 1 K,
                ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)) =
              ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L),
                ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun k ↦ k ≤ K_L)]
          have hz : ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k ≤ K_L),
              ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            exact hterm_zero k hk.1 hk.2
          rw [hz, zero_add]
        rw [hsub_eq]
        have hcard_le : (((Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L)).card : ℝ) ≤
            (K : ℝ) - (K_L : ℝ) + 1 := by
          have hsub : (Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L) ⊆ Finset.Ioc K_L K := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢
            exact ⟨by omega, hk.1.2⟩
          have hcard : ((Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L)).card ≤ K - K_L := by
            calc ((Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L)).card
                ≤ (Finset.Ioc K_L K).card := Finset.card_le_card hsub
              _ = K - K_L := Nat.card_Ioc K_L K
          have hKL_le_K : K_L ≤ K := Nat.div_le_div_right hLU
          have hcast : ((K - K_L : ℕ) : ℝ) = (K : ℝ) - (K_L : ℝ) :=
            Nat.cast_sub hKL_le_K
          have hcast_le : (((Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L)).card : ℝ) ≤
              ((K - K_L : ℕ) : ℝ) := by exact_mod_cast hcard
          linarith only [hcast_le, hcast]
        have hK_KL : (K : ℝ) - (K_L : ℝ) + 1 ≤ 5 * (L : ℝ) ^ (23 / 48 : ℝ) := by
          have hK_ub : (K : ℝ) ≤ (U : ℝ) / ((D + 1 : ℕ) : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self U (D + 1)
          have hKL_lb : (L : ℝ) / ((D + 1 : ℕ) : ℝ) - 1 ≤ (K_L : ℝ) := by
            have hlt : L < (K_L + 1) * (D + 1) := by
              have hdm := Nat.div_add_mod L (D + 1)
              have hmod := Nat.mod_lt L (by omega : 0 < D + 1)
              dsimp [K_L] at hdm ⊢
              nlinarith only [hdm, hmod]
            have hltR : (L : ℝ) < ((K_L : ℝ) + 1) * ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
            rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
            linarith only [hltR]
          have hD1_ge : (L : ℝ) ^ (5 / 12 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by
            push_cast
            exact hL512_lt_D1.le
          have hdiv_le : ((U : ℝ) - (L : ℝ)) / ((D + 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) ^ (1 / 12 : ℝ) := by
            have hUL_cast : (U : ℝ) - (L : ℝ) = ((U - L : ℕ) : ℝ) := (Nat.cast_sub hLU).symm
            rw [hUL_cast]
            calc ((U - L : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ)
                ≤ (3 * Real.sqrt (L : ℝ)) / (L : ℝ) ^ (5 / 12 : ℝ) :=
                  div_le_div₀ (by positivity) hspan (by positivity) hD1_ge
              _ = 3 * ((L : ℝ) ^ (1 / 2 : ℝ) / (L : ℝ) ^ (5 / 12 : ℝ)) := by
                  rw [Real.sqrt_eq_rpow]; ring
              _ = 3 * (L : ℝ) ^ (1 / 12 : ℝ) := by
                  congr 1
                  rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
                  norm_num
          have h112_le : (L : ℝ) ^ (1 / 12 : ℝ) ≤ (L : ℝ) ^ (23 / 48 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
          have h1_le : (1 : ℝ) ≤ (L : ℝ) ^ (23 / 48 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
          have hsub_div : (U : ℝ) / ((D + 1 : ℕ) : ℝ) - (L : ℝ) / ((D + 1 : ℕ) : ℝ) =
              ((U : ℝ) - (L : ℝ)) / ((D + 1 : ℕ) : ℝ) := by ring
          linarith only [hK_ub, hKL_lb, hdiv_le, h112_le, h1_le, hsub_div]
        calc |∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L),
                ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))|
            ≤ ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L),
                |(∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                  (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ hterm_one k
          _ = (((Finset.Icc 1 K).filter (fun k ↦ ¬ k ≤ K_L)).card : ℝ) := by simp
          _ ≤ 5 * (L : ℝ) ^ (23 / 48 : ℝ) := hcard_le.trans hK_KL
      calc |(∑ k ∈ Finset.Icc 1 K,
              ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d))) +
            (∑ k ∈ Finset.Icc 1 K,
              ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d)))|
          ≤ |∑ k ∈ Finset.Icc 1 K,
              ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d))| +
            |∑ k ∈ Finset.Icc 1 K,
              ((∑ d ∈ Finset.Icc 1 (L / k), chiFourReal d) -
                (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))| := abs_add_le _ _
        _ ≤ (3 * C₁ + 3 * C₃) * (L : ℝ) ^ (23 / 48 : ℝ) + 5 * (L : ℝ) ^ (23 / 48 : ℝ) :=
            add_le_add hsaw_part hmax_part
        _ = (5 + 3 * C₁ + 3 * C₃) * (L : ℝ) ^ (23 / 48 : ℝ) := by ring
    set Q1 := ∑ d ∈ Finset.Icc 1 D, chiFourReal d * (((U / d : ℕ) : ℝ) - ((L / d : ℕ) : ℝ))
    set Q2 := ∑ k ∈ Finset.Icc 1 K,
      ((∑ d ∈ Finset.Icc 1 (U / k), chiFourReal d) -
        (∑ d ∈ Finset.Icc 1 (max D (L / k)), chiFourReal d))
    set Q3 := (Real.pi / 4) * ((U - L : ℕ) : ℝ)
    have hrearr : Q1 + Q2 - Q3 = (Q1 - Q3) + Q2 := by ring
    rw [hrearr]
    calc |(Q1 - Q3) + Q2| ≤ |Q1 - Q3| + |Q2| := abs_add_le _ _
      _ ≤ 13 * (L : ℝ) ^ (23 / 48 : ℝ) + (5 + 3 * C₁ + 3 * C₃) * (L : ℝ) ^ (23 / 48 : ℝ) :=
          add_le_add hmain_d htail_k
      _ = (18 + 3 * C₁ + 3 * C₃) * (L : ℝ) ^ (23 / 48 : ℝ) := by ring
      _ ≤ C_tot * (L : ℝ) ^ (23 / 48 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma sum_divisors_two_mul_chiFourReal {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ (2 * m).divisors, chiFourReal d = ∑ d ∈ m.divisors, chiFourReal d := by
  have hzero_even : ∀ N : ℕ,
      ∑ d ∈ N.divisors, chiFourReal d = ∑ d ∈ N.divisors.filter Odd, chiFourReal d := by
    intro N
    rw [← Finset.sum_filter_add_sum_filter_not N.divisors Odd]
    have hz : ∑ d ∈ N.divisors.filter (fun d ↦ ¬ Odd d), chiFourReal d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter, Nat.odd_iff] at hd
      unfold chiFourReal
      have h2 : d % 2 = 0 := by omega
      simp [h2]
    rw [hz, add_zero]
  rw [hzero_even (2 * m), hzero_even m]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd_dvd, _⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    have hcop : Nat.Coprime d 2 := by
      rw [Nat.odd_iff] at hodd
      exact Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    exact hcop.dvd_of_dvd_mul_left hd_dvd
  · rintro ⟨⟨hd_dvd, _⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd_dvd 2, by omega⟩, hodd⟩

/-- **T168.4 (Unconditional Short-Interval Sierpiński / Jacobi Annulus & Odd-Norm Asymptotics)**:
Across all `n : ℕ` (`zero GRH!`), `∑_{m ∈ I_n} J(m) = (π / 4) * H + O(p_n^{23/48})` and
`∑_{m ∈ I_n, Odd m} J(m) = (π / 8) * H + O(p_n^{23/48})`. -/
theorem exists_short_interval_jacobi_and_odd_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |(∑ m ∈ counterexampleInterval n, ∑ d ∈ m.divisors, chiFourReal d) -
        (Real.pi / 4) * (andricaSpan n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) ∧
      |(∑ m ∈ (counterexampleInterval n).filter Odd, ∑ d ∈ m.divisors, chiFourReal d) -
        (Real.pi / 8) * (andricaSpan n : ℝ)| ≤
        C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_sum_Ioc_divisor_chiFourReal_sub_pi_div_four_le
  refine ⟨2 * C₀ + 1, by linarith only [hC₀_pos], fun n ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hprpow_ge1 : 1 ≤ (p : ℝ) ^ (23 / 48 : ℝ) := Real.one_le_rpow hp_ge1 (by norm_num)
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hpU : p ≤ U := by omega
  have hH_le : (H : ℝ) ≤ 1 + 2 * Real.sqrt (p : ℝ) := by
    have hfl : (⌊2 * Real.sqrt (p : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
      Nat.floor_le (by positivity)
    have hH_def : H = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hH_def]
    push_cast
    linarith only [hfl]
  have h1_le_sqrt : 1 ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by norm_num) hp_pos.le).mpr (by exact_mod_cast hp1)
  have hspan_p : ((U - p : ℕ) : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
    have hsub : U - p = H := by omega
    rw [hsub]
    linarith only [hH_le, h1_le_sqrt]
  have hpart1 := hC₀ p U hp1 hpU hspan_p
  have hsub_cast : ((U - p : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast (by omega : U - p = H)
  rw [hsub_cast] at hpart1
  have hpart1_C :
      |(∑ m ∈ counterexampleInterval n, ∑ d ∈ m.divisors, chiFourReal d) -
          (Real.pi / 4) * (H : ℝ)| ≤
        (2 * C₀ + 1) * (p : ℝ) ^ (23 / 48 : ℝ) := by
    change |(∑ m ∈ Finset.Ioc p U, ∑ d ∈ m.divisors, chiFourReal d) - (Real.pi / 4) * (H : ℝ)| ≤ _
    refine hpart1.trans ?_
    have hnn : 0 ≤ (p : ℝ) ^ (23 / 48 : ℝ) := by positivity
    nlinarith only [hnn, hC₀_pos]
  have hpart2 :
      |(∑ m ∈ (counterexampleInterval n).filter Odd, ∑ d ∈ m.divisors, chiFourReal d) -
          (Real.pi / 8) * (H : ℝ)| ≤
        (2 * C₀ + 1) * (p : ℝ) ^ (23 / 48 : ℝ) := by
    have hsplit_odd :
        (∑ m ∈ counterexampleInterval n, ∑ d ∈ m.divisors, chiFourReal d) =
          (∑ m ∈ (counterexampleInterval n).filter Odd, ∑ d ∈ m.divisors, chiFourReal d) +
            (∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ Odd m),
              ∑ d ∈ m.divisors, chiFourReal d) :=
      (Finset.sum_filter_add_sum_filter_not (counterexampleInterval n) Odd
        (fun m ↦ ∑ d ∈ m.divisors, chiFourReal d)).symm
    have heven_bij :
        (∑ m ∈ (counterexampleInterval n).filter (fun m ↦ ¬ Odd m),
            ∑ d ∈ m.divisors, chiFourReal d) =
          ∑ m' ∈ Finset.Ioc (p / 2) (U / 2), ∑ d ∈ m'.divisors, chiFourReal d := by
      refine Finset.sum_bij'
        (fun m _ ↦ m / 2)
        (fun m' _ ↦ 2 * m')
        (fun m hm ↦ ?_)
        (fun m' hm' ↦ ?_)
        (fun m hm ↦ ?_)
        (fun m' _ ↦ ?_)
        (fun m hm ↦ ?_)
      · simp only [Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc, Nat.odd_iff] at hm ⊢
        omega
      · simp only [Finset.mem_Ioc, Finset.mem_filter, counterexampleInterval, Nat.odd_iff] at hm' ⊢
        omega
      · simp only [Finset.mem_filter, Nat.odd_iff] at hm
        omega
      · omega
      · simp only [Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc, Nat.odd_iff] at hm
        have hm1 : 1 ≤ m / 2 := by omega
        have hm_eq : m = 2 * (m / 2) := by omega
        conv_lhs => rw [hm_eq]
        exact sum_divisors_two_mul_chiFourReal hm1
    have hp2_pos : 1 ≤ p / 2 := by omega
    have hpU2 : p / 2 ≤ U / 2 := Nat.div_le_div_right hpU
    have hspan_half : ((U / 2 - p / 2 : ℕ) : ℝ) ≤ 3 * Real.sqrt ((p / 2 : ℕ) : ℝ) := by
      have h2sub : 2 * (U / 2 - p / 2) ≤ H + 1 := by omega
      have h2subR : 2 * ((U / 2 - p / 2 : ℕ) : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast h2sub
      have hleft : ((U / 2 - p / 2 : ℕ) : ℝ) ≤ 1 + Real.sqrt (p : ℝ) := by
        linarith only [h2subR, hH_le]
      have hp_le_3half : p ≤ 3 * (p / 2) := by omega
      have hp3_le : (p : ℝ) / 3 ≤ ((p / 2 : ℕ) : ℝ) := by
        have : (p : ℝ) ≤ 3 * ((p / 2 : ℕ) : ℝ) := by exact_mod_cast hp_le_3half
        linarith only [this]
      have hright_lb : 3 * Real.sqrt ((p : ℝ) / 3) ≤ 3 * Real.sqrt ((p / 2 : ℕ) : ℝ) := by
        gcongr
      have h1sqrt_le : 1 + Real.sqrt (p : ℝ) ≤ 3 * Real.sqrt ((p : ℝ) / 3) := by
        have hsq1 : (1 + Real.sqrt (p : ℝ)) ^ 2 = 1 + 2 * Real.sqrt (p : ℝ) + (p : ℝ) := by
          rw [add_sq, Real.sq_sqrt hp_pos.le]; ring
        have hsq2 : (3 * Real.sqrt ((p : ℝ) / 3)) ^ 2 = 3 * (p : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have h2sqrt_le : 2 * Real.sqrt (p : ℝ) ≤ 2 * (p : ℝ) - 1 := by
          have hsq3 : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ (2 * (p : ℝ) - 1) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hp_pos.le]
            have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
            nlinarith only [hp2R]
          have hnn : 0 ≤ 2 * (p : ℝ) - 1 := by
            have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
            linarith only [hp2R]
          exact (pow_le_pow_iff_left₀ (by positivity) hnn (by norm_num)).mp hsq3
        have hsq_le : (1 + Real.sqrt (p : ℝ)) ^ 2 ≤ (3 * Real.sqrt ((p : ℝ) / 3)) ^ 2 := by
          linarith only [hsq1, hsq2, h2sqrt_le]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq_le
      linarith only [hleft, h1sqrt_le, hright_lb]
    have heven_bd := hC₀ (p / 2) (U / 2) hp2_pos hpU2 hspan_half
    have heven_bd' :
        |(∑ m' ∈ Finset.Ioc (p / 2) (U / 2), ∑ d ∈ m'.divisors, chiFourReal d) -
            (Real.pi / 4) * ((U / 2 - p / 2 : ℕ) : ℝ)| ≤
          C₀ * (p : ℝ) ^ (23 / 48 : ℝ) := by
      refine heven_bd.trans ?_
      gcongr
      exact_mod_cast Nat.div_le_self p 2
    have hhalf_diff : |((U / 2 - p / 2 : ℕ) : ℝ) - (H : ℝ) / 2| ≤ 1 / 2 := by
      have h1 : 2 * (U / 2 - p / 2) ≤ H + 1 := by omega
      have h2 : H ≤ 2 * (U / 2 - p / 2) + 1 := by omega
      have h1R : 2 * ((U / 2 - p / 2 : ℕ) : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast h1
      have h2R : (H : ℝ) ≤ 2 * ((U / 2 - p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      exact abs_le.mpr ⟨by linarith only [h1R, h2R], by linarith only [h1R, h2R]⟩
    have hpi_err :
        |(Real.pi / 4) * ((U / 2 - p / 2 : ℕ) : ℝ) - (Real.pi / 8) * (H : ℝ)| ≤
          1 * (p : ℝ) ^ (23 / 48 : ℝ) := by
      have hfac :
          (Real.pi / 4) * ((U / 2 - p / 2 : ℕ) : ℝ) - (Real.pi / 8) * (H : ℝ) =
            (Real.pi / 4) * (((U / 2 - p / 2 : ℕ) : ℝ) - (H : ℝ) / 2) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity [Real.pi_pos])]
      have hpi4 : Real.pi / 4 ≤ 1 := by linarith only [Real.pi_lt_four]
      have hle : (Real.pi / 4) * |((U / 2 - p / 2 : ℕ) : ℝ) - (H : ℝ) / 2| ≤ 1 * (1 / 2) :=
        mul_le_mul hpi4 hhalf_diff (abs_nonneg _) (by positivity)
      linarith only [hle, hprpow_ge1]
    have hodd_eq :
        (∑ m ∈ (counterexampleInterval n).filter Odd, ∑ d ∈ m.divisors, chiFourReal d) -
            (Real.pi / 8) * (H : ℝ) =
          ((∑ m ∈ counterexampleInterval n, ∑ d ∈ m.divisors, chiFourReal d) -
              (Real.pi / 4) * (H : ℝ)) -
            ((∑ m' ∈ Finset.Ioc (p / 2) (U / 2), ∑ d ∈ m'.divisors, chiFourReal d) -
              (Real.pi / 4) * ((U / 2 - p / 2 : ℕ) : ℝ)) -
            ((Real.pi / 4) * ((U / 2 - p / 2 : ℕ) : ℝ) - (Real.pi / 8) * (H : ℝ)) := by
      rw [hsplit_odd, heven_bij]
      ring
    rw [hodd_eq]
    set X1 := (∑ m ∈ counterexampleInterval n, ∑ d ∈ m.divisors, chiFourReal d) -
      (Real.pi / 4) * (H : ℝ)
    set X2 := (∑ m' ∈ Finset.Ioc (p / 2) (U / 2), ∑ d ∈ m'.divisors, chiFourReal d) -
      (Real.pi / 4) * ((U / 2 - p / 2 : ℕ) : ℝ)
    set X3 := (Real.pi / 4) * ((U / 2 - p / 2 : ℕ) : ℝ) - (Real.pi / 8) * (H : ℝ)
    have htri : |X1 - X2 - X3| ≤ |X1| + |X2| + |X3| := by
      calc |X1 - X2 - X3| ≤ |X1 - X2| + |X3| := abs_sub _ _
        _ ≤ (|X1| + |X2|) + |X3| := add_le_add (abs_sub _ _) le_rfl
        _ = |X1| + |X2| + |X3| := by ring
    have hX1 : |X1| ≤ C₀ * (p : ℝ) ^ (23 / 48 : ℝ) := hpart1
    linarith only [htri, hX1, heven_bd', hpi_err]
  exact ⟨hpart1_C, hpart2⟩

end Andrica
