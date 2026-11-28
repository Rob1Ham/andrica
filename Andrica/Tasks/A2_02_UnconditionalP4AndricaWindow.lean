import Andrica.Counterexample
import Andrica.BuchstabAndBrunPureSieve
import Andrica.RosserIwaniecMainTerms

/-!
# Task `A2_02` — Unconditional `P₄` Almost-Prime in Every Sufficiently Large Andrica Window

Isolated Neon proof task (`Andrica/Tasks/A2_02_UnconditionalP4AndricaWindow.lean`).
First unconditional worst-window milestone of Track A2 (zero exceptional set, zero RH/GRH!):
proves that for all sufficiently large `n : ℕ`, the critical Andrica window
`counterexampleInterval n = Finset.Ioc p_n ⌊(√p_n + 1)^2⌋₊` contains an integer `m` with at
most 4 prime factors counted with multiplicity (`m.primeFactorsList.length ≤ 4`, i.e., `P₄`).

### Blueprint (~120 lines)
- Set `H := ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1`, `A := Finset.Ioc X (X + H)`,
  `D := (H : ℝ) / (Real.log (X : ℝ)) ^ 3`, and `z := ⌊(X : ℝ) ^ (2 / 9 : ℝ)⌋₊`.
- For sufficiently large `X`:
  1. `X + H < z ^ 5` (since `5 * (2 / 9) = 10 / 9 > 1`), so by `primeFactorsList_length_le_of_rough_lt_pow`
     (`A2_01b.4`), any `m ∈ A` with `∀ p ∈ z.primesBelow, ¬ p ∣ m` has `m.primeFactorsList.length ≤ 4`.
  2. `s := Real.log D / Real.log (z : ℝ) → (1 / 2) / (2 / 9) = 9 / 4`. By continuity of `riPhiLower`
     (`A2_01e1.2`) and `1 / 3 ≤ riPhiLower (9 / 4)` (`A2_01e1.1`), `riPhiLower s ≥ 3 / 10` eventually.
  3. Apply `ri_siftedCount_bounds` (`A2_01d.2`) at `(A, D, z)`:
     `((A.filter (∀ p < z, ¬ p ∣ ·)).card : ℝ) ≥ H * riMainLower D z - ∑ d ∈ riLowerSet D z, 1`.
  4. Since `(riLowerSet D z).card ≤ ⌊D⌋₊ ≤ D = H / (log X)^3` and `riMainLower D z ≥ mertensProd z * (3/10 - 1/10)`
     (`A2_01e2.2` at `ε = 1/10`), while `mertensProd z ≥ c / log X` (`A2_01a.3`, `e^{-γ} > 0`),
     we get `H * riMainLower D z > D`, hence `((A.filter ...).card : ℝ) > 0`!
  5. Pull back from `X = nthPrime n` using `counterexampleUpper_eq` and `nthPrime n ≥ n` (`Nat.add_two_le_nth_prime`).

Do NOT edit any other file. Keep every `theorem` signature byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Finset Filter

private lemma card_Ioc_filter_dvd (X H d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc X (X + H)).filter (d ∣ ·)).card = (X + H) / d - X / d := by
  have heq :
      (Finset.Ioc X (X + H)).filter (d ∣ ·) =
        (Finset.Ioc (X / d) ((X + H) / d)).image (d * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · exact (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
      · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact (Nat.div_lt_iff_lt_mul hd).mp hk1 |>.trans_le (by rw [mul_comm])
      · exact (Nat.le_div_iff_mul_le hd).mp hk2 |>.trans' (by rw [mul_comm])
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ioc]

private lemma abs_card_Ioc_filter_dvd_sub (X H d : ℕ) (hd : 0 < d) :
    |(((Finset.Ioc X (X + H)).filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)| ≤ 1 := by
  rw [card_Ioc_filter_dvd X H d hd]
  have hdiv_le : X / d ≤ (X + H) / d := Nat.div_le_div_right (Nat.le_add_right X H)
  rw [Nat.cast_sub hdiv_le]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbound : ∀ a : ℕ, (a : ℝ) / (d : ℝ) - 1 < ((a / d : ℕ) : ℝ) ∧
      ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
    intro a
    have h1r : (d : ℝ) * ((a / d : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.mul_div_le a d
    have h2n : a < d * (a / d) + d := by rw [mul_comm]; exact Nat.lt_div_mul_add hd
    have h2r : (a : ℝ) < (d : ℝ) * ((a / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast h2n
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
    · rw [le_div_iff₀ hd_pos]; linarith
  obtain ⟨hXH_lo, hXH_hi⟩ := hbound (X + H)
  obtain ⟨hX_lo, hX_hi⟩ := hbound X
  have hcast : ((X + H : ℕ) : ℝ) / (d : ℝ) = (X : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) := by
    push_cast; ring
  rw [hcast] at hXH_lo hXH_hi
  rw [abs_le]
  constructor <;> linarith

private lemma ri_sifted_card_lower_bound (X H : ℕ) {D : ℝ} (hD : 1 ≤ D) {z : ℕ}
    (hzD : (z : ℝ) ≤ D) :
    (H : ℝ) * riMainLower D z - D ≤
      (((Finset.Ioc X (X + H)).filter (fun m ↦ ∀ p ∈ z.primesBelow, ¬ p ∣ m)).card : ℝ) := by
  classical
  set A := Finset.Ioc X (X + H)
  have hA : ∀ m ∈ A, 0 < m := fun m hm ↦ lt_of_le_of_lt (Nat.zero_le X) (Finset.mem_Ioc.mp hm).1
  have hsift := (ri_siftedCount_bounds A hA hD hzD).1
  have hterm :
      ∀ d ∈ riLowerSet D z,
        (ArithmeticFunction.moebius d : ℝ) * ((H : ℝ) / (d : ℝ)) - 1 ≤
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have herr := abs_card_Ioc_filter_dvd_sub X H d (by omega)
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hprod :
        |(ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) * ((H : ℝ) / (d : ℝ))| ≤ 1 := by
      have hfac :
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * ((H : ℝ) / (d : ℝ)) =
            (ArithmeticFunction.moebius d : ℝ) *
              (((A.filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)) := by ring
      rw [hfac, abs_mul]
      calc |(ArithmeticFunction.moebius d : ℝ)| *
              |((A.filter (d ∣ ·)).card : ℝ) - (H : ℝ) / (d : ℝ)|
          ≤ 1 * 1 := mul_le_mul hmu herr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact (abs_le.mp hprod).1 |> fun h ↦ by linarith
  have hsum :
      (H : ℝ) * riMainLower D z - ((riLowerSet D z).card : ℝ) ≤
        ∑ d ∈ riLowerSet D z,
          (ArithmeticFunction.moebius d : ℝ) * ((A.filter (d ∣ ·)).card : ℝ) := by
    have h1 :
        ∑ d ∈ riLowerSet D z,
            ((ArithmeticFunction.moebius d : ℝ) * ((H : ℝ) / (d : ℝ)) - 1) =
          (H : ℝ) * riMainLower D z - ((riLowerSet D z).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      unfold riMainLower
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [← h1]
    exact Finset.sum_le_sum hterm
  have hcard_le : ((riLowerSet D z).card : ℝ) ≤ D := by
    have hsub : riLowerSet D z ⊆ Finset.Icc 1 ⌊D⌋₊ := Finset.filter_subset _ _
    have hc : (riLowerSet D z).card ≤ ⌊D⌋₊ := by
      calc (riLowerSet D z).card ≤ (Finset.Icc 1 ⌊D⌋₊).card := Finset.card_le_card hsub
        _ = ⌊D⌋₊ := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by linarith))
  linarith

private lemma tendsto_log_div_log_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (nhds 0) := by
  have h : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.congr (fun y ↦ by simp)
  exact h.comp Real.tendsto_log_atTop

/-- **A2_02.1 (Unconditional `P₄` in Every Sufficiently Large Square-Root Interval `(X, X + ⌊2√X⌋₊ + 1]`)**:
For all sufficiently large `X : ℕ`, there exists `m ∈ Finset.Ioc X (X + ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1)`
with `m.primeFactorsList.length ≤ 4`. -/
theorem eventually_exists_P4_in_sqrt_interval :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∃ m ∈ Finset.Ioc X (X + ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1),
        m.primeFactorsList.length ≤ 4 := by
  let H : ℕ → ℕ := fun X ↦ ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1
  let D : ℕ → ℝ := fun X ↦ (H X : ℝ) / (Real.log (X : ℝ)) ^ 3
  let z : ℕ → ℕ := fun X ↦ ⌊(X : ℝ) ^ (2 / 9 : ℝ)⌋₊
  let s : ℕ → ℝ := fun X ↦ Real.log (D X) / Real.log (z X : ℝ)
  have hX_real : Tendsto (fun X : ℕ ↦ (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogX : Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hX_real
  have hXrpow : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (2 / 9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 9)).comp hX_real
  have hz_top : Tendsto z atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hXrpow b).exists_forall_of_atTop
    exact ⟨N, fun X hX ↦ Nat.le_floor (hN X hX)⟩
  have hev_alg : ∀ᶠ X : ℕ in atTop,
      65 ^ 9 ≤ X ∧ 4 ≤ z X ∧ z X ≤ X ∧ X + H X < (z X) ^ 5 ∧
        (1 / 2 : ℝ) * (X : ℝ) ^ (2 / 9 : ℝ) ≤ (z X : ℝ) ∧
        (z X : ℝ) ≤ (X : ℝ) ^ (2 / 9 : ℝ) ∧
        2 * Real.sqrt (X : ℝ) ≤ (H X : ℝ) ∧ (H X : ℝ) ≤ 3 * Real.sqrt (X : ℝ) := by
    refine (eventually_ge_atTop (65 ^ 9)).mono fun X hX ↦ ?_
    have hXr : (65 : ℝ) ^ (9 : ℝ) ≤ (X : ℝ) := by
      have h1 : (65 : ℝ) ^ (9 : ℝ) = ((65 ^ 9 : ℕ) : ℝ) := by norm_num
      rw [h1]
      exact_mod_cast hX
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
      have : (65 : ℝ) ^ (9 : ℝ) = 65 ^ 9 := by norm_num
      linarith
    have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
    have hrpow_ge : (4225 : ℝ) ≤ (X : ℝ) ^ (2 / 9 : ℝ) := by
      have h65 : (4225 : ℝ) = ((65 : ℝ) ^ (9 : ℝ)) ^ (2 / 9 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [h65]
      exact Real.rpow_le_rpow (by positivity) hXr (by norm_num)
    have hz_ge : 4 ≤ z X := Nat.le_floor (by linarith)
    have hz_le_r : (z X : ℝ) ≤ (X : ℝ) ^ (2 / 9 : ℝ) := Nat.floor_le (by positivity)
    have hz_le_X : z X ≤ X := by
      exact_mod_cast hz_le_r.trans (Real.rpow_le_self_of_one_le hX1 (by norm_num))
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.one_le_sqrt]; exact hX1
    have hsqrt_le : 2 * Real.sqrt (X : ℝ) + 1 ≤ (X : ℝ) := by
      have hsq : (2 * Real.sqrt (X : ℝ)) ^ 2 ≤ ((X : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hXpos.le]; nlinarith
      have h1 : 2 * Real.sqrt (X : ℝ) ≤ (X : ℝ) - 1 := by nlinarith [Real.sqrt_nonneg (X : ℝ)]
      linarith
    have hH_cast : (H X : ℝ) = (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) + 1 := by
      push_cast [H]; ring
    have hH_lo : 2 * Real.sqrt (X : ℝ) ≤ (H X : ℝ) := by
      have hlt := Nat.lt_floor_add_one (2 * Real.sqrt (X : ℝ))
      linarith
    have hH_le_2sqrt1 : (H X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) + 1 := by
      have hfl : (⌊2 * Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ 2 * Real.sqrt (X : ℝ) :=
        Nat.floor_le (by positivity)
      linarith
    have hH_hi : (H X : ℝ) ≤ 3 * Real.sqrt (X : ℝ) := by linarith
    have hH_le : H X ≤ X := by exact_mod_cast (by linarith : (H X : ℝ) ≤ (X : ℝ))
    have hz_half : (1 / 2 : ℝ) * (X : ℝ) ^ (2 / 9 : ℝ) ≤ (z X : ℝ) := by
      have hlt : (X : ℝ) ^ (2 / 9 : ℝ) - 1 < (z X : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have h19 : (65 : ℝ) ≤ (X : ℝ) ^ (1 / 9 : ℝ) := by
      have h65 : (65 : ℝ) = ((65 : ℝ) ^ (9 : ℝ)) ^ (1 / 9 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [h65]
      exact Real.rpow_le_rpow (by positivity) hXr (by norm_num)
    have hpow5 : ((X + H X : ℕ) : ℝ) < ((z X ^ 5 : ℕ) : ℝ) := by
      have hpow_r : (1 / 32 : ℝ) * ((X : ℝ) ^ (2 / 9 : ℝ)) ^ 5 ≤ (z X : ℝ) ^ 5 := by
        calc (1 / 32 : ℝ) * ((X : ℝ) ^ (2 / 9 : ℝ)) ^ 5
            = ((1 / 2 : ℝ) * (X : ℝ) ^ (2 / 9 : ℝ)) ^ 5 := by ring
          _ ≤ (z X : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hz_half 5
      have hpow_eq : ((X : ℝ) ^ (2 / 9 : ℝ)) ^ 5 = (X : ℝ) * (X : ℝ) ^ (1 / 9 : ℝ) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (2 / 9 : ℝ)) 5, ← Real.rpow_mul hXpos.le]
        have hsum : (2 / 9 : ℝ) * (5 : ℕ) = 1 + 1 / 9 := by norm_num
        rw [hsum, Real.rpow_add hXpos, Real.rpow_one]
      have hpow_r2 : (1 / 32 : ℝ) * ((X : ℝ) * (X : ℝ) ^ (1 / 9 : ℝ)) ≤ (z X : ℝ) ^ 5 := by
        rw [← hpow_eq]; exact hpow_r
      have hXH_le : ((X + H X : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
        push_cast; exact_mod_cast (show X + H X ≤ 2 * X by omega)
      push_cast
      nlinarith
    exact ⟨hX, hz_ge, hz_le_X, by exact_mod_cast hpow5, hz_half, hz_le_r, hH_lo, hH_hi⟩
  have hev_log_pow : ∀ᶠ X : ℕ in atTop,
      (1 : ℝ) < Real.log (X : ℝ) ∧ (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) ^ (1 / 18 : ℝ) := by
    have h1 : ∀ᶠ X : ℕ in atTop, (1 : ℝ) < Real.log (X : ℝ) := hlogX (Ioi_mem_atTop 1)
    have h2 : ∀ᶠ X : ℕ in atTop,
        Real.log (X : ℝ) / (X : ℝ) ^ (1 / 54 : ℝ) < 1 := by
      have ho := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 54)).tendsto_div_nhds_zero).comp hX_real
      exact ho.eventually (Iio_mem_nhds one_pos)
    filter_upwards [h1, h2, hev_alg] with X hlog1 hdiv halg
    have hXpos : (0 : ℝ) < (X : ℝ) := by
      have : (65 ^ 9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast halg.1
      linarith
    have hrpow_pos : (0 : ℝ) < (X : ℝ) ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos hXpos _
    have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 / 54 : ℝ) := (div_lt_one hrpow_pos).mp hdiv |>.le
    have hcube : (Real.log (X : ℝ)) ^ 3 ≤ ((X : ℝ) ^ (1 / 54 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hlog_le 3
    have hpow3 : ((X : ℝ) ^ (1 / 54 : ℝ)) ^ 3 = (X : ℝ) ^ (1 / 18 : ℝ) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 54 : ℝ)) 3, ← Real.rpow_mul hXpos.le]
      norm_num
    exact ⟨hlog1, hcube.trans_eq hpow3⟩
  have hev_z2_le_D : ∀ᶠ X : ℕ in atTop,
      (z X : ℝ) ^ 2 ≤ D X ∧ (z X : ℝ) ≤ D X ∧ 1 ≤ D X := by
    filter_upwards [hev_alg, hev_log_pow] with X halg hlp
    have hXpos : (0 : ℝ) < (X : ℝ) := by
      have : (65 ^ 9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast halg.1
      linarith
    have hz_ge4 : (4 : ℝ) ≤ (z X : ℝ) := by exact_mod_cast halg.2.1
    have hz2_le : (z X : ℝ) ^ 2 ≤ (X : ℝ) ^ (4 / 9 : ℝ) := by
      calc (z X : ℝ) ^ 2 ≤ ((X : ℝ) ^ (2 / 9 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) halg.2.2.2.2.2.1 2
        _ = (X : ℝ) ^ (4 / 9 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (2 / 9 : ℝ)) 2, ← Real.rpow_mul hXpos.le]; norm_num
    have hlog3_pos : 0 < (Real.log (X : ℝ)) ^ 3 := pow_pos (by linarith [hlp.1]) 3
    have hmul_le : (z X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 ≤ (H X : ℝ) := by
      calc (z X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3
          ≤ (X : ℝ) ^ (4 / 9 : ℝ) * (X : ℝ) ^ (1 / 18 : ℝ) :=
            mul_le_mul hz2_le hlp.2 (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
        _ = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow (X : ℝ)).symm
        _ ≤ 2 * Real.sqrt (X : ℝ) := by linarith [Real.sqrt_nonneg (X : ℝ)]
        _ ≤ (H X : ℝ) := halg.2.2.2.2.2.2.1
    have hz2_D : (z X : ℝ) ^ 2 ≤ D X := (le_div_iff₀ hlog3_pos).mpr hmul_le
    have hz_D : (z X : ℝ) ≤ D X := by nlinarith
    exact ⟨hz2_D, hz_D, by linarith⟩
  have hs_tendsto : Tendsto s atTop (nhds (9 / 4 : ℝ)) := by
    have hD_num : Tendsto (fun X : ℕ ↦ Real.log (D X) / Real.log (X : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
      have hlo : Tendsto (fun X : ℕ ↦ 1 / 2 + Real.log 2 / Real.log (X : ℝ) -
          3 * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))) atTop (nhds (1 / 2 : ℝ)) := by
        simpa using (((tendsto_const_nhds.div_atTop hlogX).const_add (1 / 2 : ℝ)).sub
          ((tendsto_log_div_log_self_atTop.comp hX_real).const_mul 3))
      have hhi : Tendsto (fun X : ℕ ↦ 1 / 2 + Real.log 3 / Real.log (X : ℝ) -
          3 * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))) atTop (nhds (1 / 2 : ℝ)) := by
        simpa using (((tendsto_const_nhds.div_atTop hlogX).const_add (1 / 2 : ℝ)).sub
          ((tendsto_log_div_log_self_atTop.comp hX_real).const_mul 3))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hev_alg, hev_log_pow] with X halg hlp
        have hXpos : (0 : ℝ) < (X : ℝ) := by
          have : (65 ^ 9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast halg.1
          linarith
        have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [hlp.1]
        have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
        have hH_pos : (0 : ℝ) < (H X : ℝ) := by linarith [halg.2.2.2.2.2.2.1]
        have hlogD : Real.log (D X) = Real.log (H X : ℝ) - 3 * Real.log (Real.log (X : ℝ)) := by
          dsimp [D]
          rw [Real.log_div hH_pos.ne' (pow_ne_zero 3 hlog_pos.ne'), Real.log_pow]
          ring
        have hlogH : Real.log (2 * Real.sqrt (X : ℝ)) ≤ Real.log (H X : ℝ) :=
          Real.log_le_log (by positivity) halg.2.2.2.2.2.2.1
        have hlog2sqrt : Real.log (2 * Real.sqrt (X : ℝ)) =
            Real.log 2 + (1 / 2 : ℝ) * Real.log (X : ℝ) := by
          rw [Real.log_mul (by norm_num) hsqrt_pos.ne', Real.sqrt_eq_rpow,
            Real.log_rpow hXpos]
        rw [hlogD]
        have hdiv_le : (Real.log 2 + (1 / 2 : ℝ) * Real.log (X : ℝ) -
            3 * Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) ≤
            (Real.log (H X : ℝ) - 3 * Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) := by
          gcongr
          linarith
        have heq : (Real.log 2 + (1 / 2 : ℝ) * Real.log (X : ℝ) -
            3 * Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) =
            1 / 2 + Real.log 2 / Real.log (X : ℝ) -
              3 * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) := by
          field_simp [hlog_pos.ne']; ring
        linarith
      · filter_upwards [hev_alg, hev_log_pow] with X halg hlp
        have hXpos : (0 : ℝ) < (X : ℝ) := by
          have : (65 ^ 9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast halg.1
          linarith
        have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [hlp.1]
        have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
        have hH_pos : (0 : ℝ) < (H X : ℝ) := by linarith [halg.2.2.2.2.2.2.1]
        have hlogD : Real.log (D X) = Real.log (H X : ℝ) - 3 * Real.log (Real.log (X : ℝ)) := by
          dsimp [D]
          rw [Real.log_div hH_pos.ne' (pow_ne_zero 3 hlog_pos.ne'), Real.log_pow]
          ring
        have hlogH : Real.log (H X : ℝ) ≤ Real.log (3 * Real.sqrt (X : ℝ)) :=
          Real.log_le_log hH_pos halg.2.2.2.2.2.2.2
        have hlog3sqrt : Real.log (3 * Real.sqrt (X : ℝ)) =
            Real.log 3 + (1 / 2 : ℝ) * Real.log (X : ℝ) := by
          rw [Real.log_mul (by norm_num) hsqrt_pos.ne', Real.sqrt_eq_rpow,
            Real.log_rpow hXpos]
        rw [hlogD]
        have hdiv_le : (Real.log (H X : ℝ) - 3 * Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) ≤
            (Real.log 3 + (1 / 2 : ℝ) * Real.log (X : ℝ) -
              3 * Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) := by
          gcongr
          linarith
        have heq : (Real.log 3 + (1 / 2 : ℝ) * Real.log (X : ℝ) -
            3 * Real.log (Real.log (X : ℝ))) / Real.log (X : ℝ) =
            1 / 2 + Real.log 3 / Real.log (X : ℝ) -
              3 * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) := by
          field_simp [hlog_pos.ne']; ring
        linarith
    have hz_den : Tendsto (fun X : ℕ ↦ Real.log (z X : ℝ) / Real.log (X : ℝ)) atTop (nhds (2 / 9 : ℝ)) := by
      have hlo : Tendsto (fun X : ℕ ↦ 2 / 9 + Real.log (1 / 2 : ℝ) / Real.log (X : ℝ))
          atTop (nhds (2 / 9 : ℝ)) := by
        simpa using (tendsto_const_nhds.div_atTop hlogX).const_add (2 / 9 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hev_alg, hev_log_pow] with X halg hlp
        have hXpos : (0 : ℝ) < (X : ℝ) := by
          have : (65 ^ 9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast halg.1
          linarith
        have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [hlp.1]
        have hrpow_pos : 0 < (X : ℝ) ^ (2 / 9 : ℝ) := Real.rpow_pos_of_pos hXpos _
        have hlogz : Real.log ((1 / 2 : ℝ) * (X : ℝ) ^ (2 / 9 : ℝ)) ≤ Real.log (z X : ℝ) :=
          Real.log_le_log (by positivity) halg.2.2.2.2.1
        rw [Real.log_mul (by norm_num) hrpow_pos.ne', Real.log_rpow hXpos] at hlogz
        have hdiv : (Real.log (1 / 2 : ℝ) + (2 / 9 : ℝ) * Real.log (X : ℝ)) / Real.log (X : ℝ) ≤
            Real.log (z X : ℝ) / Real.log (X : ℝ) := by gcongr
        have heq : (Real.log (1 / 2 : ℝ) + (2 / 9 : ℝ) * Real.log (X : ℝ)) / Real.log (X : ℝ) =
            2 / 9 + Real.log (1 / 2 : ℝ) / Real.log (X : ℝ) := by
          field_simp [hlog_pos.ne']; ring
        linarith
      · filter_upwards [hev_alg, hev_log_pow] with X halg hlp
        have hXpos : (0 : ℝ) < (X : ℝ) := by
          have : (65 ^ 9 : ℝ) ≤ (X : ℝ) := by exact_mod_cast halg.1
          linarith
        have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [hlp.1]
        have hz_pos : (0 : ℝ) < (z X : ℝ) := by
          have : (4 : ℝ) ≤ (z X : ℝ) := by exact_mod_cast halg.2.1
          linarith
        have hlogz : Real.log (z X : ℝ) ≤ Real.log ((X : ℝ) ^ (2 / 9 : ℝ)) :=
          Real.log_le_log hz_pos halg.2.2.2.2.2.1
        rw [Real.log_rpow hXpos] at hlogz
        rw [div_le_iff₀ hlog_pos]
        exact hlogz
    have hs_eq : (fun X : ℕ ↦ (Real.log (D X) / Real.log (X : ℝ)) /
        (Real.log (z X : ℝ) / Real.log (X : ℝ))) =ᶠ[atTop] s := by
      filter_upwards [hev_log_pow] with X hlp
      have hlog_ne : Real.log (X : ℝ) ≠ 0 := by linarith [hlp.1]
      dsimp [s]
      field_simp [hlog_ne]
    have hdiv := hD_num.div hz_den (by norm_num : (2 / 9 : ℝ) ≠ 0)
    have hval : (1 / 2 : ℝ) / (2 / 9 : ℝ) = 9 / 4 := by norm_num
    rw [hval] at hdiv
    exact hdiv.congr' hs_eq
  have hev_phi : ∀ᶠ X : ℕ in atTop, (3 / 10 : ℝ) ≤ riPhiLower (s X) := by
    have hcont : ContinuousAt riPhiLower (9 / 4 : ℝ) :=
      riPhi_continuous_mono_and_range.2.2.2.1.continuousAt (Ici_mem_nhds (by norm_num))
    have hlim := hcont.tendsto.comp hs_tendsto
    have hlt : (3 / 10 : ℝ) < riPhiLower (9 / 4 : ℝ) := by
      linarith [riM_and_riDeltaL_bounds.2.2.2.2.2]
    exact (hlim.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le
  obtain ⟨Z₀, _, hri⟩ := riMain_asymptotic_barrier_bounds (by norm_num : (0 : ℝ) < 1 / 10)
  have hev_z0 : ∀ᶠ X : ℕ in atTop, Z₀ ≤ z X := hz_top (Ici_mem_atTop Z₀)
  let L := Real.exp (-Real.eulerMascheroniConstant)
  have hL_pos : 0 < L := Real.exp_pos _
  have hev_mertens : ∀ᶠ X : ℕ in atTop,
      L / 2 ≤ Real.log (z X : ℝ) * mertensProd (z X) := by
    have hM : Tendsto (fun X : ℕ ↦ Real.log (z X : ℝ) * mertensProd (z X)) atTop (nhds L) :=
      tendsto_log_mul_prod_one_sub_inv_prime.comp hz_top
    exact (hM.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))).mono fun _ h ↦ h.le
  have hev_log_sq : ∀ᶠ X : ℕ in atTop, 1 < (L / 10) * (Real.log (X : ℝ)) ^ 2 := by
    have hsq : Tendsto (fun X : ℕ ↦ (L / 10) * (Real.log (X : ℝ)) ^ 2) atTop atTop :=
      (Tendsto.const_mul_atTop (by positivity : 0 < L / 10)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlogX))
    exact hsq (Ioi_mem_atTop (1 : ℝ))
  filter_upwards [hev_alg, hev_log_pow, hev_z2_le_D, hev_phi, hev_z0, hev_mertens, hev_log_sq]
    with X halg hlp hz2D hphi hz0 hmert hlogsq
  have hri_low : mertensProd (z X) * (riPhiLower (s X) - 1 / 10) ≤ riMainLower (D X) (z X) :=
    (hri (z X) hz0 (D X)).2 hz2D.1
  have hmain_ge : (1 / 5 : ℝ) * mertensProd (z X) ≤ riMainLower (D X) (z X) := by
    have hmpos : 0 < mertensProd (z X) := (mertensProd_pos_buchstab_and_ri_sandwich.1 (z X))
    have h1 : (1 / 5 : ℝ) * mertensProd (z X) = mertensProd (z X) * (3 / 10 - 1 / 10) := by ring
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hmpos.le) hri_low
  have hz_pos : (0 : ℝ) < (z X : ℝ) := by
    have : (4 : ℝ) ≤ (z X : ℝ) := by exact_mod_cast halg.2.1
    linarith
  have hlogz_le : Real.log (z X : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hz_pos (by exact_mod_cast halg.2.2.1)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [hlp.1]
  have hmert_ge : L / (2 * Real.log (X : ℝ)) ≤ mertensProd (z X) := by
    have h1 : L / 2 ≤ Real.log (X : ℝ) * mertensProd (z X) := by
      have hmpos : 0 < mertensProd (z X) := (mertensProd_pos_buchstab_and_ri_sandwich.1 (z X))
      exact hmert.trans (mul_le_mul_of_nonneg_right hlogz_le hmpos.le)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hmain_gt : 1 / (Real.log (X : ℝ)) ^ 3 < riMainLower (D X) (z X) := by
    have h1 : 1 / (Real.log (X : ℝ)) ^ 3 < (1 / 5 : ℝ) * (L / (2 * Real.log (X : ℝ))) := by
      have hlog3_pos : 0 < (Real.log (X : ℝ)) ^ 3 := pow_pos hlog_pos 3
      rw [div_lt_iff₀ hlog3_pos]
      have heq : (1 / 5 : ℝ) * (L / (2 * Real.log (X : ℝ))) * (Real.log (X : ℝ)) ^ 3 =
          (L / 10) * (Real.log (X : ℝ)) ^ 2 := by
        field_simp [hlog_pos.ne']
        ring
      linarith
    exact h1.trans_le (le_trans (mul_le_mul_of_nonneg_left hmert_ge (by norm_num)) hmain_ge)
  have hH_pos : (0 : ℝ) < (H X : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hHD_gt : D X < (H X : ℝ) * riMainLower (D X) (z X) := by
    calc D X = (H X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 3) := by dsimp [D]; ring
      _ < (H X : ℝ) * riMainLower (D X) (z X) := mul_lt_mul_of_pos_left hmain_gt hH_pos
  have hsift := ri_sifted_card_lower_bound X (H X) hz2D.2.2 hz2D.2.1
  have hcard_pos :
      0 < ((Finset.Ioc X (X + H X)).filter (fun m ↦ ∀ p ∈ (z X).primesBelow, ¬ p ∣ m)).card := by
    have hreal :
        (0 : ℝ) <
          (((Finset.Ioc X (X + H X)).filter
            (fun m ↦ ∀ p ∈ (z X).primesBelow, ¬ p ∣ m)).card : ℝ) := by
      linarith
    exact Nat.cast_pos.mp hreal
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter] at hm
  have hm_ioc := Finset.mem_Ioc.mp hm.1
  refine ⟨m, ?_, ?_⟩
  · have hadd : X + ⌊2 * Real.sqrt (X : ℝ)⌋₊ + 1 = X + H X := by dsimp [H]; omega
    rw [hadd]
    exact hm.1
  · exact primeFactorsList_length_le_of_rough_lt_pow
      (by omega) hm.2 (lt_of_le_of_lt hm_ioc.2 halg.2.2.2.1)

/-- **A2_02.2 (Unconditional `P₄` in Every Sufficiently Large Andrica Window)**:
For all sufficiently large `n : ℕ`, the Andrica window `counterexampleInterval n` contains an
almost-prime `P₄` (`m.primeFactorsList.length ≤ 4`) — unconditional, zero exceptional set. -/
theorem eventually_exists_P4_in_counterexampleInterval :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ m ∈ counterexampleInterval n, m.primeFactorsList.length ≤ 4 := by
  have hev := eventually_exists_P4_in_sqrt_interval
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun n hn ↦ ?_⟩
  have hp_ge : X₀ ≤ nthPrime n :=
    le_trans hn (Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n))
  obtain ⟨m, hm_mem, hm_p4⟩ := hX₀ (nthPrime n) hp_ge
  refine ⟨m, ?_, hm_p4⟩
  rw [counterexampleInterval, counterexampleUpper_eq]
  have hadd : nthPrime n + 1 + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ =
      nthPrime n + ⌊2 * Real.sqrt (nthPrime n : ℝ)⌋₊ + 1 := by omega
  rw [hadd]
  exact hm_mem

end Andrica
