import Andrica.SquarefreeShortInterval
import Andrica.KummerCarryIsolation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues

/-!
# Task `T84` — Unconditional `(6 / π^2) * H + O(p_n^{1/3})` Short-Interval Squarefree Asymptotic

Isolated Neon proof task (`Andrica/Tasks/T84_SquarefreeSixPiSqAsymptotic.lean`).
Read `Andrica/SquarefreeShortInterval.lean` (`card_mul_sq_mem_counterexampleInterval_le_one`),
`Andrica/KummerCarryIsolation.lean` (`kummer_rpow_bound` pattern), and `research/mathlib_kb/04_discovered_patterns.md`
(`LSeries_one_mul_Lseries_moebius`, `riemannZeta_two`, `hasSum_zeta_two`, `ArithmeticFunction.moebius_sq`) first!

Upgrades `T76.3` (`> H / 2` above `10^7`) to the **exact unconditional `(6 / π^2) * H + O(p_n^{1/3})`
power-saving asymptotic across ALL primes `p_n ≥ 7`** (`0 / 664,576` violations across `7 ≤ p_n ≤ 10^7`):
1. `tsum_moebius_div_sq_eq_six_div_pi_sq`:
   `(∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2`
   (from `LSeries_one_mul_Lseries_moebius` at `s = 2` + `LSeries_one_eq_riemannZeta` + `riemannZeta_two`!).
2. `abs_card_squarefree_sub_six_div_pi_sq_le_eight_rpow`:
   For **every `n : ℕ` with `7 ≤ nthPrime n`**,
   `|(((counterexampleInterval n).filter Squarefree).card : ℝ) - (6 / Real.pi ^ 2) * (andricaSpan n : ℝ)| ≤
     8 * (nthPrime n : ℝ) ^ ((1 : ℝ) / 3)`!

Hint for `T84.2`:
- Every `m ≥ 1` has `∑ d ∈ m.divisors.filter IsSquare, μ(Nat.sqrt d) = if Squarefree m then 1 else 0`,
  or equivalently `∑ d ∈ Finset.Icc 1 (s + 1), (if d ^ 2 ∣ m then (μ d : ℝ) else 0) = if Squarefree m then 1 else 0`
  for `m ∈ counterexampleInterval n` (since `m < (s + 2) ^ 2`!).
- Split `d` at `B` where `B ^ 3 ≤ 2 * p_n < (B + 1) ^ 3` (`exists_cube_bracket (2 * p_n)`):
  * For `1 ≤ d ≤ B`: `|(U_n / d^2 - p_n / d^2 : ℝ) - H / d^2| ≤ 1`, contributing error `≤ B`.
  * Tail of `H * ∑_{d > B} μ(d) / d^2`: bounded by `H * ∑'_{d > B} 1 / d^2 ≤ H / B`.
  * Tail of `∑_{B < d ≤ s+1} |μ(d)| * (U_n / d^2 - p_n / d^2)`: bounded by the number of pairs `(k, d)` with
    `d > B`, `k * d^2 ∈ I_n`, which is at most `1` (for `k = 1`, unique square `(s+1)^2`!) plus `U_n / (B + 1)^2`
    (since for each `2 ≤ k ≤ U_n / (B + 1)^2`, `card_mul_sq_mem_counterexampleInterval_le_one` gives `≤ 1` hit!).
  * Bound `B + H / B + U_n / (B + 1)^2 + 1 ≤ 8 * p_n ^ (1 / 3)` cleanly via `pow_le_pow_iff_left₀` (cubing /
    sixth-powering on `ℝ`, since `7 ≤ p_n ⟹ 2 ≤ B`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma summable_moebius_div_sq :
    Summable (fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded hasSum_zeta_two.summable fun d ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_sq]
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hsq : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  exact div_le_div_of_nonneg_right hmu hsq

/-- **T84.1 (Exact Real Dirichlet Series Value `∑_{d=1}^∞ μ(d) / d^2 = 6 / π^2`)**:
The real series `∑' d : ℕ, (μ d : ℝ) / d ^ 2` equals `6 / π ^ 2`. -/
theorem tsum_moebius_div_sq_eq_six_div_pi_sq :
    (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have h2re : 1 < (2 : ℂ).re := by norm_num
  have hmul : LSeries 1 2 * LSeries (fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℂ)) 2 = 1 :=
    LSeries_one_mul_Lseries_moebius h2re
  have hzeta : LSeries 1 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    rw [LSeries_one_eq_riemannZeta h2re, riemannZeta_two]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi_ne : ((Real.pi : ℂ) ^ 2 / 6) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hpi) (by norm_num)
  have hLmu : LSeries (fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℂ)) 2 =
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    have h : ((Real.pi : ℂ) ^ 2 / 6) *
        LSeries (fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℂ)) 2 = 1 := by
      simpa [hzeta] using hmul
    have hdiv : LSeries (fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℂ)) 2 =
        1 / ((Real.pi : ℂ) ^ 2 / 6) := by
      rw [eq_div_iff hpi_ne, mul_comm]
      exact h
    rw [hdiv]
    push_cast
    ring
  have hterm : LSeries (fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℂ)) 2 =
      ((∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    refine tsum_congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hd]
      have hcp : (d : ℂ) ^ (2 : ℂ) = ((d : ℝ) ^ 2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast
        rfl
      rw [hcp]
      push_cast
      rfl
  exact Complex.ofReal_injective (hterm.symm.trans hLmu)

private lemma exists_cube_bracket_local (m : ℕ) : ∃ B : ℕ, B ^ 3 ≤ m ∧ m < (B + 1) ^ 3 := by
  have hex : ∃ b : ℕ, m < (b + 1) ^ 3 := by
    refine ⟨m, ?_⟩
    have hm1 : m < m + 1 := Nat.lt_succ_self m
    have hm2 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by omega) (m + 1)
    omega
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · simp [h0]
  · have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    have hsub : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [hsub] at hmin
    exact Nat.le_of_not_lt hmin

private lemma card_filter_dvd_counterexampleInterval_local {n d : ℕ} (hd : 0 < d) :
    ((counterexampleInterval n).filter (fun m ↦ d ∣ m)).card =
      counterexampleUpper n / d - nthPrime n / d := by
  symm
  rw [← Nat.card_Ioc (nthPrime n / d) (counterexampleUpper n / d)]
  refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    have hpm : nthPrime n < d * k := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp hk.1
    have hmU : d * k ≤ counterexampleUpper n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hk.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, dvd_mul_right d k⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.mul_left_cancel hd heq
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
    rw [counterexampleInterval, Finset.mem_Ioc] at hmI
    refine ⟨m / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
    · refine (Nat.div_lt_iff_lt_mul hd).mpr ?_
      rw [mul_comm, Nat.mul_div_cancel' hdvd]
      exact hmI.1
    · refine (Nat.le_div_iff_mul_le hd).mpr ?_
      rw [mul_comm, Nat.mul_div_cancel' hdvd]
      exact hmI.2

private lemma sum_moebius_sq_dvd_eq_ite_squarefree {m s : ℕ}
    (hm_pos : 0 < m) (hm_lt : m < (s + 2) ^ 2) :
    (∑ d ∈ Finset.Icc 1 (s + 1),
        (if d ^ 2 ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0)) =
      if Squarefree m then 1 else 0 := by
  obtain ⟨a, b, ha_pos, hb_pos, hba, ha_sqf⟩ := Nat.sq_mul_squarefree_of_pos hm_pos
  have hm0 : m ≠ 0 := hm_pos.ne'
  have ha0 : a ≠ 0 := ha_pos.ne'
  have hb0 : b ≠ 0 := hb_pos.ne'
  have hdvd_iff : ∀ d : ℕ, d ^ 2 ∣ m ↔ d ∣ b := by
    intro d
    constructor
    · intro hd2
      have hd0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at hd2
        exact hm0 (zero_dvd_iff.mp hd2)
      refine (Nat.factorization_le_iff_dvd hd0 hb0).mp fun q ↦ ?_
      have hle_m : (d ^ 2).factorization q ≤ m.factorization q :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hm0).mpr hd2 q
      rw [← hba, Nat.factorization_mul (pow_ne_zero 2 hb0) ha0,
        Nat.factorization_pow, Nat.factorization_pow] at hle_m
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle_m
      have ha_le1 : a.factorization q ≤ 1 := ha_sqf.natFactorization_le_one q
      omega
    · intro hdb
      rw [← hba]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdb 2) a
  have hb_le : b ≤ s + 1 := by
    have hb2_le : b ^ 2 ≤ m := by
      rw [← hba]
      exact Nat.le_mul_of_pos_right (b ^ 2) ha_pos
    have hb2_lt : b ^ 2 < (s + 2) ^ 2 := lt_of_le_of_lt hb2_le hm_lt
    by_contra hgt
    have hs2_le : s + 2 ≤ b := by omega
    have hpow := Nat.pow_le_pow_left hs2_le 2
    omega
  have hfilter_eq : (Finset.Icc 1 (s + 1)).filter (fun d ↦ d ^ 2 ∣ m) = b.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, hdvd_iff]
    constructor
    · rintro ⟨_, hdb⟩
      exact ⟨hdb, hb0⟩
    · rintro ⟨hdb, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb hb_pos
      have hd_le : d ≤ b := Nat.le_of_dvd hb_pos hdb
      omega
  have hZ : (∑ d ∈ Finset.Icc 1 (s + 1),
      (if d ^ 2 ∣ m then ArithmeticFunction.moebius d else 0)) =
      if Squarefree m then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, hfilter_eq]
    have hmul := congr_arg (fun f : ArithmeticFunction ℤ ↦ f b)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hmul
    rw [hmul, ArithmeticFunction.one_apply]
    have hb1_iff : b = 1 ↔ Squarefree m := by
      constructor
      · intro hb1
        rw [← hba, hb1, one_pow, one_mul]
        exact ha_sqf
      · intro hmsqf
        have hbb : b * b ∣ m := by
          rw [← hba, sq]
          exact dvd_mul_right (b * b) a
        exact Nat.isUnit_iff.mp (hmsqf b hbb)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hb1_iff.mp h1) h2
    · exact absurd (hb1_iff.mpr h2) h1
    · rfl
  have hR : (∑ d ∈ Finset.Icc 1 (s + 1),
      (if d ^ 2 ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0)) =
      ((∑ d ∈ Finset.Icc 1 (s + 1),
        (if d ^ 2 ∣ m then ArithmeticFunction.moebius d else 0) : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  rw [hR, hZ]
  split_ifs <;> simp

private lemma abs_div_sub_div_sub_div_le_one {p H q : ℕ} (hq : 0 < q) :
    |(((p + H) / q - p / q : ℕ) : ℝ) - (H : ℝ) / (q : ℝ)| ≤ 1 := by
  have hsub : p / q ≤ (p + H) / q := Nat.div_le_div_right (Nat.le_add_right p H)
  have hmod1 : q * ((p + H) / q) + (p + H) % q = p + H := Nat.div_add_mod (p + H) q
  have hmod2 : q * (p / q) + p % q = p := Nat.div_add_mod p q
  have hlt1 : (p + H) % q < q := Nat.mod_lt (p + H) hq
  have hlt2 : p % q < q := Nat.mod_lt p hq
  have hnat_hi : q * ((p + H) / q - p / q) ≤ H + q := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hnat_lo : H ≤ q * ((p + H) / q - p / q) + q := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hreal_hi : (q : ℝ) * (((p + H) / q - p / q : ℕ) : ℝ) ≤ (H : ℝ) + (q : ℝ) := by
    exact_mod_cast hnat_hi
  have hreal_lo : (H : ℝ) ≤ (q : ℝ) * (((p + H) / q - p / q : ℕ) : ℝ) + (q : ℝ) := by
    exact_mod_cast hnat_lo
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmul_div : (q : ℝ) * ((H : ℝ) / (q : ℝ)) = (H : ℝ) := mul_div_cancel₀ _ hq_pos.ne'
  rw [abs_le]
  constructor <;> nlinarith

private lemma abs_tsum_moebius_tail_le (B : ℕ) (hB : 1 ≤ B) :
    |∑' k : ℕ, (ArithmeticFunction.moebius (k + (B + 1)) : ℝ) /
        ((k + (B + 1) : ℕ) : ℝ) ^ 2| ≤ 1 / (B : ℝ) := by
  set f : ℕ → ℝ := fun k ↦
    (ArithmeticFunction.moebius (k + (B + 1)) : ℝ) / ((k + (B + 1) : ℕ) : ℝ) ^ 2
  set g : ℕ → ℝ := fun k ↦ 1 / ((k + B : ℕ) : ℝ) - 1 / ((k + (B + 1) : ℕ) : ℝ)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    dsimp [g]
    have h1 : (0 : ℝ) < ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + B)
    have h2 : ((k + B : ℕ) : ℝ) ≤ ((k + (B + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : k + B ≤ k + (B + 1))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have hg_tendsto : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k)
      Filter.atTop (nhds (1 / (B : ℝ))) := by
    have hsum_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k) =
        fun N : ℕ ↦ 1 / (B : ℝ) - 1 / ((N + B : ℕ) : ℝ) := by
      ext N
      have htele := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k + B : ℕ) : ℝ)) N
      simpa [g, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htele
    rw [hsum_eq]
    have hlim : Filter.Tendsto (fun N : ℕ ↦ ((N + B : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun N : ℕ ↦ ((N + B : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun C ↦ ⟨Nat.ceil C, fun N hN ↦ ?_⟩
        have hC : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
        have hNB : (Nat.ceil C : ℝ) ≤ ((N + B : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.ceil C ≤ N + B)
        linarith
      exact tendsto_inv_atTop_zero.comp hnat
    simpa [one_div] using tendsto_const_nhds.sub hlim
  have hg_hasSum : HasSum g (1 / (B : ℝ)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg (1 / (B : ℝ))).mpr hg_tendsto
  have hnorm_le : ∀ k : ℕ, ‖f k‖ ≤ g k := by
    intro k
    simp only [f, g, Real.norm_eq_abs, abs_div, abs_sq]
    have hmu : |(ArithmeticFunction.moebius (k + (B + 1)) : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k + (B + 1)))
    have hsq_pos : (0 : ℝ) < ((k + (B + 1) : ℕ) : ℝ) ^ 2 := by
      positivity
    have h1 : |(ArithmeticFunction.moebius (k + (B + 1)) : ℝ)| /
        ((k + (B + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + (B + 1) : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hmu hsq_pos.le
    have hdiff : 1 / ((k + B : ℕ) : ℝ) - 1 / ((k + (B + 1) : ℕ) : ℝ) =
        1 / (((k + B : ℕ) : ℝ) * ((k + (B + 1) : ℕ) : ℝ)) := by
      have hkb_pos : (0 : ℝ) < ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + B)
      have hkb1_pos : (0 : ℝ) < ((k + (B + 1) : ℕ) : ℝ) := by positivity
      push_cast
      field_simp
      ring
    rw [hdiff]
    have hmul_pos : (0 : ℝ) < ((k + B : ℕ) : ℝ) * ((k + (B + 1) : ℕ) : ℝ) := by
      have hkb_pos : (0 : ℝ) < ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + B)
      positivity
    have hmul_le : ((k + B : ℕ) : ℝ) * ((k + (B + 1) : ℕ) : ℝ) ≤
        ((k + (B + 1) : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact h1.trans (one_div_le_one_div_of_le hmul_pos hmul_le)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hg_hasSum.summable
  calc
    |∑' k : ℕ, f k| = ‖∑' k : ℕ, f k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, g k := hnorm_sum.tsum_le_tsum hnorm_le hg_hasSum.summable
    _ = 1 / (B : ℝ) := hg_hasSum.tsum_eq

/-- **T84.2 (Explicit All-`p_n ≥ 7` Unconditional `(6 / π^2) * H + O(p_n^{1/3})` Squarefree Asymptotic)**:
For every `n : ℕ` with `7 ≤ nthPrime n`, the number of squarefree integers in `counterexampleInterval n`
lies within `8 * p_n ^ (1 / 3)` of `(6 / π ^ 2) * andricaSpan n`. -/
theorem abs_card_squarefree_sub_six_div_pi_sq_le_eight_rpow {n : ℕ} (hp7 : 7 ≤ nthPrime n) :
    |(((counterexampleInterval n).filter Squarefree).card : ℝ) -
        (6 / Real.pi ^ 2) * (andricaSpan n : ℝ)| ≤
      8 * (nthPrime n : ℝ) ^ ((1 : ℝ) / 3) := by
  classical
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set s := Nat.sqrt p
  set I := counterexampleInterval n
  have hU_eq : U = p + H := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq]
    unfold H andricaSpan
    omega
  have hH_eq : H = 1 + Nat.sqrt (4 * p) := andricaSpan_eq_one_add_natSqrt n
  have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  have hH_lt_p : H < p := by
    have hsq : 4 * p < (p - 1) ^ 2 := by
      zify [show 1 ≤ p by omega]
      nlinarith
    have hsqrt : Nat.sqrt (4 * p) < p - 1 := Nat.sqrt_lt'.mpr hsq
    omega
  have hU_lt_2p : U < 2 * p := by omega
  have hH2_le_9p : H ^ 2 ≤ 9 * p := by
    set t := Nat.sqrt (4 * p)
    have ht_sq : t ^ 2 ≤ 4 * p := Nat.sqrt_le' (4 * p)
    have ht_ge1 : 1 ≤ t := Nat.le_sqrt'.mpr (by omega)
    have h2t_le : 1 + 2 * t ≤ 5 * p := by
      by_contra hlt
      push Not at hlt
      have h1 : 5 * p < 1 + 2 * t := by omega
      nlinarith
    rw [hH_eq]
    nlinarith
  obtain ⟨B, hB_lower, hB_upper⟩ := exists_cube_bracket_local (2 * p)
  have hB_ge2 : 2 ≤ B := by
    by_contra hlt
    have hle : B + 1 ≤ 2 := by omega
    have hpow : (B + 1) ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hB_le_s1 : B ≤ s + 1 := by
    have hp_lt_s1 : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
    have hB3_lt : B ^ 3 < (s + 2) ^ 3 := by
      have h1 : B ^ 3 ≤ 2 * p := hB_lower
      have h2 : 2 * p < 2 * (s + 1) ^ 2 := by omega
      have h3 : 2 * (s + 1) ^ 2 < (s + 2) ^ 3 := by
        have hexp1 : 2 * (s + 1) ^ 2 = 2 * s ^ 2 + 4 * s + 2 := by ring
        have hexp2 : (s + 2) ^ 3 = s ^ 3 + 6 * s ^ 2 + 12 * s + 8 := by ring
        have hs3 : 0 ≤ s ^ 3 := Nat.zero_le _
        omega
      omega
    by_contra hlt
    have hs2_le : s + 2 ≤ B := by omega
    have hpow := Nat.pow_le_pow_left hs2_le 3
    omega
  -- Exact double-sum identity for squarefree count in I
  have hcard_eq : ((I.filter Squarefree).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 (s + 1),
        (ArithmeticFunction.moebius d : ℝ) * (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) := by
    have hfilter_sum : ((I.filter Squarefree).card : ℝ) =
        ∑ m ∈ I, (if Squarefree m then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hfilter_sum]
    have hswap : (∑ m ∈ I, (if Squarefree m then (1 : ℝ) else 0)) =
        ∑ m ∈ I, ∑ d ∈ Finset.Icc 1 (s + 1),
          (if d ^ 2 ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmI := hm
      rw [show I = counterexampleInterval n from rfl, counterexampleInterval, Finset.mem_Ioc] at hmI
      exact (sum_moebius_sq_dvd_eq_ite_squarefree (by omega) (lt_of_le_of_lt hmI.2 hU_lt)).symm
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d ^ 2 := pow_pos (by omega) 2
    have hinner : (∑ m ∈ I, (if d ^ 2 ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0)) =
        (ArithmeticFunction.moebius d : ℝ) *
          (((I.filter (fun m ↦ d ^ 2 ∣ m)).card : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hU_eq' : counterexampleUpper n = p + H := hU_eq
    rw [hinner, card_filter_dvd_counterexampleInterval_local hd_pos, hU_eq']
  -- Split the d-sum at B
  have hIcc_split : Finset.Icc 1 (s + 1) = Finset.Icc 1 B ∪ Finset.Icc (B + 1) (s + 1) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hIcc_disj : Disjoint (Finset.Icc 1 B) (Finset.Icc (B + 1) (s + 1)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_Icc] at hd1 hd2
    omega
  set S₁ : ℝ := ∑ d ∈ Finset.Icc 1 B,
    (ArithmeticFunction.moebius d : ℝ) * (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ)
  set S₂ : ℝ := ∑ d ∈ Finset.Icc (B + 1) (s + 1),
    (ArithmeticFunction.moebius d : ℝ) * (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ)
  have hsplit_sum : ((I.filter Squarefree).card : ℝ) = S₁ + S₂ := by
    rw [hcard_eq, hIcc_split, Finset.sum_union hIcc_disj]
  set M₁ : ℝ := (H : ℝ) * ∑ d ∈ Finset.Icc 1 B, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  set M₂ : ℝ := (6 / Real.pi ^ 2) * (H : ℝ)
  -- Piece 1: |S₁ - M₁| ≤ B
  have hS1_sub_M1 : |S₁ - M₁| ≤ (B : ℝ) := by
    have hM1_eq : M₁ = ∑ d ∈ Finset.Icc 1 B,
        (ArithmeticFunction.moebius d : ℝ) * ((H : ℝ) / (d : ℝ) ^ 2) := by
      dsimp [M₁]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [show S₁ = ∑ d ∈ Finset.Icc 1 B,
        (ArithmeticFunction.moebius d : ℝ) * (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) from rfl,
      hM1_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ d ∈ Finset.Icc 1 B, ((ArithmeticFunction.moebius d : ℝ) *
          (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) -
          (ArithmeticFunction.moebius d : ℝ) * ((H : ℝ) / (d : ℝ) ^ 2))|
        ≤ ∑ d ∈ Finset.Icc 1 B, |(ArithmeticFunction.moebius d : ℝ) *
            (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) * ((H : ℝ) / (d : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Finset.mem_Icc] at hd
          rw [← mul_sub, abs_mul]
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          have hq : |(((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) - (H : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
            simpa [Nat.cast_pow] using abs_div_sub_div_sub_div_le_one (p := p) (H := H)
              (pow_pos (by omega) 2)
          nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
            abs_nonneg ((((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) - (H : ℝ) / (d : ℝ) ^ 2)]
      _ = (B : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
          have h1 : B + 1 - 1 = B := by omega
          rw [h1]
  -- Piece 2: |M₁ - M₂| ≤ H / B
  have hM1_sub_M2 : |M₁ - M₂| ≤ (H : ℝ) / (B : ℝ) := by
    have hM2_eq : M₂ = (H : ℝ) * ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
      rw [tsum_moebius_div_sq_eq_six_div_pi_sq, mul_comm]
    have hrange_eq : ∑ d ∈ Finset.Icc 1 B, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ Finset.range (B + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
      have hsplit_r : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
        ext d
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsplit_r, Finset.sum_insert (by simp)]
      simp
    have htsum_split := summable_moebius_div_sq.sum_add_tsum_nat_add (B + 1)
    have hdiff_sum : (∑ d ∈ Finset.Icc 1 B, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
        ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        -(∑' k : ℕ, (ArithmeticFunction.moebius (k + (B + 1)) : ℝ) /
          ((k + (B + 1) : ℕ) : ℝ) ^ 2) := by
      rw [hrange_eq, ← htsum_split]
      ring
    rw [show M₁ = (H : ℝ) * ∑ d ∈ Finset.Icc 1 B,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 from rfl,
      hM2_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg H), hdiff_sum, abs_neg]
    have htail := abs_tsum_moebius_tail_le B (by omega)
    calc
      (H : ℝ) * |∑' k : ℕ, (ArithmeticFunction.moebius (k + (B + 1)) : ℝ) /
          ((k + (B + 1) : ℕ) : ℝ) ^ 2|
        ≤ (H : ℝ) * (1 / (B : ℝ)) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg H)
      _ = (H : ℝ) / (B : ℝ) := by ring
  -- Piece 3: |S₂| ≤ (U / (B + 1)^2 : ℕ)
  have hS2_bound : |S₂| ≤ ((U / (B + 1) ^ 2 : ℕ) : ℝ) := by
    have hS2_abs : |S₂| ≤ ∑ d ∈ Finset.Icc (B + 1) (s + 1),
        (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) := by
      rw [show S₂ = ∑ d ∈ Finset.Icc (B + 1) (s + 1),
        (ArithmeticFunction.moebius d : ℝ) * (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) from rfl]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      calc
        |(ArithmeticFunction.moebius d : ℝ)| * |(((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ)|
          ≤ 1 * |(((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ)| :=
            mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
        _ = (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ) := by
            rw [one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hnat_bound : (∑ d ∈ Finset.Icc (B + 1) (s + 1), ((p + H) / d ^ 2 - p / d ^ 2)) ≤
        U / (B + 1) ^ 2 := by
      have hcard_Ioc : ∀ d ∈ Finset.Icc (B + 1) (s + 1),
          (p + H) / d ^ 2 - p / d ^ 2 =
            ((Finset.Icc 1 (U / (B + 1) ^ 2)).filter (fun k ↦ k * d ^ 2 ∈ I)).card := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
        rw [← Nat.card_Ioc (p / d ^ 2) ((p + H) / d ^ 2)]
        refine Finset.card_bij (fun k _ ↦ k) ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro k hk
          rw [Finset.mem_Ioc] at hk
          have hpk : p < k * d ^ 2 :=
            (Nat.div_lt_iff_lt_mul hd2_pos).mp hk.1
          have hkU : k * d ^ 2 ≤ U := by
            rw [hU_eq]
            exact (Nat.le_div_iff_mul_le hd2_pos).mp hk.2
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            rw [this, zero_mul] at hpk
            omega
          have hk_le : k ≤ U / (B + 1) ^ 2 := by
            refine (Nat.le_div_iff_mul_le (by positivity : 0 < (B + 1) ^ 2)).mpr ?_
            have hpow : (B + 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd.1 2
            calc
              k * (B + 1) ^ 2 ≤ k * d ^ 2 := Nat.mul_le_mul_left k hpow
              _ ≤ U := hkU
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le⟩,
            Finset.mem_Ioc.mpr ⟨hpk, hkU⟩⟩
        · intro k hk
          rw [Finset.mem_filter] at hk
          have hmI := hk.2
          rw [show I = counterexampleInterval n from rfl, counterexampleInterval, Finset.mem_Ioc] at hmI
          refine ⟨k, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
          · exact (Nat.div_lt_iff_lt_mul hd2_pos).mpr hmI.1
          · refine (Nat.le_div_iff_mul_le hd2_pos).mpr ?_
            rw [← hU_eq]
            exact hmI.2
      calc
        ∑ d ∈ Finset.Icc (B + 1) (s + 1), ((p + H) / d ^ 2 - p / d ^ 2)
          = ∑ d ∈ Finset.Icc (B + 1) (s + 1),
              ((Finset.Icc 1 (U / (B + 1) ^ 2)).filter (fun k ↦ k * d ^ 2 ∈ I)).card :=
            Finset.sum_congr rfl hcard_Ioc
        _ = ∑ d ∈ Finset.Icc (B + 1) (s + 1),
              ∑ k ∈ Finset.Icc 1 (U / (B + 1) ^ 2), (if k * d ^ 2 ∈ I then 1 else 0) := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.card_filter]
        _ = ∑ k ∈ Finset.Icc 1 (U / (B + 1) ^ 2),
              ∑ d ∈ Finset.Icc (B + 1) (s + 1), (if k * d ^ 2 ∈ I then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc 1 (U / (B + 1) ^ 2),
              ((Finset.Icc (B + 1) (s + 1)).filter (fun d ↦ k * d ^ 2 ∈ I)).card := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.card_filter]
        _ ≤ ∑ _k ∈ Finset.Icc 1 (U / (B + 1) ^ 2), 1 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rcases eq_or_lt_of_le hk.1 with rfl | hk2
            · refine Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ ↦ ?_
              rw [Finset.mem_filter, one_mul] at hd₁ hd₂
              have hsq1 : IsSquare (d₁ ^ 2) := ⟨d₁, sq d₁⟩
              have hsq2 : IsSquare (d₂ ^ 2) := ⟨d₂, sq d₂⟩
              have heq1 := (sqrt_succ_sq_mem_and_unique_sq n).2 (d₁ ^ 2) hd₁.2 hsq1
              have heq2 := (sqrt_succ_sq_mem_and_unique_sq n).2 (d₂ ^ 2) hd₂.2 hsq2
              have hsq_eq : d₁ ^ 2 = d₂ ^ 2 := heq1.trans heq2.symm
              exact Nat.pow_left_injective (by omega : 2 ≠ 0) hsq_eq
            · have hsub : (Finset.Icc (B + 1) (s + 1)).filter (fun d ↦ k * d ^ 2 ∈ I) ⊆
                  (Finset.Icc 1 (s + 1)).filter (fun d ↦ k * d ^ 2 ∈ I) := by
                intro d hd
                rw [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
                exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩
              exact (Finset.card_le_card hsub).trans
                (card_mul_sq_mem_counterexampleInterval_le_one hp7 hk2)
        _ = U / (B + 1) ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    have hreal_bound : (∑ d ∈ Finset.Icc (B + 1) (s + 1),
        (((p + H) / d ^ 2 - p / d ^ 2 : ℕ) : ℝ)) ≤ ((U / (B + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    exact hS2_abs.trans hreal_bound
  -- Total triangle inequality
  have htri : |(((I.filter Squarefree).card : ℝ)) - M₂| ≤
      (B : ℝ) + (H : ℝ) / (B : ℝ) + ((U / (B + 1) ^ 2 : ℕ) : ℝ) := by
    rw [hsplit_sum]
    have hsplit_eq : S₁ + S₂ - M₂ = (S₁ - M₁) + (M₁ - M₂) + S₂ := by ring
    rw [hsplit_eq]
    calc
      |(S₁ - M₁) + (M₁ - M₂) + S₂| ≤ |(S₁ - M₁) + (M₁ - M₂)| + |S₂| := abs_add_le _ _
      _ ≤ |S₁ - M₁| + |M₁ - M₂| + |S₂| := by linarith [abs_add_le (S₁ - M₁) (M₁ - M₂)]
      _ ≤ (B : ℝ) + (H : ℝ) / (B : ℝ) + ((U / (B + 1) ^ 2 : ℕ) : ℝ) := by linarith
  -- Analytic bound: B + H / B + U / (B + 1)^2 ≤ 8 * p^(1/3)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp13_pos : (0 : ℝ) < (p : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hp13_3 : ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (p : ℝ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hB_rpow : (B : ℝ) ≤ (4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow3 : (B : ℝ) ^ 3 ≤ ((4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      have hrhs : ((4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (64 / 27 : ℝ) * (p : ℝ) := by
        calc
          ((4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3
            = (64 / 27 : ℝ) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
          _ = (64 / 27 : ℝ) * (p : ℝ) := by rw [hp13_3]
      rw [hrhs]
      have hB3R : (B : ℝ) ^ 3 ≤ 2 * (p : ℝ) := by exact_mod_cast hB_lower
      linarith
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg B) (by positivity) (by norm_num)).mp hpow3
  have hB_lower_rpow : (4 / 5 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) ≤ (B : ℝ) := by
    have hpow3 : ((4 / 5 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (B : ℝ) ^ 3 := by
      have hlhs : ((4 / 5 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (64 / 125 : ℝ) * (p : ℝ) := by
        calc
          ((4 / 5 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3
            = (64 / 125 : ℝ) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
          _ = (64 / 125 : ℝ) * (p : ℝ) := by rw [hp13_3]
      rw [hlhs]
      have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (B : ℝ) := by
        have hB2R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge2
        push_cast
        linarith
      have hB1_3 : (((B + 1 : ℕ) : ℝ)) ^ 3 ≤ (27 / 8 : ℝ) * (B : ℝ) ^ 3 := by
        have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((B + 1 : ℕ) : ℝ)) hB1_le 3
        linarith
      have h2p_lt : 2 * (p : ℝ) ≤ (((B + 1 : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hB_upper.le
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg B) (by norm_num)).mp hpow3
  have hH_le_rpow : (H : ℝ) ≤ 3 * (p : ℝ) ^ ((2 : ℝ) / 3) := by
    have hH_le_half : (H : ℝ) ≤ 3 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (H : ℝ) ^ 2 ≤ (3 * (p : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        have hp12_2 : ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (p : ℝ) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hp_pos.le]
          norm_num
        have hrhs : (3 * (p : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 9 * (p : ℝ) := by
          calc
            (3 * (p : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 9 * ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
            _ = 9 * (p : ℝ) := by rw [hp12_2]
        rw [hrhs]
        exact_mod_cast hH2_le_9p
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg H) (by positivity) (by norm_num)).mp hsq
    have hrpow_le : (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
    linarith
  have hHB_rpow : (H : ℝ) / (B : ℝ) ≤ (15 / 4 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) := by
    have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hp23_eq : (p : ℝ) ^ ((2 : ℝ) / 3) = (p : ℝ) ^ ((1 : ℝ) / 3) * (p : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    rw [div_le_iff₀ hB_posR]
    calc
      (H : ℝ) ≤ 3 * (p : ℝ) ^ ((2 : ℝ) / 3) := hH_le_rpow
      _ = (15 / 4 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) * ((4 / 5 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [hp23_eq]
          ring
      _ ≤ (15 / 4 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) * (B : ℝ) :=
          mul_le_mul_of_nonneg_left hB_lower_rpow (by positivity)
  have hU_rpow : ((U / (B + 1) ^ 2 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) := by
    have hmul_le : ((U / (B + 1) ^ 2 : ℕ) : ℝ) * (((B + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * (p : ℝ) := by
      have h1 : (U / (B + 1) ^ 2) * (B + 1) ^ 2 ≤ U := Nat.div_mul_le_self U ((B + 1) ^ 2)
      have h1R : ((U / (B + 1) ^ 2 : ℕ) : ℝ) * (((B + 1 : ℕ) : ℝ) ^ 2) ≤ (U : ℝ) := by
        exact_mod_cast h1
      have h2R : (U : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hU_lt_2p.le
      linarith
    have hpow3 : (((U / (B + 1) ^ 2 : ℕ) : ℝ)) ^ 3 ≤ ((4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      have hb1_pos : (0 : ℝ) < (((B + 1 : ℕ) : ℝ) ^ 2) := by positivity
      have hdiv_le : ((U / (B + 1) ^ 2 : ℕ) : ℝ) ≤ (2 * (p : ℝ)) / (((B + 1 : ℕ) : ℝ) ^ 2) :=
        (le_div_iff₀ hb1_pos).mpr hmul_le
      have hdiv_pow : (((U / (B + 1) ^ 2 : ℕ) : ℝ)) ^ 3 ≤
          ((2 * (p : ℝ)) / (((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 3
      have hden_ge : (2 * (p : ℝ)) ^ 2 ≤ ((((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 := by
        have h2p_lt : 2 * (p : ℝ) ≤ (((B + 1 : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hB_upper.le
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (p : ℝ)) h2p_lt 2
        calc
          (2 * (p : ℝ)) ^ 2 ≤ ((((B + 1 : ℕ) : ℝ)) ^ 3) ^ 2 := hsq
          _ = ((((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 := by ring
      have hfrac_le : ((2 * (p : ℝ)) / (((B + 1 : ℕ) : ℝ) ^ 2)) ^ 3 ≤
          (2 * (p : ℝ)) ^ 3 / (2 * (p : ℝ)) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have hsimp : (2 * (p : ℝ)) ^ 3 / (2 * (p : ℝ)) ^ 2 = 2 * (p : ℝ) := by
        field_simp
      have hrhs : ((4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (64 / 27 : ℝ) * (p : ℝ) := by
        calc
          ((4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3
            = (64 / 27 : ℝ) * ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
          _ = (64 / 27 : ℝ) * (p : ℝ) := by rw [hp13_3]
      rw [hrhs]
      linarith [hdiv_pow, hfrac_le, hsimp]
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp hpow3
  calc
    |(((I.filter Squarefree).card : ℝ)) - M₂|
      ≤ (B : ℝ) + (H : ℝ) / (B : ℝ) + ((U / (B + 1) ^ 2 : ℕ) : ℝ) := htri
    _ ≤ (4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) +
        (15 / 4 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) +
        (4 / 3 : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 3) := by linarith
    _ ≤ 8 * (p : ℝ) ^ ((1 : ℝ) / 3) := by linarith

end Andrica
