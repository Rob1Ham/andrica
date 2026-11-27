import Andrica.Counterexample
import Andrica.HyperbolicBinomialEquiv
import Andrica.ZeroBridgeSparsity
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev

/-!
# Task `T45` — Stage II Prong 3 Symmetric `D = Nat.sqrt U` Dirichlet Hyperbola Identity & Gateway 3D

Isolated Neon proof task (`Andrica/Tasks/T45_DirichletHyperbola.lean`).
Read `research/mathlib_kb/14_wave11_selberg_dirichlet_poly_hyperbola.md` and `Andrica/HyperbolicBinomialEquiv.lean` first.

Establishes the exact symmetric `D = Nat.sqrt U` Dirichlet hyperbola identity for `∑_{p < m ≤ U} log m`
in terms of `Chebyshev.psi` (`T45a`–`T45b`) and derives **Endgame Gateway 3D** (`T45c`):
splitting the hyperbola at `D = Nat.sqrt U ≈ √p_n` (instead of `H ≈ 2√p_n`) cuts the trivial floor
rounding loss `∑_{m ≤ D} Λ(m) = ψ(D)` in **half** from `1.0 H` down to `0.5 H`, preserving a strict
`~ 0.5 H ≈ √p_n` margin even before Kummer carry cancellation!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma psi_Ioc_sub {a b : ℕ} (hab : a ≤ b) :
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

private lemma nat_sqrt_le_self (U : ℕ) : Nat.sqrt U ≤ U := by
  rcases eq_or_ne (Nat.sqrt U) 0 with h0 | hpos
  · omega
  · have hsq : Nat.sqrt U ^ 2 ≤ U := Nat.sqrt_le' U
    nlinarith

/-- **T45a (Exact Symmetric Dirichlet Hyperbola Identity for `∑_{p < m ≤ U} log m`)**:
For any `1 ≤ p ≤ U` with `Nat.sqrt U ≤ p` (`D := Nat.sqrt U`), expanding `log m = ∑_{k ∣ m} Λ(k)`
(`ArithmeticFunction.vonMangoldt_sum`) over `m = d * k ∈ Finset.Ioc p U` partitions cleanly into:
1. `d = 1`: `Chebyshev.psi U - Chebyshev.psi p`,
2. `2 ≤ d ≤ D` and `k > D`: `∑_{d = 2}^D (Chebyshev.psi (U / d) - Chebyshev.psi (max D (p / d)))`,
3. `2 ≤ k ≤ D` (where `k ≤ D ≤ p` forces `d ≥ 2` automatically): `∑_{k = 2}^D Λ(k) * (U / k - p / k)`. -/
theorem sum_log_Ioc_eq_dirichlet_hyperbola_psi {p U : ℕ}
    (hp1 : 1 ≤ p) (hpU : p ≤ U) (hDp : Nat.sqrt U ≤ p) :
    (∑ m ∈ Finset.Ioc p U, Real.log (m : ℝ)) =
      (Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ)) +
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt U),
        (Chebyshev.psi ((U / d : ℕ) : ℝ) -
          Chebyshev.psi ((max (Nat.sqrt U) (p / d) : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Icc 2 (Nat.sqrt U),
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ))) := by
  set D := Nat.sqrt U
  have hD_le_U : D ≤ U := nat_sqrt_le_self U
  have hlog_eq :
      (∑ m ∈ Finset.Ioc p U, Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ioc p U, ∑ k ∈ m.divisors.filter (fun k ↦ 2 ≤ k),
          ArithmeticFunction.vonMangoldt k := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← ArithmeticFunction.vonMangoldt_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not m.divisors (fun k ↦ 2 ≤ k)
      (fun k ↦ ArithmeticFunction.vonMangoldt k)
    have hzero :
        (∑ k ∈ m.divisors.filter (fun k ↦ ¬ 2 ≤ k), ArithmeticFunction.vonMangoldt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hk
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.1.1 (lt_of_le_of_lt (by omega) (Finset.mem_Ioc.mp hm).1)
      have hk1 : k = 1 := by omega
      rw [hk1, ArithmeticFunction.vonMangoldt_apply_one]
    linarith
  rw [hlog_eq, Finset.sum_sigma']
  set S0 := (Finset.Ioc p U).sigma (fun m ↦ m.divisors.filter (fun k ↦ 2 ≤ k))
  set Pairs := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 2 U)).filter
    (fun dk : ℕ × ℕ ↦ p < dk.1 * dk.2 ∧ dk.1 * dk.2 ≤ U)
  have hbij_pairs : (∑ x ∈ S0, ArithmeticFunction.vonMangoldt x.2) =
      ∑ dk ∈ Pairs, ArithmeticFunction.vonMangoldt dk.2 := by
    refine Finset.sum_bij'
      (fun x _ ↦ (x.1 / x.2, x.2))
      (fun dk _ ↦ ⟨dk.1 * dk.2, dk.2⟩)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun x hx ↦ ?_)
      (fun dk hdk ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨hpm, hmU⟩, ⟨hk_dvd, hm0⟩, hk2⟩
      have hk_pos : 0 < x.2 := by omega
      have hmul : (x.1 / x.2) * x.2 = x.1 := Nat.div_mul_cancel hk_dvd
      have hk_le_m : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hk_dvd
      have hd_pos : 0 < x.1 / x.2 := Nat.div_pos hk_le_m hk_pos
      have hd_le_m : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hk2, by omega⟩⟩, ?_, ?_⟩
      · rw [hmul]; exact hpm
      · rw [hmul]; exact hmU
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨hd1, hdU⟩, ⟨hk2, hkU⟩⟩, hpm, hmU⟩
      simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hpm, hmU⟩, ⟨dvd_mul_left dk.2 dk.1, by omega⟩, hk2⟩
    · simp only [S0, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      ext <;> simp [Nat.div_mul_cancel hx.2.1.1]
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      ext <;> simp [Nat.mul_div_cancel _ (by omega : 0 < dk.2)]
  rw [hbij_pairs]
  set P1 := Pairs.filter (fun dk : ℕ × ℕ ↦ dk.1 = 1)
  set P2 := Pairs.filter (fun dk : ℕ × ℕ ↦ 2 ≤ dk.1 ∧ D < dk.2)
  set P3 := Pairs.filter (fun dk : ℕ × ℕ ↦ dk.2 ≤ D)
  have hP_union : Pairs = P1 ∪ (P2 ∪ P3) := by
    ext dk
    simp only [Finset.mem_union, P1, P2, P3, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro h
      rcases le_or_gt dk.2 D with hkD | hkD
      · right; right; exact ⟨h, hkD⟩
      · rcases eq_or_lt_of_le h.1.1.1 with hd1 | hd2
        · left; exact ⟨h, hd1.symm⟩
        · right; left; exact ⟨h, by omega, hkD⟩
    · rintro (h | h | h) <;> exact h.1
  have hdisj1 : Disjoint P1 (P2 ∪ P3) := by
    rw [Finset.disjoint_left]
    intro dk h1 h23
    simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at h1 h23
    rcases h23 with h2 | h3
    · omega
    · have hp_lt : p < dk.2 := by
        have := h1.1.2.1
        rw [h1.2, one_mul] at this
        exact this
      omega
  have hdisj2 : Disjoint P2 P3 := by
    rw [Finset.disjoint_left]
    intro dk h2 h3
    simp only [P2, P3, Finset.mem_filter] at h2 h3
    omega
  rw [hP_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hsum1 : (∑ dk ∈ P1, ArithmeticFunction.vonMangoldt dk.2) =
      Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) := by
    have hbij1 : (∑ dk ∈ P1, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ k ∈ Finset.Ioc p U, ArithmeticFunction.vonMangoldt k := by
      refine Finset.sum_bij'
        (fun dk _ ↦ dk.2)
        (fun k _ ↦ (1, k))
        (fun dk hdk ↦ ?_)
        (fun k hk ↦ ?_)
        (fun dk hdk ↦ ?_)
        (fun k _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P1, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rw [Finset.mem_Ioc]
        have := hdk.1.2
        rw [hdk.2, one_mul] at this
        exact this
      · simp only [Finset.mem_Ioc] at hk
        simp only [P1, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨le_rfl, by omega⟩, ⟨by omega, hk.2⟩⟩, by omega, by omega⟩, trivial⟩
      · simp only [P1, Finset.mem_filter] at hdk
        ext <;> simp [hdk.2]
    rw [hbij1, psi_Ioc_sub hpU]
  have hsum2 : (∑ dk ∈ P2, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ d ∈ Finset.Icc 2 D,
        (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi ((max D (p / d) : ℕ) : ℝ)) := by
    set S2 := (Finset.Icc 2 D).sigma (fun d ↦ Finset.Ioc (max D (p / d)) (U / d))
    have hbij2 : (∑ dk ∈ P2, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S2, ArithmeticFunction.vonMangoldt x.2 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.1, dk.2⟩)
        (fun x _ ↦ (x.1, x.2))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P2, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hpm, hmU⟩, hd2, hkD⟩
        have hdD : dk.1 ≤ D := by
          by_contra hgt
          have h1 : D + 1 ≤ dk.1 := by omega
          have h2 : D + 1 ≤ dk.2 := by omega
          have hsq : U < (D + 1) ^ 2 := Nat.lt_succ_sqrt' U
          have hmul : (D + 1) ^ 2 ≤ dk.1 * dk.2 := by nlinarith
          omega
        have hpd : p / dk.1 < dk.2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.1)).mpr (by linarith)
        have hdU : dk.2 ≤ U / dk.1 := (Nat.le_div_iff_mul_le (by omega : 0 < dk.1)).mpr (by linarith)
        simp only [S2, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hd2, hdD⟩, ⟨max_lt hkD hpd, hdU⟩⟩
      · simp only [S2, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hd2, hdD⟩, ⟨hmax, hkU⟩⟩
        have hkD : D < x.2 := lt_of_le_of_lt (le_max_left _ _) hmax
        have hpd : p / x.1 < x.2 := lt_of_le_of_lt (le_max_right _ _) hmax
        have hpm : p < x.1 * x.2 := by
          rw [mul_comm]
          exact (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hpd
        have hmU : x.1 * x.2 ≤ U := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hkU
        have hkU' : x.2 ≤ U := le_trans hkU (Nat.div_le_self U x.1)
        simp only [P2, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, hkU'⟩⟩, hpm, hmU⟩, hd2, hkD⟩
    rw [hbij2]
    dsimp only [S2]
    rw [← Finset.sum_sigma' (f := fun _ k ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_Icc] at hd
    have hD_le_div : D ≤ U / d := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_
      have hsq : D ^ 2 ≤ U := Nat.sqrt_le' U
      nlinarith
    have hp_le_div : p / d ≤ U / d := Nat.div_le_div_right hpU
    exact psi_Ioc_sub (max_le hD_le_div hp_le_div)
  have hsum3 : (∑ dk ∈ P3, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ)) := by
    set S3 := (Finset.Icc 2 D).sigma (fun k ↦ Finset.Ioc (p / k) (U / k))
    have hbij3 : (∑ dk ∈ P3, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S3, ArithmeticFunction.vonMangoldt x.1 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.2, dk.1⟩)
        (fun x _ ↦ (x.2, x.1))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P3, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨_, _⟩, ⟨hk2, _⟩⟩, hpm, hmU⟩, hkD⟩
        have hpk : p / dk.2 < dk.1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < dk.2)).mpr hpm
        have hkU : dk.1 ≤ U / dk.2 := (Nat.le_div_iff_mul_le (by omega : 0 < dk.2)).mpr hmU
        simp only [S3, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hk2, hkD⟩, ⟨hpk, hkU⟩⟩
      · simp only [S3, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hk2, hkD⟩, ⟨hpk, hdU⟩⟩
        have hpm : p < x.2 * x.1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < x.1)).mp hpk
        have hmU : x.2 * x.1 ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hdU
        have hd_pos : 1 ≤ x.2 := by
          by_contra h0
          have : x.2 = 0 := by omega
          rw [this, zero_mul] at hpm
          omega
        have hdU' : x.2 ≤ U := le_trans hdU (Nat.div_le_self U x.1)
        simp only [P3, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨⟨hd_pos, hdU'⟩, ⟨hk2, by omega⟩⟩, hpm, hmU⟩, hkD⟩
    rw [hbij3]
    dsimp only [S3]
    rw [← Finset.sum_sigma' (f := fun k _ ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_comm]
    congr 1
    exact_mod_cast Nat.cast_sub (Nat.div_le_div_right hpU)
  rw [hsum1, hsum2, hsum3]
  ring

/-- **T45b (Exact Counterexample Interval Symmetric Hyperbola Identity for Every `n : ℕ`)**:
For every `n : ℕ`, `Nat.sqrt (counterexampleUpper n) ≤ nthPrime n` holds unconditionally (even at
`n = 0`, `p_0 = 2, U = 5, Nat.sqrt 5 = 2`), so `sum_log_Ioc_eq_dirichlet_hyperbola_psi` applies to
`counterexampleInterval n = Finset.Ioc (nthPrime n) (counterexampleUpper n)` for all `n : ℕ`! -/
theorem counterexample_dirichlet_hyperbola_psi (n : ℕ) :
    (∑ m ∈ counterexampleInterval n, Real.log (m : ℝ)) =
      (Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ)) +
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        (Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
          Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ))) +
      (∑ k ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ArithmeticFunction.vonMangoldt k *
          (((counterexampleUpper n / k : ℕ) : ℝ) - ((nthPrime n / k : ℕ) : ℝ))) := by
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hp1 : 1 ≤ nthPrime n := by omega
  have hpU : nthPrime n ≤ counterexampleUpper n := by
    rw [counterexampleUpper_eq]
    omega
  have hDp : Nat.sqrt (counterexampleUpper n) ≤ nthPrime n := by
    have hU_lt : counterexampleUpper n < (nthPrime n + 1) ^ 2 := by
      have hU_eq : counterexampleUpper n = nthPrime n + 1 + Nat.sqrt (4 * nthPrime n) := by
        rw [counterexampleUpper_eq, floor_two_mul_sqrt_eq_natSqrt_four_mul]
      have hsqrt_le : Nat.sqrt (4 * nthPrime n) ≤ 2 * nthPrime n := by
        have hlt : Nat.sqrt (4 * nthPrime n) < 2 * nthPrime n + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
        omega
      rw [hU_eq]
      nlinarith
    have hlt : Nat.sqrt (counterexampleUpper n) < nthPrime n + 1 := Nat.sqrt_lt'.mpr hU_lt
    omega
  exact sum_log_Ioc_eq_dirichlet_hyperbola_psi hp1 hpU hDp

private lemma psi_sub_psi_le_two_log_sq_of_counterexample {n : ℕ} (hnot : ¬ AndricaAt n) :
    Chebyshev.psi (counterexampleUpper n : ℝ) - Chebyshev.psi (nthPrime n : ℝ) ≤
      2 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 := by
  set a : ℝ := (nthPrime n : ℝ)
  set b : ℝ := (counterexampleUpper n : ℝ)
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have ha2 : 2 ≤ a := show (2 : ℝ) ≤ (nthPrime n : ℝ) from by exact_mod_cast hp2
  have ha_pos : 0 < a := by linarith
  have hp_le_U : nthPrime n ≤ counterexampleUpper n := by
    rw [counterexampleUpper_eq]
    omega
  have hab : a ≤ b := show (nthPrime n : ℝ) ≤ (counterexampleUpper n : ℝ) from by exact_mod_cast hp_le_U
  have hb_pos : 0 < b := by linarith
  have hb2 : 2 ≤ b := ha2.trans hab
  have hno_primes : Chebyshev.theta b = Chebyshev.theta a := by
    have hnot_lt : ¬ Chebyshev.theta a < Chebyshev.theta ((Real.sqrt a + 1) ^ 2) := by
      intro hlt
      exact hnot ((andricaAt_iff_theta_lt_sq n).mpr hlt)
    have hfloor : Chebyshev.theta ((Real.sqrt a + 1) ^ 2) = Chebyshev.theta b := by
      rw [Chebyshev.theta_eq_theta_coe_floor]
      rfl
    have hle1 : Chebyshev.theta b ≤ Chebyshev.theta a := by
      rw [← hfloor]
      exact not_lt.mp hnot_lt
    have hle2 : Chebyshev.theta a ≤ Chebyshev.theta b := Chebyshev.theta_mono hab
    linarith
  have hb_lt_sq : b < (Real.sqrt a + 1) ^ 2 := by
    have hle : b ≤ (Real.sqrt a + 1) ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp le_rfl
    have hne : b ≠ (Real.sqrt a + 1) ^ 2 :=
      natCast_ne_sqrt_prime_add_one_sq (nthPrime_prime n) (counterexampleUpper n)
    exact hle.lt_of_ne hne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  set N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNa : ⌊Real.log a / Real.log 2⌋₊ ≤ N := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log ha_pos hab) hlog2_pos.le
  have hpsi_b :
      Chebyshev.psi b = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hb_pos.le le_rfl
  have hpsi_a :
      Chebyshev.psi a = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' ha_pos.le hNa
  have hN_ge : 1 ≤ N := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) hb2
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  rw [hpsi_b, hpsi_a, ← Finset.sum_sub_distrib, hIcc, Finset.sum_insert h1_not]
  have hterm1 :
      Chebyshev.theta (b ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) -
        Chebyshev.theta (a ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))) = 0 := by
    simp [hno_primes]
  rw [hterm1, zero_add]
  have hterm_le :
      ∀ k ∈ Finset.Icc 2 N,
        Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log b := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    set α : ℝ := (1 : ℝ) / (k : ℝ)
    have hα0 : 0 < α := by positivity
    have hα1 : α < 1 := by
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      dsimp [α]
      rw [div_lt_one (by linarith)]
      linarith
    have hdiff_le_one : b ^ α - a ^ α ≤ 1 := by
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · have hα_eq : α = 1 / 2 := by norm_num [α]
        rw [hα_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hsqrt_lt : Real.sqrt b < Real.sqrt a + 1 :=
          (Real.sqrt_lt' (by positivity)).mpr hb_lt_sq
        linarith
      · have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hα_third : α ≤ 1 / 3 := by
          dsimp [α]
          exact one_div_le_one_div_of_le (by norm_num) hk_real
        have hmvt : b ^ α - a ^ α ≤ α * a ^ (α - 1) * (b - a) :=
          rpow_sub_rpow_le_of_pos ha_pos hab hα0 hα1
        have ha_rpow_le : a ^ (α - 1) ≤ a ^ (-2 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hsqrt_ge_one : 1 ≤ Real.sqrt a := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith)
        have hba_le : b - a ≤ 3 * Real.sqrt a := by
          have hsq_eq : (Real.sqrt a + 1) ^ 2 = a + 2 * Real.sqrt a + 1 := by
            rw [add_sq, Real.sq_sqrt ha_pos.le]
            ring
          linarith
        have ha_neg_sixth : a ^ (-2 / 3 : ℝ) * a ^ (1 / 2 : ℝ) ≤ 1 := by
          rw [← Real.rpow_add ha_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        calc b ^ α - a ^ α
          ≤ α * a ^ (α - 1) * (b - a) := hmvt
        _ ≤ (1 / 3) * a ^ (-2 / 3 : ℝ) * (3 * Real.sqrt a) := by
            have h1 : α * a ^ (α - 1) ≤ (1 / 3) * a ^ (-2 / 3 : ℝ) :=
              mul_le_mul hα_third ha_rpow_le (by positivity) (by norm_num)
            exact mul_le_mul h1 hba_le (sub_nonneg.mpr hab) (by positivity)
        _ = a ^ (-2 / 3 : ℝ) * a ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            ring
        _ ≤ 1 := ha_neg_sixth
    have harpow_le : a ^ α ≤ b ^ α := Real.rpow_le_rpow ha_pos.le hab hα0.le
    have hfl_le : ⌊a ^ α⌋₊ ≤ ⌊b ^ α⌋₊ := Nat.floor_mono harpow_le
    have hfl_lt : ⌊b ^ α⌋₊ < ⌊a ^ α⌋₊ + 2 := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      have h1 : a ^ α < (⌊a ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (a ^ α)
      push_cast
      linarith
    have hfl_succ : ⌊b ^ α⌋₊ ≤ ⌊a ^ α⌋₊ + 1 := by omega
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
    have hsub :
        (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime ⊆
          (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hsdiff_sub :
        (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime ⊆
          Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊ := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      refine ⟨Nat.lt_of_not_le fun hle ↦ hp.2 ⟨⟨Nat.zero_le _, hle⟩, hp.1.2⟩, hp.1.1.2⟩
    have hpt_le :
        ∀ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime,
          Real.log (p : ℝ) ≤ Real.log b := by
      intro p hp
      have hp_mem := Finset.mem_Ioc.mp (hsdiff_sub hp)
      have hp_le_b : (p : ℝ) ≤ b := by
        have hp_fl : (p : ℝ) ≤ (⌊b ^ α⌋₊ : ℝ) := by exact_mod_cast hp_mem.2
        have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
        have hb_rpow : b ^ α ≤ b ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hα1.le
        simpa using hp_fl.trans (hfl_b.trans hb_rpow)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp_mem.1
        exact_mod_cast this
      exact Real.log_le_log hp_pos hp_le_b
    calc
      ∑ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
          (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime, Real.log b :=
          Finset.sum_le_sum hpt_le
      _ = (((Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊a ^ α⌋₊).filter Nat.Prime).card : ℝ) * Real.log b := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) * Real.log b := by
          refine mul_le_mul_of_nonneg_right ?_ hlogb_nonneg
          exact_mod_cast Finset.card_le_card hsdiff_sub
      _ ≤ 1 * Real.log b := by
          refine mul_le_mul_of_nonneg_right ?_ hlogb_nonneg
          have hcard : (Finset.Ioc ⌊a ^ α⌋₊ ⌊b ^ α⌋₊).card ≤ 1 := by
            rw [Nat.card_Ioc]
            omega
          exact_mod_cast hcard
      _ = Real.log b := one_mul _
  have hcard_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log b := by
    have hcardN : (Finset.Icc 2 N).card ≤ N := by
      rw [Nat.card_Icc]
      omega
    have hcard_real : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
    have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogb_nonneg hlog2_pos.le)
    have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hdiv_le : Real.log b / Real.log 2 ≤ 2 * Real.log b := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    exact hcard_real.trans (hN_real.trans hdiv_le)
  calc
    ∑ k ∈ Finset.Icc 2 N,
        (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
          Chebyshev.theta (a ^ ((1 : ℝ) / (k : ℝ))))
      ≤ ∑ _k ∈ Finset.Icc 2 N, Real.log b := Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc 2 N).card : ℝ) * Real.log b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log b) * Real.log b := mul_le_mul_of_nonneg_right hcard_le hlogb_nonneg
    _ = 2 * (Real.log b) ^ 2 := by ring

/-- **T45c (Endgame Gateway 3D — Symmetric Hyperbola `0.5 H`-Margin Criterion for `AndricaAt n`)**:
If `¬ AndricaAt n`, then `(nthPrime n, counterexampleUpper n]` contains no primes so
`ψ(U) - ψ(p_n) ≤ 2 * (log U)^2` (`psi_sub_psi_le_two_log_sq_of_primeFree`), while each integer quotient
difference satisfies `((U / k : ℕ) : ℝ) - ((p_n / k : ℕ) : ℝ) ≤ (andricaSpan n : ℝ) / (k : ℝ) + 1`
(summing the `+ 1` errors over `2 ≤ k ≤ D` to `Chebyshev.psi (D : ℝ) ≈ 0.5 H`), and
`∑_{m ∈ counterexampleInterval n} log m > H * log p_n`! -/
theorem andricaAt_of_symmetric_hyperbola_psi_bound {n : ℕ}
    (hbound :
      2 * (Real.log (counterexampleUpper n : ℝ)) ^ 2 +
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        (Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
          Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ))) +
      (andricaSpan n : ℝ) *
        (∑ k ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
          ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
      Chebyshev.psi (Nat.sqrt (counterexampleUpper n) : ℝ) ≤
        (andricaSpan n : ℝ) * Real.log (nthPrime n : ℝ)) :
    AndricaAt n := by
  by_contra hnot
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set D := Nat.sqrt U
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (nthPrime_prime n).pos
  have hcard : (counterexampleInterval n).card = H := by
    rw [card_counterexampleInterval]
    unfold H andricaSpan
    omega
  have hH_pos : 0 < H := by
    unfold H andricaSpan
    omega
  have hne : (counterexampleInterval n).Nonempty := Finset.card_pos.mp (hcard ▸ hH_pos)
  have hsum_gt : (H : ℝ) * Real.log (p : ℝ) <
      ∑ m ∈ counterexampleInterval n, Real.log (m : ℝ) := by
    have hconst : (H : ℝ) * Real.log (p : ℝ) =
        ∑ _m ∈ counterexampleInterval n, Real.log (p : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    refine Finset.sum_lt_sum_of_nonempty hne fun m hm ↦ ?_
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    exact Real.log_lt_log hp_pos (by exact_mod_cast hm.1)
  have hpsi_jump : Chebyshev.psi (U : ℝ) - Chebyshev.psi (p : ℝ) ≤ 2 * (Real.log (U : ℝ)) ^ 2 :=
    psi_sub_psi_le_two_log_sq_of_counterexample hnot
  have hU_eq : U = p + H := by
    dsimp [U, p, H]
    rw [counterexampleUpper_eq]
    unfold andricaSpan
    omega
  have hk_sum_le :
      (∑ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ))) ≤
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
        Chebyshev.psi (D : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ)) ≤
          (H : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            ArithmeticFunction.vonMangoldt k := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : 0 < k := by omega
      have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hU_div : ((U / k : ℕ) : ℝ) ≤ (U : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_real]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le U k : (U / k) * k ≤ U)
      have hp_div : (p : ℝ) / (k : ℝ) - 1 ≤ ((p / k : ℕ) : ℝ) := by
        have hdm : k * (p / k) + p % k = p := Nat.div_add_mod p k
        have hmod : p % k < k := Nat.mod_lt p hk_pos
        have hle_nat : p ≤ (p / k) * k + k := by nlinarith
        have hle_real : (p : ℝ) ≤ ((p / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast hle_nat
        rw [sub_le_iff_le_add, div_le_iff₀ hk_real]
        linarith
      have hdiff_le : ((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ) ≤ (H : ℝ) / (k : ℝ) + 1 := by
        have hUp : (U : ℝ) - (p : ℝ) = (H : ℝ) := by
          have : (U : ℝ) = (p : ℝ) + (H : ℝ) := by exact_mod_cast hU_eq
          linarith
        calc ((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ)
          ≤ (U : ℝ) / (k : ℝ) - ((p : ℝ) / (k : ℝ) - 1) := sub_le_sub hU_div hp_div
        _ = ((U : ℝ) - (p : ℝ)) / (k : ℝ) + 1 := by ring
        _ = (H : ℝ) / (k : ℝ) + 1 := by rw [hUp]
      have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
      calc ArithmeticFunction.vonMangoldt k * (((U / k : ℕ) : ℝ) - ((p / k : ℕ) : ℝ))
        ≤ ArithmeticFunction.vonMangoldt k * ((H : ℝ) / (k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hdiff_le hΛ
      _ = (H : ℝ) * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            ArithmeticFunction.vonMangoldt k := by ring
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hpsiD : (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k) ≤
        Chebyshev.psi (D : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢
      omega
    linarith
  have hid := counterexample_dirichlet_hyperbola_psi n
  linarith

end Andrica
