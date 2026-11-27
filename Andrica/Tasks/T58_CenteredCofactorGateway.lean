import Andrica.DirichletHyperbola
import Andrica.ZeroBridgeDischarge
import Andrica.QuarterLineResidue
import Andrica.QuarterLineExplicit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Task `T58` — Stage II Prong 3 γ-Free Symmetric Hyperbola Cancellation & Centered Cofactor Gateway

Isolated Neon proof task (`Andrica/Tasks/T58_CenteredCofactorGateway.lean`).
Applies our exact symmetric Dirichlet hyperbola identity `sum_log_Ioc_eq_dirichlet_hyperbola_psi`
(`Andrica/DirichletHyperbola.lean`) on the long interval `[1, D ^ 2]` (`p = 1`, `U = D ^ 2`) together
with `exists_perronPsiLogSqBound` (`Andrica/ZeroBridgeDischarge.lean`) to prove the **Euler-constant-free
Mertens + Harmonic identity**:
  `|(∑_{k=2}^D Λ(k)/k) + (∑_{d=2}^D 1/d) - (2 * log D - 1)| ≤ C_M * (log D)^2 / √D`,
and substitutes it into `andricaAt_of_symmetric_hyperbola_psi_bound` (`T45c`) so BOTH `H * log p_n` and
Euler's constant `γ` cancel algebraically without ever defining `γ`, reducing `AndricaAt n` (`n ≥ N₀`)
to the **centered cofactor fluctuation bound**:
  `∑_{d=2}^D ((ψ(U/d) - ψ(max D (p_n/d))) - H / d) ≤ (2 / 5) * H`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-! ### Private Helpers for `T58.2` -/

private lemma psi_Ioc_sub' {a b : ℕ} (hab : a ≤ b) :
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

private lemma sum_log_Ioc_one_sq_hyperbola {D : ℕ} (hD : 2 ≤ D) :
    (∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) =
      (∑ k ∈ Finset.Icc 2 D,
        ArithmeticFunction.vonMangoldt k * ((D ^ 2 / k : ℕ) : ℝ)) +
      (∑ d ∈ Finset.Icc 1 D,
        (Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - Chebyshev.psi (D : ℝ))) := by
  set U := D ^ 2
  have hD_le_U : D ≤ U := by
    dsimp [U]
    nlinarith
  have hlog_eq :
      (∑ m ∈ Finset.Ioc 1 U, Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ioc 1 U, ∑ k ∈ m.divisors.filter (fun k ↦ 2 ≤ k),
          ArithmeticFunction.vonMangoldt k := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← ArithmeticFunction.vonMangoldt_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not m.divisors (fun k ↦ 2 ≤ k)
      (fun k ↦ ArithmeticFunction.vonMangoldt k)
    have hzero :
        (∑ k ∈ m.divisors.filter (fun k ↦ ¬ 2 ≤ k), ArithmeticFunction.vonMangoldt k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hk
      have hk_pos : 0 < k :=
        Nat.pos_of_dvd_of_pos hk.1.1 (lt_of_le_of_lt (by omega) (Finset.mem_Ioc.mp hm).1)
      have hk1 : k = 1 := by omega
      rw [hk1, ArithmeticFunction.vonMangoldt_apply_one]
    linarith
  rw [hlog_eq, Finset.sum_sigma']
  set S0 := (Finset.Ioc 1 U).sigma (fun m ↦ m.divisors.filter (fun k ↦ 2 ≤ k))
  set Pairs := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 2 U)).filter
    (fun dk : ℕ × ℕ ↦ dk.1 * dk.2 ≤ U)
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
      rcases hx with ⟨⟨hm1, hmU⟩, ⟨hk_dvd, _⟩, hk2⟩
      have hk_pos : 0 < x.2 := by omega
      have hmul : (x.1 / x.2) * x.2 = x.1 := Nat.div_mul_cancel hk_dvd
      have hk_le_m : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hk_dvd
      have hd_pos : 0 < x.1 / x.2 := Nat.div_pos hk_le_m hk_pos
      have hd_le_m : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hk2, by omega⟩⟩, ?_⟩
      rw [hmul]
      exact hmU
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      rcases hdk with ⟨⟨⟨hd1, _⟩, ⟨hk2, _⟩⟩, hmU⟩
      simp only [S0, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
      have hgt1 : 1 < dk.1 * dk.2 := by nlinarith
      refine ⟨⟨hgt1, hmU⟩, ⟨dvd_mul_left dk.2 dk.1, by omega⟩, hk2⟩
    · simp only [S0, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      ext <;> simp [Nat.div_mul_cancel hx.2.1.1]
    · simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      ext <;> simp [Nat.mul_div_cancel _ (by omega : 0 < dk.2)]
  rw [hbij_pairs]
  set P_lo := Pairs.filter (fun dk : ℕ × ℕ ↦ dk.2 ≤ D)
  set P_hi := Pairs.filter (fun dk : ℕ × ℕ ↦ D < dk.2)
  have hP_union : Pairs = P_lo ∪ P_hi := by
    ext dk
    simp only [Finset.mem_union, P_lo, P_hi, Finset.mem_filter]
    constructor
    · intro h
      rcases le_or_gt dk.2 D with hkD | hkD
      · exact Or.inl ⟨h, hkD⟩
      · exact Or.inr ⟨h, hkD⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]
    intro dk h1 h2
    simp only [P_lo, P_hi, Finset.mem_filter] at h1 h2
    omega
  rw [hP_union, Finset.sum_union hdisj]
  have hsum_lo : (∑ dk ∈ P_lo, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k * ((U / k : ℕ) : ℝ) := by
    set S_lo := (Finset.Icc 2 D).sigma (fun k ↦ Finset.Icc 1 (U / k))
    have hbij_lo : (∑ dk ∈ P_lo, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S_lo, ArithmeticFunction.vonMangoldt x.1 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.2, dk.1⟩)
        (fun x _ ↦ (x.2, x.1))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_lo, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨hd1, _⟩, ⟨hk2, _⟩⟩, hmU⟩, hkD⟩
        have hdU : dk.1 ≤ U / dk.2 := (Nat.le_div_iff_mul_le (by omega : 0 < dk.2)).mpr hmU
        simp only [S_lo, Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hk2, hkD⟩, ⟨hd1, hdU⟩⟩
      · simp only [S_lo, Finset.mem_sigma, Finset.mem_Icc] at hx
        rcases hx with ⟨⟨hk2, hkD⟩, ⟨hd1, hdU⟩⟩
        have hmU : x.2 * x.1 ≤ U := (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hdU
        have hdU' : x.2 ≤ U := le_trans hdU (Nat.div_le_self U x.1)
        simp only [P_lo, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, hdU'⟩, ⟨hk2, hkD.trans hD_le_U⟩⟩, hmU⟩, hkD⟩
    rw [hbij_lo]
    dsimp only [S_lo]
    rw [← Finset.sum_sigma' (f := fun k _ ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, mul_comm]
    simp
  have hsum_hi : (∑ dk ∈ P_hi, ArithmeticFunction.vonMangoldt dk.2) =
      ∑ d ∈ Finset.Icc 1 D, (Chebyshev.psi ((U / d : ℕ) : ℝ) - Chebyshev.psi (D : ℝ)) := by
    set S_hi := (Finset.Icc 1 D).sigma (fun d ↦ Finset.Ioc D (U / d))
    have hbij_hi : (∑ dk ∈ P_hi, ArithmeticFunction.vonMangoldt dk.2) =
        ∑ x ∈ S_hi, ArithmeticFunction.vonMangoldt x.2 := by
      refine Finset.sum_bij'
        (fun dk _ ↦ ⟨dk.1, dk.2⟩)
        (fun x _ ↦ (x.1, x.2))
        (fun dk hdk ↦ ?_)
        (fun x hx ↦ ?_)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl)
      · simp only [P_hi, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc] at hdk
        rcases hdk with ⟨⟨⟨⟨hd1, _⟩, ⟨_, _⟩⟩, hmU⟩, hkD⟩
        have hdD : dk.1 ≤ D := by
          by_contra hgt
          have h1 : D + 1 ≤ dk.1 := by omega
          have h2 : D + 1 ≤ dk.2 := by omega
          have hmul : (D + 1) ^ 2 ≤ dk.1 * dk.2 := by nlinarith
          have hU_lt : U < (D + 1) ^ 2 := by dsimp [U]; nlinarith
          omega
        have hkU : dk.2 ≤ U / dk.1 := by
          refine (Nat.le_div_iff_mul_le (by omega : 0 < dk.1)).mpr ?_
          rw [mul_comm]
          exact hmU
        simp only [S_hi, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
        exact ⟨⟨hd1, hdD⟩, ⟨hkD, hkU⟩⟩
      · simp only [S_hi, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
        rcases hx with ⟨⟨hd1, hdD⟩, ⟨hkD, hkU⟩⟩
        have hmU : x.1 * x.2 ≤ U := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hkU
        have hkU' : x.2 ≤ U := le_trans hkU (Nat.div_le_self U x.1)
        simp only [P_hi, Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, hdD.trans hD_le_U⟩, ⟨by omega, hkU'⟩⟩, hmU⟩, hkD⟩
    rw [hbij_hi]
    dsimp only [S_hi]
    rw [← Finset.sum_sigma' (f := fun _ k ↦ ArithmeticFunction.vonMangoldt k)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_Icc] at hd
    have hD_le_div : D ≤ U / d := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_
      dsimp [U]
      nlinarith
    exact psi_Ioc_sub' hD_le_div
  rw [hsum_lo, hsum_hi]

private lemma sum_inv_sqrt_Icc_le (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
  induction D with
  | zero =>
    simp
  | succ D ih =>
    have hIcc : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (D + 1 : ℕ) ∉ Finset.Icc 1 D := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by linarith
    have hsqrt_pos : 0 < Real.sqrt ((D : ℝ) + 1) := Real.sqrt_pos.mpr hD1_pos
    have hsq :
        (2 * Real.sqrt (D : ℝ) * Real.sqrt ((D : ℝ) + 1)) ^ 2 ≤ (2 * (D : ℝ) + 1) ^ 2 := by
      calc (2 * Real.sqrt (D : ℝ) * Real.sqrt ((D : ℝ) + 1)) ^ 2
          = 4 * (Real.sqrt (D : ℝ)) ^ 2 * (Real.sqrt ((D : ℝ) + 1)) ^ 2 := by ring
        _ = 4 * (D : ℝ) * ((D : ℝ) + 1) := by
            rw [Real.sq_sqrt hD_nn, Real.sq_sqrt hD1_pos.le]
        _ ≤ (2 * (D : ℝ) + 1) ^ 2 := by nlinarith
    have hprod_le : 2 * Real.sqrt (D : ℝ) * Real.sqrt ((D : ℝ) + 1) ≤ 2 * (D : ℝ) + 1 := by
      nlinarith [Real.sqrt_nonneg (D : ℝ), hsqrt_pos]
    have hstep : 1 / Real.sqrt ((D : ℝ) + 1) + 2 * Real.sqrt (D : ℝ) ≤ 2 * Real.sqrt ((D : ℝ) + 1) := by
      refine le_of_mul_le_mul_right ?_ hsqrt_pos
      calc (1 / Real.sqrt ((D : ℝ) + 1) + 2 * Real.sqrt (D : ℝ)) * Real.sqrt ((D : ℝ) + 1)
          = 1 + 2 * Real.sqrt (D : ℝ) * Real.sqrt ((D : ℝ) + 1) := by
              field_simp [hsqrt_pos.ne']
        _ ≤ 1 + (2 * (D : ℝ) + 1) := by linarith
        _ = 2 * ((D : ℝ) + 1) := by ring
        _ = 2 * (Real.sqrt ((D : ℝ) + 1)) ^ 2 := by rw [Real.sq_sqrt hD1_pos.le]
        _ = (2 * Real.sqrt ((D : ℝ) + 1)) * Real.sqrt ((D : ℝ) + 1) := by ring
    push_cast
    linarith

/-! ### Private Helpers for `T58.3` (`|ψ x - x| ≤ A * √x * (log x)^2` under `RiemannHypothesis` Alone) -/

private noncomputable def myDiffKernel (a b : ℝ) (s : ℂ) : ℂ :=
  ((b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)) / (s * (s + 1))

private lemma differentiableOn_myDiffKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (myDiffKernel a b) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_re : (0 : ℝ) < s.re := hs
  have hs0 : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs_re; linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have hre : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  have hden_ne : s * (s + 1) ≠ 0 := mul_ne_zero hs0 hs1
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (b : ℂ) ^ (z + 1) - (a : ℂ) ^ (z + 1)) s :=
    ((differentiableAt_id.add_const 1).const_cpow (Or.inl hb_ne)).sub
      ((differentiableAt_id.add_const 1).const_cpow (Or.inl ha_ne))
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  exact (hnum.div hden hden_ne).differentiableWithinAt

private lemma norm_myDiffKernel_strip_le {a b x : ℝ} (hx : 1 ≤ x) (ha : 0 < a) (hab : a ≤ b)
    (hbx : b ≤ 2 * x) {s : ℂ} (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖myDiffKernel a b s‖ ≤ 1024 * x ^ 3 / (1 + |s.im|) ^ 2 := by
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs1; linarith
  have h2x_ge1 : 1 ≤ 2 * x := by linarith
  have hnum : ‖(b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)‖ ≤ 16 * x ^ 3 := by
    have hpow : b ^ (s.re + 1) ≤ 8 * x ^ 3 := by
      calc b ^ (s.re + 1)
          ≤ (2 * x) ^ (s.re + 1) := Real.rpow_le_rpow (by linarith) hbx (by linarith)
        _ ≤ (2 * x) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2x_ge1 (by linarith)
        _ = (2 * x) ^ 3 := by norm_cast
        _ = 8 * x ^ 3 := by ring
    calc ‖(b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)‖
        ≤ ‖(b : ℂ) ^ (s + 1)‖ + ‖(a : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
      _ = b ^ (s.re + 1) + a ^ (s.re + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos ha, Complex.add_re, Complex.one_re]
      _ ≤ b ^ (s.re + 1) + b ^ (s.re + 1) := by gcongr
      _ = 2 * b ^ (s.re + 1) := by ring
      _ ≤ 2 * (8 * x ^ 3) := by linarith
      _ = 16 * x ^ 3 := by ring
  have hden_ge : ‖s‖ ^ 2 ≤ ‖s * (s + 1)‖ := by
    have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left hs_le_s1 (norm_nonneg s)
  have him_sq : (1 + |s.im|) ^ 2 ≤ 32 * ‖s‖ ^ 2 := by
    have hnorm_sq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : 1 ≤ 16 * s.re ^ 2 := by nlinarith
    have h2 : 2 * |s.im| ≤ 1 + s.im ^ 2 := by
      have hsq : |s.im| ^ 2 = s.im ^ 2 := sq_abs s.im
      nlinarith [sq_nonneg (|s.im| - 1)]
    have h3 : (1 + |s.im|) ^ 2 = 1 + 2 * |s.im| + |s.im| ^ 2 := by ring
    rw [sq_abs] at h3
    rw [hnorm_sq]
    nlinarith
  have hs_norm_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  have h1s_pos : 0 < (1 + |s.im|) ^ 2 := by positivity
  dsimp [myDiffKernel]
  rw [norm_div]
  calc ‖(b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)‖ / ‖s * (s + 1)‖
      ≤ (16 * x ^ 3) / ‖s * (s + 1)‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ (16 * x ^ 3) / ‖s‖ ^ 2 := div_le_div_of_nonneg_left (by positivity) hs_norm_pos hden_ge
    _ ≤ (16 * x ^ 3) * (32 / (1 + |s.im|) ^ 2) := by
        have hinv : 1 / ‖s‖ ^ 2 ≤ 32 / (1 + |s.im|) ^ 2 := by
          rw [div_le_div_iff₀ hs_norm_pos h1s_pos]
          linarith
        calc (16 * x ^ 3) / ‖s‖ ^ 2 = (16 * x ^ 3) * (1 / ‖s‖ ^ 2) := by ring
          _ ≤ (16 * x ^ 3) * (32 / (1 + |s.im|) ^ 2) := by gcongr
    _ = 512 * x ^ 3 / (1 + |s.im|) ^ 2 := by ring
    _ ≤ 1024 * x ^ 3 / (1 + |s.im|) ^ 2 := by gcongr; norm_num

private lemma list_prod_sub_ne_zero' (L : List ℂ) (w : ℂ) (hw : ∀ ρ ∈ L, w - ρ ≠ 0) :
    (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (hw ρ (List.mem_cons_self ..))
      (ih fun r hr ↦ hw r (List.mem_cons_of_mem ρ hr))

private lemma real_log_add_five_le_eight_rpow' (r : ℝ) (hr : 0 ≤ r) :
    Real.log (5 + r) ≤ 8 * (1 + r) ^ (1 / 4 : ℝ) := by
  have h5r : 0 < 5 + r := by linarith
  have h1 : Real.log (5 + r) = 4 * Real.log ((5 + r) ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow h5r]; ring
  have h2 : Real.log ((5 + r) ^ (1 / 4 : ℝ)) ≤ (5 + r) ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h5r _)
  have h3 : (5 + r) ^ (1 / 4 : ℝ) ≤ (16 * (1 + r)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow h5r.le (by linarith) (by norm_num)
  have h4 : (16 * (1 + r)) ^ (1 / 4 : ℝ) = 2 * (1 + r) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith),
      show (16 : ℝ) ^ (1 / 4 : ℝ) = 2 by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num]
  linarith

private lemma integral_Ioi_one_add_rpow_neg_seven_fourths' {T' : ℝ} (hT' : 0 ≤ T') :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(7 / 4 : ℝ))) (Set.Ioi T') ∧
      (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) = (4 / 3 : ℝ) * (1 + T') ^ (-(3 / 4 : ℝ)) := by
  let F : ℝ → ℝ := fun t ↦ -(4 / 3 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ))
  have hderiv : ∀ t ∈ Set.Ici T', HasDerivAt F ((1 + t) ^ (-(7 / 4 : ℝ))) t := by
    intro t ht
    have h1t_pos : 0 < 1 + t := by linarith [show T' ≤ t from ht]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-(3 / 4 : ℝ)))
        (1 * (-(3 / 4 : ℝ)) * (1 + t) ^ (-(3 / 4 : ℝ) - 1)) t :=
      HasDerivAt.rpow_const hlin (Or.inl h1t_pos.ne')
    refine (hrpow.const_mul (-(4 / 3 : ℝ))).congr_deriv ?_
    rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]
    ring
  have hnonneg : ∀ t ∈ Set.Ioi T', 0 ≤ (1 + t) ^ (-(7 / 4 : ℝ)) := fun t ht ↦
    Real.rpow_nonneg (by linarith [show T' < t from ht]) _
  have htendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -(4 / 3 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ)))
        Filter.atTop (nhds (-(4 / 3 : ℝ) * 0)) :=
      tendsto_const_nhds.mul h0
    simpa [F, mul_zero] using h1
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  dsimp [F]
  ring

private lemma integrable_smoothedPerron_one_re2' {C₁ : ℝ}
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hC₁ : 0 < C₁) {y : ℝ} (hy : 1 ≤ y) :
    MeasureTheory.Integrable (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hy_pos : 0 < y := by linarith
  have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this
  have hs1_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this; norm_num at this
  have hlog_re2_cont :
      Continuous (fun t : ℝ ↦
        -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s; exact logDeriv_apply _ s
    have hnum : Continuous (fun t : ℝ ↦
        deriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL 1 _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
        fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL 1).continuous.comp hs_cont
    rw [hld_eq]
    refine (hnum.div hden fun t ↦ ?_).neg
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 1 ≤ s.re := by simp [s]
    have hs1 : s ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this
    unfold entireL
    simp only [↓reduceIte]
    dsimp [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero_of_ne hs1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hs1) hs_re)
  have hpow_cont : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    Continuous.const_cpow (hs_cont.add continuous_const)
      (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
  have hden_cont : Continuous (fun t : ℝ ↦
      ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    hs_cont.mul (hs_cont.add continuous_const)
  have hcont : Continuous (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    hlog_re2_cont.mul (hpow_cont.div₀ hden_cont fun t ↦ mul_ne_zero (hs_ne t) (hs1_ne t))
  have hint_rpow74 : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (7 / 4 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine (hint_rpow74.const_mul (16 * C₁ * y ^ 3)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp [smoothedPerronIntegrand]
  rw [norm_mul, norm_neg, norm_div]
  have hld := hVert2 t
  have hlog_bnd : Real.log (5 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 4 : ℝ) :=
    real_log_add_five_le_eight_rpow' |t| (abs_nonneg t)
  have hnum_norm : ‖(y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ = y ^ 3 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
    have hre : (((2 : ℂ) + (t : ℂ) * Complex.I) + 1).re = 3 := by simp; norm_num
    rw [hre]; norm_cast
  have hden_ge : (1 + |t|) ^ 2 ≤ 2 * ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
      (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ := by
    have hs_sq : (1 + |t|) ^ 2 ≤ 2 * ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
      have hnorm_sq : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = 4 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [sq_nonneg (|t| - 1)]
      have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
      rw [sq_abs] at h3
      rw [hnorm_sq]
      linarith
    have hs_le_s1 : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ≤
        ‖((2 : ℂ) + (t : ℂ) * Complex.I) + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; norm_num
    rw [norm_mul]
    nlinarith [norm_nonneg ((2 : ℂ) + (t : ℂ) * Complex.I)]
  have h1t_pos : 0 < 1 + |t| := by positivity
  have hden_pos : 0 < ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
      (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (hs_ne t) (hs1_ne t))
  have hinv_le : y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
      (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤ 2 * y ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg h1t_pos.le, Real.rpow_two]
    have h1 : 1 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤ 2 * ((1 + |t|) ^ 2)⁻¹ := by
      rw [one_div, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hden_pos]
      have : 1 ≤ 2 * ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ / (1 + |t|) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc (1 : ℝ) ≤ _ := this
        _ = _ := by ring
    calc y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖
        = y ^ 3 * (1 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖) := by ring
      _ ≤ y ^ 3 * (2 * ((1 + |t|) ^ 2)⁻¹) := by gcongr
      _ = 2 * y ^ 3 * ((1 + |t|) ^ 2)⁻¹ := by ring
  rw [hnum_norm]
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        (y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖)
      ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (2 * y ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
        mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_bnd hC₁.le)) hinv_le
          (by positivity) (by positivity)
    _ = (16 * C₁ * y ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
    _ = (16 * C₁ * y ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add h1t_pos]; norm_num

private lemma integral_inv_one_add_abs_eq' {X : ℝ} (hX : 0 ≤ X) :
    ∫ t : ℝ in (-X)..X, (1 + |t|)⁻¹ = 2 * Real.log (1 + X) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|)⁻¹) := by
    refine Continuous.inv₀ (continuous_const.add continuous_abs) fun t ↦ ?_
    exact (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne'
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 + |t|)⁻¹) MeasureTheory.volume (-X) 0 :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 + |t|)⁻¹) MeasureTheory.volume 0 X :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : ∫ t : ℝ in (-X)..0, (1 + |t|)⁻¹ = ∫ t : ℝ in 0..X, (1 + |t|)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ (1 + |t|)⁻¹) (a := -X) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at hcomp
    exact hcomp
  rw [hneg, ← two_mul]
  congr 1
  have hcongr : ∫ t : ℝ in 0..X, (1 + |t|)⁻¹ = ∫ t : ℝ in 0..X, (t + 1)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX] at ht
    rw [abs_of_nonneg ht.1, add_comm 1 t]
  rw [hcongr, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u⁻¹) 1]
  simp only [zero_add, add_comm X 1]
  rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]

private lemma intervalIntegral_rpow_neg_seven_fourths_le' {M T' : ℝ} (hM : 0 < M) (hMT : M ≤ T') :
    (∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ)) := by
  let F : ℝ → ℝ := fun y ↦ -(4 / 3 : ℝ) * y ^ (-(3 / 4 : ℝ))
  have hderiv : ∀ y ∈ Set.uIcc M T', HasDerivAt F (y ^ (-(7 / 4 : ℝ))) y := by
    intro y hy
    rw [Set.uIcc_of_le hMT] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hM hy.1
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (-(3 / 4 : ℝ)))
        (1 * (-(3 / 4 : ℝ)) * y ^ (-(3 / 4 : ℝ) - 1)) y :=
      (hasDerivAt_id y).rpow_const (Or.inl hy_pos.ne')
    refine (hrpow.const_mul (-(4 / 3 : ℝ))).congr_deriv ?_
    rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(7 / 4 : ℝ))) MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl ?_
    rw [Set.uIcc_of_le hMT] at hy
    exact (lt_of_lt_of_le hM hy.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hT_nonneg : 0 ≤ (4 / 3 : ℝ) * T' ^ (-(3 / 4 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  linarith

private lemma sum_Ico_telescope' (g : ℕ → ℝ) {K N : ℕ} (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), (g (j - 1) - g j) = g K - g N := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_inv_add_one_le' (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / ((j : ℝ) + 1)) ≤ 1 + Real.log ((K : ℝ) + 1) := by
  rw [Finset.sum_range_succ' (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) K]
  simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
  rw [add_comm]
  refine add_le_add le_rfl ?_
  have hterm : ∀ j ∈ Finset.range K,
      ((1 : ℝ) / (((j : ℝ) + 1) + 1)) ≤ Real.log (((j : ℝ) + 1) + 1) - Real.log ((j : ℝ) + 1) := by
    intro j _
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj1_pos : (0 : ℝ) < ((j : ℝ) + 1) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne', inv_div] at hlog
    have hid : 1 - ((j : ℝ) + 1) / (((j : ℝ) + 1) + 1) = 1 / (((j : ℝ) + 1) + 1) := by
      field_simp [hj1_pos.ne']
      ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  have htele :
      ∑ j ∈ Finset.range K, (Real.log (((j : ℝ) + 1) + 1) - Real.log ((j : ℝ) + 1)) =
        Real.log ((K : ℝ) + 1) - Real.log ((0 : ℝ) + 1) := by
    have heq := Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) K
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using heq
  rw [htele, zero_add, Real.log_one, sub_zero] at hsum
  exact hsum

private lemma sum_inv_sq_le' {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), ((1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hterm : ∀ j ∈ Finset.Ico (K + 1) (N + 1),
      ((1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans (Nat.succ_le_succ hK) (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    rw [hcast]
    have hsub_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hid : 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
      field_simp [hsub_pos.ne', hj_pos.ne']
      ring
    rw [hid]
    have hden : ((j : ℝ) - 1) * (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden
  have hsum := Finset.sum_le_sum hterm
  rw [sum_Ico_telescope' (fun n ↦ (1 : ℝ) / (n : ℝ)) hKN] at hsum
  have hN_nonneg : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  linarith

private lemma sum_rpow_neg_three_halves_le' {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hterm : ∀ j ∈ Finset.Ico (K + 1) (N + 1),
      (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 * ((j - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans (Nat.succ_le_succ hK) (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    set u : ℝ := Real.sqrt ((j - 1 : ℕ) : ℝ)
    set v : ℝ := Real.sqrt (j : ℝ)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hj1_pos
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hj_pos
    have hu_sq : u ^ 2 = (j : ℝ) - 1 := by
      rw [Real.sq_sqrt hj1_pos.le, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hv_sq : v ^ 2 = (j : ℝ) := Real.sq_sqrt hj_pos.le
    have huv_diff : (v - u) * (v + u) = 1 := by linarith
    have hu_lt_v : u < v := by
      have : u ^ 2 < v ^ 2 := by linarith
      nlinarith
    have hu_rpow : ((j - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [Real.rpow_neg hj1_pos.le, ← Real.sqrt_eq_rpow]
    have hv_rpow : (j : ℝ) ^ (-(1 / 2 : ℝ)) = v⁻¹ := by
      rw [Real.rpow_neg hj_pos.le, ← Real.sqrt_eq_rpow]
    have hj_rpow : (j : ℝ) ^ (-(3 / 2 : ℝ)) = (v ^ 3)⁻¹ := by
      rw [Real.rpow_neg hj_pos.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
        Real.rpow_mul hj_pos.le, ← Real.sqrt_eq_rpow]
      norm_num
      rfl
    rw [hu_rpow, hv_rpow, hj_rpow]
    have hid : 2 * u⁻¹ - 2 * v⁻¹ = 2 / ((v + u) * u * v) := by
      have : v - u = 1 / (v + u) := by
        field_simp [(add_pos hv_pos hu_pos).ne']
        linarith
      field_simp [hu_pos.ne', hv_pos.ne', (add_pos hv_pos hu_pos).ne']
      linarith
    rw [hid, inv_eq_one_div]
    have h1 : 1 / (v ^ 3) = 2 / (2 * v ^ 3) := by ring
    rw [h1]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [sum_Ico_telescope' (fun n ↦ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) hKN] at hsum
  have hN_nonneg : 0 ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  linarith

private lemma myDiff_tail_bnd {C₁ x a b T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 250000 ≤ x) (ha : 0 < a) (hab : a ≤ b) (hbx : b ≤ 2 * x)
    (hT_le : x ^ (4 : ℕ) ≤ T')
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hHoriz : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ (4 : ℕ))) ^ 2 ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
          ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ (4 : ℕ))) ^ 2)
    (hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I))) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
            myDiffKernel a b ((u : ℂ) + (T' : ℂ) * Complex.I)) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            myDiffKernel a b ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 20000 * C₁ := by
  have hx_pos : 0 < x := by linarith
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity : (0 : ℝ) < x ^ (4 : ℕ)) hT_le
  have hlog6T_sq : (Real.log (6 + x ^ (4 : ℕ))) ^ 2 ≤ 28 * x ^ (4 : ℕ) := by
    have h6T_pos : 0 < 6 + x ^ (4 : ℕ) := by positivity
    have h1 : Real.log (6 + x ^ (4 : ℕ)) ≤ 2 * Real.sqrt (6 + x ^ (4 : ℕ)) := by
      have hl : Real.log (6 + x ^ (4 : ℕ)) = 2 * Real.log (Real.sqrt (6 + x ^ (4 : ℕ))) := by
        rw [Real.log_sqrt h6T_pos.le]; ring
      have h2 : Real.log (Real.sqrt (6 + x ^ (4 : ℕ))) ≤ Real.sqrt (6 + x ^ (4 : ℕ)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h6T_pos)
      linarith
    have hX4 : 6 ≤ x ^ (4 : ℕ) := by
      have h2 : 2 ≤ x := by linarith
      have hsq : 4 ≤ x ^ 2 := by nlinarith
      nlinarith
    have hlog_nn : 0 ≤ Real.log (6 + x ^ (4 : ℕ)) := Real.log_nonneg (by linarith)
    calc (Real.log (6 + x ^ (4 : ℕ))) ^ 2 ≤ (2 * Real.sqrt (6 + x ^ (4 : ℕ))) ^ 2 := by gcongr
      _ = 4 * (Real.sqrt (6 + x ^ (4 : ℕ))) ^ 2 := by ring
      _ = 4 * (6 + x ^ (4 : ℕ)) := by rw [Real.sq_sqrt h6T_pos.le]
      _ ≤ 4 * (7 * x ^ (4 : ℕ)) := by linarith
      _ = 28 * x ^ (4 : ℕ) := by ring
  have h_edge : ∀ s_im : ℝ, |s_im| = T' →
      (∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          C₁ * (Real.log (6 + x ^ (4 : ℕ))) ^ 2) →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
            myDiffKernel a b ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    intro s_im hs_im hld
    have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int_bnd :
        ‖∫ u : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
              myDiffKernel a b ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          (7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) fun u hu ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hu
        have hu1 : 1 / 4 ≤ u := hu.1.le
        have hu2 : u ≤ 2 := hu.2
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ C₁ * (28 * x ^ 4) :=
          (hld u hu1 hu2).trans (mul_le_mul_of_nonneg_left (by simpa using hlog6T_sq) hC₁.le)
        have hker := norm_myDiffKernel_strip_le (a := a) (b := b) (x := x)
          (s := (u : ℂ) + (s_im : ℂ) * Complex.I)
          (by linarith) ha hab hbx (by simp; linarith) (by simp; exact hu2)
        have him : ((u : ℂ) + (s_im : ℂ) * Complex.I).im = s_im := by simp
        rw [him, hs_im] at hker
        have hker' : ‖myDiffKernel a b ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            1024 * x ^ 3 / x ^ 8 := by
          refine hker.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
          have hT'x4 : x ^ 4 ≤ 1 + T' := by linarith
          calc x ^ 8 = (x ^ 4) ^ 2 := by ring
            _ ≤ (1 + T') ^ 2 := by gcongr
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ *
              ‖myDiffKernel a b ((u : ℂ) + (s_im : ℂ) * Complex.I)‖
            ≤ (C₁ * (28 * x ^ 4)) * (1024 * x ^ 3 / x ^ 8) :=
              mul_le_mul h1 hker' (norm_nonneg _) (by positivity)
          _ = C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8) := by ring
      · rw [show |(2 : ℝ) - 1 / 4| = 7 / 4 by norm_num]; ring
    rw [norm_mul, hnorm_pre]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have h28x : (28 : ℝ) * x ^ 4 * (1024 * x ^ 3 / x ^ 8) ≤ 1024 := by
      have h28 : 28 ≤ x := by linarith
      calc (28 : ℝ) * x ^ 4 * (1024 * x ^ 3 / x ^ 8)
          = 1024 * (28 / x) := by field_simp [hx_pos.ne']
        _ ≤ 1024 * 1 := by gcongr; rw [div_le_one hx_pos]; exact h28
        _ = 1024 := by ring
    calc (1 / (2 * Real.pi)) * ‖∫ u : ℝ in (1 / 4 : ℝ)..2, _‖
        ≤ (1 / 6) * ((7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8))) :=
          mul_le_mul hdiv_pi h_int_bnd (norm_nonneg _) (by positivity)
      _ = C₁ * (7 / 24 * (28 * x ^ 4 * (1024 * x ^ 3 / x ^ 8))) := by ring
      _ ≤ C₁ * (7 / 24 * 1024) := by gcongr
      _ ≤ 5000 * C₁ := by linarith
  have h_top := h_edge T' (abs_of_pos hT'_pos) fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).1
  have h_bot := h_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos])
    fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).2
  have h_tail :
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h_integrand_bnd : ∀ t : ℝ,
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          8192 * C₁ * x ^ 3 * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
      intro t
      rw [norm_mul, norm_neg]
      have h1 : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          8 * C₁ * (1 + |t|) ^ (1 / 4 : ℝ) := by
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |t|) := hVert2 t
          _ ≤ C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (real_log_add_five_le_eight_rpow' |t| (abs_nonneg t)) hC₁.le
          _ = 8 * C₁ * (1 + |t|) ^ (1 / 4 : ℝ) := by ring
      have h2 := norm_myDiffKernel_strip_le (a := a) (b := b) (x := x)
        (s := (2 : ℂ) + (t : ℂ) * Complex.I)
        (by linarith) ha hab hbx (by simp; norm_num) (by simp)
      have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him] at h2
      have h1t_pos : 0 < 1 + |t| := by positivity
      have h2' : ‖myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg h1t_pos.le, Real.rpow_two, ← div_eq_mul_inv]
        exact h2
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (8 * C₁ * (1 + |t|) ^ (1 / 4 : ℝ)) * (1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
            mul_le_mul h1 h2' (norm_nonneg _) (by positivity)
        _ = 8192 * C₁ * x ^ 3 * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
        _ = 8192 * C₁ * x ^ 3 * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add h1t_pos]; norm_num
    obtain ⟨hIoi74_int, hIoi74_val⟩ := integral_Ioi_one_add_rpow_neg_seven_fourths' hT'_pos.le
    have hIoi_rpow_le : (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * x ^ (-3 : ℝ) := by
      rw [hIoi74_val]
      have h1T' : x ^ 4 ≤ 1 + T' := by linarith
      have hpow_le : (1 + T') ^ (-(3 / 4 : ℝ)) ≤ (x ^ 4) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1T' (by norm_num)
      have hx_pow : (x ^ 4) ^ (-(3 / 4 : ℝ)) = x ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat]
        congr 1; norm_num
      rw [hx_pow] at hpow_le
      gcongr
    have hcompl_eq : (Set.Icc (-T') T')ᶜ = Set.Iio (-T') ∪ Set.Ioi T' := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro ht'; by_cases ht : -T' ≤ t; exact Or.inr (ht' ht); exact Or.inl (not_le.mp ht)
      · rintro (ht' | ht') ht; linarith; exact ht'
    have hdisj : Disjoint (Set.Iio (-T')) (Set.Ioi T') := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rw [Set.mem_Iio] at ht1; rw [Set.mem_Ioi] at ht2; linarith
    have hx3_cancel : x ^ 3 * x ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_natCast x 3, Nat.cast_ofNat, ← Real.rpow_add hx_pos]; norm_num
    have h_Ioi_tail :
        ‖∫ t : ℝ in Set.Ioi T',
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := hT'_pos.trans ht
        simpa [abs_of_pos ht_pos] using h_integrand_bnd t
      calc ‖∫ t : ℝ in Set.Ioi T', _‖
          ≤ ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hx3_cancel, mul_one]
    have h_Iio_tail :
        ‖∫ t : ℝ in Set.Iio (-T'),
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have himg_neg : Neg.neg '' Set.Ioi T' = Set.Iio (-T') := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨v, hv, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖) =
            ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                    ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
                  myDiffKernel a b ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (hT'_pos.trans ht)]
        simpa [ht_abs] using h_integrand_bnd (-t)
      calc ‖∫ t : ℝ in Set.Iio (-T'), _‖
          ≤ ∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ in Set.Ioi T', _ := hcov_neg
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.comp_neg.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hx3_cancel, mul_one]
    have h_total_tail :
        ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 22000 * C₁ := by
      rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hF₂_int.integrableOn hF₂_int.integrableOn]
      exact (norm_add_le _ _).trans (by linarith)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    rw [norm_mul, hnorm_pre]
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ, _‖
        ≤ (1 / 6) * (22000 * C₁) := mul_le_mul hdiv_pi h_total_tail (norm_nonneg _) (by positivity)
      _ ≤ 5000 * C₁ := by linarith
  have htri1 := norm_add_le
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
          myDiffKernel a b ((u : ℂ) + (T' : ℂ) * Complex.I)) -
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
          myDiffKernel a b ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)))
    ((1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)))
  have htri2 := norm_sub_le
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
          myDiffKernel a b ((u : ℂ) + (T' : ℂ) * Complex.I)))
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
          myDiffKernel a b ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)))
  linarith

private lemma myDiff_quarter_bnd {C₁ x a b T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 250000 ≤ x) (ha : 0 < a) (hb_eq : b = a + Real.sqrt x)
    (hbx : b ≤ 2 * x) (hT_le : x ^ (4 : ℕ) ≤ T')
    (hVert14 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hlog_re14_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc (-T') T')) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      300 * C₁ * Real.sqrt x * Real.sqrt x * (Real.log x) ^ 2 := by
  set h : ℝ := Real.sqrt x
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < h := Real.sqrt_pos.mpr hx_pos
  have hh500 : 500 ≤ h := by
    have : (500 : ℝ) ^ 2 ≤ x := by linarith
    simpa [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt this
  have hlogx_gt : 4.8 < Real.log x := by
    have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
    have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
      Real.le_log_of_pow_le (by norm_num) hpow
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_sq_ge1 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
  let M : ℝ := h
  have hM_ge4 : 4 ≤ M := by linarith
  have hM_pos : 0 < M := hsqrt_pos
  have hM_le_x : M ≤ x := by
    have hsq : h ^ 2 = x := Real.sq_sqrt hx_pos.le
    nlinarith
  have hM_le_T' : M ≤ T' := by
    have hx4 : x ≤ x ^ (4 : ℕ) := by
      have h2 : 2 ≤ x := by linarith
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
      nlinarith
    linarith
  let g : ℝ → ℂ := fun y ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
      myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hker_cont : Continuous (fun y : ℝ ↦
        myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      (differentiableOn_myDiffKernel ha (by linarith)).continuousOn.comp_continuous
        hs_cont fun y ↦ by simp
    exact hlog_re14_cont.mul hker_cont.continuousOn
  have hg_int_sub : ∀ c d : ℝ, -T' ≤ c → d ≤ T' → c ≤ d →
      IntervalIntegrable g MeasureTheory.volume c d := by
    intro c d hc hd hcd
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hcd]
    exact hg_cont.mono fun y hy ↦ ⟨by linarith [hc, hy.1], by linarith [hd, hy.2]⟩
  have hsplit1 : (∫ y : ℝ in (-T')..T', g y) =
      (∫ y : ℝ in (-T')..(-M), g y) + (∫ y : ℝ in (-M)..T', g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub (-T') (-M) le_rfl (by linarith) (by linarith))
      (hg_int_sub (-M) T' (by linarith) le_rfl (by linarith))).symm
  have hsplit2 : (∫ y : ℝ in (-M)..T', g y) =
      (∫ y : ℝ in (-M)..M, g y) + (∫ y : ℝ in M..T', g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub (-M) M (by linarith) (by linarith) (by linarith))
      (hg_int_sub M T' (by linarith) le_rfl hM_le_T')).symm
  have h2x_14 : (2 * x) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
    rw [Real.mul_rpow (by norm_num) hx_pos.le]
    exact mul_le_mul_of_nonneg_right h2_14 (Real.rpow_nonneg hx_pos.le _)
  have h2x_54 : (2 * x) ^ (5 / 4 : ℝ) ≤ 3 * x ^ (5 / 4 : ℝ) := by
    have h2_54 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 3 := by
      have hpow : ((2 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ 3 ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
    rw [Real.mul_rpow (by norm_num) hx_pos.le]
    exact mul_le_mul_of_nonneg_right h2_54 (Real.rpow_nonneg hx_pos.le _)
  have hx14_le_sqrt : x ^ (1 / 4 : ℝ) ≤ h := by
    dsimp [h]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlow : ‖∫ y : ℝ in (-M)..M, g y‖ ≤ 160 * C₁ * h * h * (Real.log x) ^ 2 := by
    let C_mid : ℝ := 20 * C₁ * h * x ^ (1 / 4 : ℝ) * Real.log x
    have hcont_inv : Continuous (fun y : ℝ ↦ (1 + |y|)⁻¹) := by
      refine Continuous.inv₀ (continuous_const.add continuous_abs) fun y ↦ ?_
      exact (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg y)).ne'
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := g) (by linarith : -M ≤ M)
    have h2 : ∫ y : ℝ in (-M)..M, ‖g y‖ ≤ ∫ y : ℝ in (-M)..M, C_mid * (1 + |y|)⁻¹ := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hg_int_sub (-M) M (by linarith) (by linarith) (by linarith)).norm
        ((hcont_inv.const_mul C_mid).intervalIntegrable _ _) fun y hy ↦ ?_
      have hy_abs : |y| ≤ M := abs_le.mpr hy
      have h5y : 5 + |y| ≤ 2 * x := by linarith
      have hlog_y : Real.log (5 + |y|) ≤ 2 * Real.log x := by
        have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
        calc Real.log (5 + |y|)
            ≤ Real.log (2 * x) := Real.log_le_log (by linarith [abs_nonneg y]) h5y
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * C₁ * Real.log x := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ ≤ C₁ * (2 * Real.log x) := by gcongr
          _ = 2 * C₁ * Real.log x := by ring
      have hker : ‖myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          10 * h * x ^ (1 / 4 : ℝ) * (1 + |y|)⁻¹ := by
        let s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * Complex.I
        have hmin := (norm_smoothedDiffKernel_le_min (x := a) (h := h) (s := s)
          ha hsqrt_pos.le (by simp [s])).trans (min_le_left _ _)
        rw [← hb_eq] at hmin
        have hb_14 : b ^ s.re ≤ 2 * x ^ (1 / 4 : ℝ) := by
          have hsre : s.re = 1 / 4 := by simp [s]
          rw [hsre]
          exact (Real.rpow_le_rpow (by linarith) hbx (by norm_num)).trans h2x_14
        have him_norm : 1 + |y| ≤ 5 * ‖s‖ := by
          have hre_norm : (1 / 4 : ℝ) ≤ ‖s‖ := by
            have : |(1 / 4 : ℝ)| ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
            linarith [le_abs_self (1 / 4 : ℝ)]
          have him_le : |y| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
          linarith
        have hs_pos : 0 < ‖s‖ := by
          have : (1 / 4 : ℝ) ≤ ‖s‖ := by
            have : |(1 / 4 : ℝ)| ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
            linarith [le_abs_self (1 / 4 : ℝ)]
          linarith
        have h1y_pos : 0 < 1 + |y| := by positivity
        calc ‖myDiffKernel a b s‖
            ≤ h * b ^ s.re / ‖s‖ := hmin
          _ ≤ h * (2 * x ^ (1 / 4 : ℝ)) / ‖s‖ := by gcongr
          _ = (10 * h * x ^ (1 / 4 : ℝ)) / (5 * ‖s‖) := by ring
          _ ≤ (10 * h * x ^ (1 / 4 : ℝ)) / (1 + |y|) := by gcongr
          _ = 10 * h * x ^ (1 / 4 : ℝ) * (1 + |y|)⁻¹ := by rw [div_eq_mul_inv]
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (2 * C₁ * Real.log x) * (10 * h * x ^ (1 / 4 : ℝ) * (1 + |y|)⁻¹) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = C_mid * (1 + |y|)⁻¹ := by dsimp [C_mid]; ring
    rw [intervalIntegral.integral_const_mul, integral_inv_one_add_abs_eq' hM_pos.le] at h2
    have hlog1M : Real.log (1 + M) ≤ 2 * Real.log x := by
      have h1 : 1 + M ≤ 2 * x := by linarith
      have h2' : Real.log (1 + M) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) h1
      have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2'
      linarith
    have hC_mid_nn : 0 ≤ C_mid := by dsimp [C_mid]; positivity
    calc ‖∫ y : ℝ in (-M)..M, g y‖
        ≤ C_mid * (2 * Real.log (1 + M)) := h1.trans h2
      _ ≤ C_mid * (2 * (2 * Real.log x)) := by gcongr
      _ = 80 * C₁ * h * x ^ (1 / 4 : ℝ) * (Real.log x) ^ 2 := by dsimp [C_mid]; ring
      _ ≤ 80 * C₁ * h * h * (Real.log x) ^ 2 := by gcongr
      _ ≤ 160 * C₁ * h * h * (Real.log x) ^ 2 := by
          have : 0 ≤ C₁ * h * h * (Real.log x) ^ 2 := by positivity
          linarith
  have hlog_rpow_y : ∀ {y : ℝ}, 4 ≤ y → Real.log (5 + y) ≤ 16 * y ^ (1 / 4 : ℝ) := by
    intro y hy4
    have hy_pos : 0 < y := by linarith
    have h1 := real_log_add_five_le_eight_rpow' y hy_pos.le
    have h2 : (1 + y) ^ (1 / 4 : ℝ) ≤ 2 * y ^ (1 / 4 : ℝ) := by
      have h1y : 1 + y ≤ 2 * y := by linarith
      have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
      calc (1 + y) ^ (1 / 4 : ℝ)
          ≤ (2 * y) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) h1y (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hy_pos.le
        _ ≤ 2 * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
    linarith
  have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ 96 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)))
      MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl ?_) _
    rw [Set.uIcc_of_le hM_le_T'] at hy
    exact (lt_of_lt_of_le hM_pos hy.1).ne'
  have hx_54_M : x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ)) ≤ h * h := by
    have hM_rpow : M ^ (-(3 / 4 : ℝ)) = x ^ (-(3 / 8 : ℝ)) := by
      dsimp [M, h]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
      norm_num
    have h1 : x ^ (5 / 4 : ℝ) * x ^ (-(3 / 8 : ℝ)) = x ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have h2 : x ^ (7 / 8 : ℝ) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : x = h * h := (Real.mul_self_sqrt hx_pos.le).symm
    rw [hM_rpow, h1]
    calc x ^ (7 / 8 : ℝ) ≤ x ^ (1 : ℝ) := h2
      _ = x := Real.rpow_one x
      _ = h * h := h3
  have hker_quarter_high : ∀ y : ℝ, y ≠ 0 →
      ‖myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 6 * x ^ (5 / 4 : ℝ) / y ^ 2 := by
    intro y hy
    let s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * Complex.I
    have hmin := (norm_smoothedDiffKernel_le_min (x := a) (h := h) (s := s)
      ha hsqrt_pos.le (by simp [s])).trans (min_le_right _ _)
    rw [← hb_eq] at hmin
    have hb_54 : b ^ (s.re + 1) ≤ 3 * x ^ (5 / 4 : ℝ) := by
      have hsre : s.re + 1 = 5 / 4 := by simp [s]; norm_num
      rw [hsre]
      exact (Real.rpow_le_rpow (by linarith) hbx (by norm_num)).trans h2x_54
    have hden : y ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have hs_le : ‖s‖ ≤ ‖s + 1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
          Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [s]; norm_num
      have hy_sq : y ^ 2 ≤ ‖s‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith
      calc y ^ 2 ≤ ‖s‖ ^ 2 := hy_sq
        _ = ‖s‖ * ‖s‖ := sq ‖s‖
        _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs_le (norm_nonneg s)
    have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    calc ‖myDiffKernel a b s‖
        ≤ 2 * b ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := hmin
      _ ≤ 2 * (3 * x ^ (5 / 4 : ℝ)) / (‖s‖ * ‖s + 1‖) := by gcongr
      _ ≤ 2 * (3 * x ^ (5 / 4 : ℝ)) / y ^ 2 := div_le_div_of_nonneg_left (by positivity) hy2_pos hden
      _ = 6 * x ^ (5 / 4 : ℝ) / y ^ 2 := by ring
  have hright : ‖∫ y : ℝ in M..T', g y‖ ≤ 128 * C₁ * h * h := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := g) hM_le_T'
    have h2 : (∫ y : ℝ in M..T', ‖g y‖) ≤
        ∫ y : ℝ in M..T', 96 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hM_le_T'
        (hg_int_sub M T' (by linarith) le_rfl hM_le_T').norm hint_rpow fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 16 * C₁ * y ^ (1 / 4 : ℝ) := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ = C₁ * Real.log (5 + y) := by rw [abs_of_pos hy_pos]
          _ ≤ C₁ * (16 * y ^ (1 / 4 : ℝ)) := by gcongr; exact hlog_rpow_y (hM_ge4.trans hy.1)
          _ = 16 * C₁ * y ^ (1 / 4 : ℝ) := by ring
      have hker : ‖myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          6 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
        have hy2 : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le]; norm_num
        calc ‖myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ 6 * x ^ (5 / 4 : ℝ) / y ^ 2 := hker_quarter_high y hy_pos.ne'
          _ = 6 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by rw [div_eq_mul_inv, hy2]
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (16 * C₁ * y ^ (1 / 4 : ℝ)) * (6 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ)) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 96 * C₁ * x ^ (5 / 4 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (-2 : ℝ)) := by ring
        _ = 96 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add hy_pos]; norm_num
    have h3 : (∫ y : ℝ in M..T', 96 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ))) =
        (96 * C₁ * x ^ (5 / 4 : ℝ)) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_rpow_neg_seven_fourths_le' hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g y‖
        ≤ ∫ y : ℝ in M..T', ‖g y‖ := h1
      _ ≤ 96 * C₁ * x ^ (5 / 4 : ℝ) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) := h2.trans_eq h3
      _ ≤ 96 * C₁ * x ^ (5 / 4 : ℝ) * ((4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = 128 * C₁ * (x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by ring
      _ ≤ 128 * C₁ * (h * h) := by gcongr
      _ = 128 * C₁ * h * h := by ring
  have hleft : ‖∫ y : ℝ in (-T')..(-M), g y‖ ≤ 128 * C₁ * h * h := by
    have hcomp : (∫ y : ℝ in (-T')..(-M), g y) = ∫ y : ℝ in M..T', g (-y) :=
      (intervalIntegral.integral_comp_neg (f := g) (a := M) (b := T')).symm
    rw [hcomp]
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) (f := fun y : ℝ ↦ g (-y)) hM_le_T'
    have hg_neg_int : IntervalIntegrable (fun y : ℝ ↦ ‖g (-y)‖) MeasureTheory.volume M T' := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM_le_T']
      exact (hg_cont.comp continuous_neg.continuousOn fun y hy ↦
        ⟨by linarith [hy.2], by linarith [hy.1]⟩).norm
    have h2 : (∫ y : ℝ in M..T', ‖g (-y)‖) ≤
        ∫ y : ℝ in M..T', 96 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hM_le_T' hg_neg_int hint_rpow fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have h_abs : |-y| = y := by rw [abs_neg, abs_of_pos hy_pos]
      have h_sq : (-y) ^ 2 = y ^ 2 := neg_sq y
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤ 16 * C₁ * y ^ (1 / 4 : ℝ) := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |-y|) := hVert14 (-y)
          _ = C₁ * Real.log (5 + y) := by rw [h_abs]
          _ ≤ C₁ * (16 * y ^ (1 / 4 : ℝ)) := by gcongr; exact hlog_rpow_y (hM_ge4.trans hy.1)
          _ = 16 * C₁ * y ^ (1 / 4 : ℝ) := by ring
      have hker : ‖myDiffKernel a b ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
          6 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
        have hy2 : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le]; norm_num
        calc ‖myDiffKernel a b ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ 6 * x ^ (5 / 4 : ℝ) / (-y) ^ 2 := hker_quarter_high (-y) (neg_ne_zero.mpr hy_pos.ne')
          _ = 6 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by rw [h_sq, div_eq_mul_inv, hy2]
      dsimp [g]
      rw [Complex.ofReal_neg, norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖ *
            ‖myDiffKernel a b ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖
          ≤ (16 * C₁ * y ^ (1 / 4 : ℝ)) * (6 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ)) :=
            mul_le_mul (by simpa using hld) (by simpa using hker) (norm_nonneg _) (by positivity)
        _ = 96 * C₁ * x ^ (5 / 4 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (-2 : ℝ)) := by ring
        _ = 96 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add hy_pos]; norm_num
    have h3 : (∫ y : ℝ in M..T', 96 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ))) =
        (96 * C₁ * x ^ (5 / 4 : ℝ)) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_rpow_neg_seven_fourths_le' hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g (-y)‖
        ≤ ∫ y : ℝ in M..T', ‖g (-y)‖ := h1
      _ ≤ 96 * C₁ * x ^ (5 / 4 : ℝ) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) := h2.trans_eq h3
      _ ≤ 96 * C₁ * x ^ (5 / 4 : ℝ) * ((4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = 128 * C₁ * (x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by ring
      _ ≤ 128 * C₁ * (h * h) := by gcongr
      _ = 128 * C₁ * h * h := by ring
  have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have h128_sq : 128 * C₁ * h * h ≤ 128 * C₁ * h * h * (Real.log x) ^ 2 := by
    have hnn : 0 ≤ 128 * C₁ * h * h := by positivity
    calc 128 * C₁ * h * h = (128 * C₁ * h * h) * 1 := by ring
      _ ≤ (128 * C₁ * h * h) * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hlogx_sq_ge1 hnn
      _ = 128 * C₁ * h * h * (Real.log x) ^ 2 := by ring
  have htot : ‖∫ y : ℝ in (-T')..T', g y‖ ≤ 416 * C₁ * h * h * (Real.log x) ^ 2 := by
    rw [hsplit1, hsplit2]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
    linarith
  rw [norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-T')..T', g y‖
      ≤ (1 / 6) * (416 * C₁ * h * h * (Real.log x) ^ 2) :=
        mul_le_mul hdiv_pi htot (norm_nonneg _) (by positivity)
    _ ≤ 300 * C₁ * h * h * (Real.log x) ^ 2 := by
        have : 0 ≤ C₁ * h * h * (Real.log x) ^ 2 := by positivity
        linarith

private lemma list_filter_map_sum_le (L : List ℂ) (P : ℂ → Bool) (f : ℂ → ℝ)
    (hf : ∀ ρ, 0 ≤ f ρ) :
    ((L.filter P).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons ρ L' ih =>
    simp only [List.filter_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      exact add_le_add le_rfl ih
    · simp only [List.map_cons, List.sum_cons]
      exact le_add_of_nonneg_of_le (hf ρ) ih

private lemma myDiff_zero_sum_bnd
    {C₀ T' x a b : ℝ} {L : List ℂ}
    (hC₀ : 0 < C₀) (hx : 250000 ≤ x) (ha_pos : 0 < a)
    (hb_eq : b = a + Real.sqrt x) (hbx : b ≤ 2 * x)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ x ^ (4 : ℕ) + 3 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T')
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    ‖((L.filter (fun ρ ↦ |ρ.im| < T')).map (myDiffKernel a b)).sum‖ ≤
      5300 * C₀ * Real.sqrt x * Real.sqrt x * (Real.log x) ^ 2 := by
  set h : ℝ := Real.sqrt x
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < h := Real.sqrt_pos.mpr hx_pos
  have hh500 : 500 ≤ h := by
    have : (500 : ℝ) ^ 2 ≤ x := by linarith
    simpa [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt this
  have h5h : 5 + h ≤ 2 * x := by
    have hsq : h * h = x := Real.mul_self_sqrt hx_pos.le
    nlinarith only [hh500, hsq]
  have hlogx_gt : 4.8 < Real.log x := by
    have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
    have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
      Real.le_log_of_pow_le (by norm_num) hpow
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  let f : ℂ → ℝ := fun ρ ↦ ‖myDiffKernel a b ρ‖
  have hf_nn : ∀ ρ : ℂ, 0 ≤ f ρ := fun ρ ↦ norm_nonneg _
  have hnorm_list :
      ‖((L.filter (fun ρ ↦ |ρ.im| < T')).map (myDiffKernel a b)).sum‖ ≤ (L.map f).sum := by
    have h1 : ∀ M : List ℂ, ‖(M.map (myDiffKernel a b)).sum‖ ≤ (M.map f).sum := by
      intro M
      induction M with
      | nil => simp
      | cons ρ M' ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
    exact (h1 _).trans (list_filter_map_sum_le L _ f hf_nn)
  have h2x_12 : (2 * x) ^ (1 / 2 : ℝ) ≤ 2 * h := by
    dsimp [h]
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hx_pos.le]
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
      norm_num
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
  have h2x_32 : (2 * x) ^ (3 / 2 : ℝ) ≤ 3 * x * h := by
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hpow : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp hpow
    have hx_32 : x ^ (3 / 2 : ℝ) = x * h := by
      dsimp [h]
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hx_pos, Real.rpow_one]
    rw [Real.mul_rpow (by norm_num) hx_pos.le, hx_32]
    calc (2 : ℝ) ^ (3 / 2 : ℝ) * (x * h) ≤ 3 * (x * h) :=
          mul_le_mul_of_nonneg_right h2_32 (by positivity)
      _ = 3 * x * h := by ring
  have hf_le : ∀ ρ ∈ L,
      f ρ ≤ min (6 * h * h / (1 + |ρ.im|)) (54 * x * h / (1 + |ρ.im|) ^ 2) := by
    intro ρ hρ
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hmin := norm_smoothedDiffKernel_le_min (x := a) (h := h) (s := ρ)
      ha_pos hsqrt_pos.le (by linarith)
    rw [← hb_eq] at hmin
    change f ρ ≤ _ at hmin
    have him_le : 1 + |ρ.im| ≤ 3 * ‖ρ‖ := by
      have hre_norm : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
        have : |ρ.re| ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ
        rw [hρ_re, abs_of_pos (by norm_num)] at this
        exact this
      have him_norm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      linarith
    have hρ_le_1 : ‖ρ‖ ≤ ‖ρ + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg ρ) (norm_nonneg (ρ + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith only [hρ_re]
    have hρ_pos : 0 < ‖ρ‖ := by
      have : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
        have : |ρ.re| ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ
        rw [hρ_re, abs_of_pos (by norm_num)] at this
        exact this
      linarith
    have h1im_pos : 0 < 1 + |ρ.im| := by positivity
    refine le_min ?_ ?_
    · have hb_12 : b ^ ρ.re ≤ 2 * h := by
        rw [hρ_re]
        exact (Real.rpow_le_rpow (by linarith) hbx (by norm_num)).trans h2x_12
      calc f ρ ≤ h * b ^ ρ.re / ‖ρ‖ := hmin.trans (min_le_left _ _)
        _ ≤ h * (2 * h) / ‖ρ‖ := by gcongr
        _ = (6 * h * h) / (3 * ‖ρ‖) := by ring
        _ ≤ 6 * h * h / (1 + |ρ.im|) := by gcongr
    · have hb_32 : b ^ (ρ.re + 1) ≤ 3 * x * h := by
        rw [hρ_re, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
        exact (Real.rpow_le_rpow (by linarith) hbx (by norm_num)).trans h2x_32
      have hsq : (1 + |ρ.im|) ^ 2 ≤ 9 * (‖ρ‖ * ‖ρ + 1‖) := by
        calc (1 + |ρ.im|) ^ 2 ≤ (3 * ‖ρ‖) ^ 2 := by gcongr
          _ = 9 * (‖ρ‖ * ‖ρ‖) := by ring
          _ ≤ 9 * (‖ρ‖ * ‖ρ + 1‖) := by gcongr
      calc f ρ ≤ 2 * b ^ (ρ.re + 1) / (‖ρ‖ * ‖ρ + 1‖) := hmin.trans (min_le_right _ _)
        _ ≤ 2 * (3 * x * h) / (‖ρ‖ * ‖ρ + 1‖) := by gcongr
        _ = (54 * x * h) / (9 * (‖ρ‖ * ‖ρ + 1‖)) := by ring
        _ ≤ 54 * x * h / (1 + |ρ.im|) ^ 2 := by gcongr
  set K : ℕ := Nat.floor h
  have hK_ge500 : 500 ≤ K := by
    rw [Nat.le_floor_iff hsqrt_pos.le]
    exact_mod_cast hh500
  have hK_ge1 : 1 ≤ K := by omega
  have hK_le_h : (K : ℝ) ≤ h := Nat.floor_le hsqrt_pos.le
  have hh_lt_K1 : h < (K : ℝ) + 1 := Nat.lt_floor_add_one h
  have hh_le_2K : h ≤ 2 * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    linarith
  set N : ℕ := Nat.ceil (x ^ (4 : ℕ) + 3) + 1
  set M_fin : ℕ := max N K
  have hbuckets : (L.map f).sum ≤
      ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
        ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum := by
    have hswap :
        (∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
          ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum) =
        (L.map (fun ρ ↦ ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
          if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)).sum := by
      have h1 : ∀ k : ℤ,
          ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum =
            (L.map (fun ρ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)).sum := by
        intro k
        clear hL_mem hL_cnt hf_le hnorm_list
        induction L with
        | nil => simp
        | cons ρ L' ih =>
          by_cases hc : (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1
          · simpa [hc] using congrArg (f ρ + ·) ih
          · simpa [hc] using ih
      simp_rw [h1]
      clear h1 hL_mem hL_cnt hf_le hnorm_list
      induction L with
      | nil => simp
      | cons ρ L' ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih]
    rw [hswap]
    clear hswap
    have hterm : ∀ ρ ∈ L,
        f ρ ≤ ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
          if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0 := by
      intro ρ hρ
      have hρ_im : |ρ.im| ≤ x ^ (4 : ℕ) + 3 := (hL_mem ρ hρ).2.1
      let k₀ : ℤ := ⌊ρ.im⌋
      have hk₀_mem : k₀ ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
        rw [Finset.mem_Icc]
        have hN_ge : x ^ (4 : ℕ) + 3 ≤ (N : ℝ) := by
          have := Nat.le_ceil (x ^ (4 : ℕ) + 3)
          dsimp [N]
          push_cast
          linarith
        have hM_ge : (N : ℝ) ≤ (M_fin : ℝ) := by exact_mod_cast le_max_left N K
        have h1 : -(M_fin : ℝ) ≤ ρ.im := by linarith [(abs_le.mp hρ_im).1]
        have h2 : ρ.im ≤ (M_fin : ℝ) := by linarith [(abs_le.mp hρ_im).2]
        exact ⟨Int.le_floor.mpr (by exact_mod_cast h1),
          Int.cast_le.mp ((Int.floor_le ρ.im).trans h2)⟩
      have hk₀_cond : (k₀ : ℝ) ≤ ρ.im ∧ ρ.im < (k₀ : ℝ) + 1 :=
        ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      have hsingle := Finset.single_le_sum
        (f := fun k : ℤ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)
        (fun k _ ↦ by split_ifs <;> positivity) hk₀_mem
      simpa [hk₀_cond] using hsingle
    clear hL_mem hL_cnt hf_le hnorm_list
    revert hterm
    induction L with
    | nil => intro _; simp
    | cons ρ L' ih =>
      intro hterm
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hterm ρ (by simp)) (ih fun r hr ↦ hterm r (by simp [hr]))
  have hbucket_bound : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum ≤
        C₀ * Real.log (5 + |(k : ℝ)|) *
          min (12 * h * h / (1 + |(k : ℝ)|))
            (216 * x * h / (1 + |(k : ℝ)|) ^ 2) := by
    intro k
    set Bk := L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)
    let Mk : ℝ := min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2)
    have hMk_each : ∀ ρ ∈ Bk, f ρ ≤ Mk := by
      intro ρ hρ
      have hmem := List.mem_filter.mp hρ
      have h1 := hf_le ρ hmem.1
      have hk_cond : (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 := of_decide_eq_true hmem.2
      have hden : (1 + |(k : ℝ)|) / 2 ≤ 1 + |ρ.im| := by
        rcases le_or_gt (0 : ℤ) k with hk0 | hk0
        · have hk_real : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          have hρ_nn : 0 ≤ ρ.im := le_trans hk_real hk_cond.1
          rw [abs_of_nonneg hk_real, abs_of_nonneg hρ_nn]
          linarith [hk_cond.1]
        · have hk_neg : (k : ℝ) < 0 := by exact_mod_cast hk0
          have hk_abs : |(k : ℝ)| = -(k : ℝ) := abs_of_neg hk_neg
          have hk_le_abs : -(k : ℝ) ≤ |ρ.im| + 1 := by
            have : -ρ.im ≤ |ρ.im| := neg_le_abs ρ.im
            linarith [hk_cond.2]
          rw [hk_abs]
          linarith [abs_nonneg ρ.im]
      have hk_pos : 0 < 1 + |(k : ℝ)| := by positivity
      refine le_min ?_ ?_
      · calc f ρ ≤ 6 * h * h / (1 + |ρ.im|) := h1.trans (min_le_left _ _)
          _ ≤ 6 * h * h / ((1 + |(k : ℝ)|) / 2) := by gcongr
          _ = 12 * h * h / (1 + |(k : ℝ)|) := by field_simp [hk_pos.ne']; ring
      · have hsq : ((1 + |(k : ℝ)|) / 2) ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by
          have h1 : 0 ≤ 1 + |(k : ℝ)| := by positivity
          nlinarith only [hden, h1]
        calc f ρ ≤ 54 * x * h / (1 + |ρ.im|) ^ 2 := h1.trans (min_le_right _ _)
          _ ≤ 54 * x * h / ((1 + |(k : ℝ)|) / 2) ^ 2 := by gcongr
          _ = 216 * x * h / (1 + |(k : ℝ)|) ^ 2 := by field_simp [hk_pos.ne']; ring
    have hsum_le : (Bk.map f).sum ≤ (Bk.length : ℝ) * Mk := by
      have hMk_nn : 0 ≤ Mk := by dsimp [Mk]; exact le_min (by positivity) (by positivity)
      clear hL_cnt hbuckets
      revert hMk_each
      induction Bk with
      | nil => intro _; simp
      | cons ρ B' ih =>
        intro hMk_each
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        linarith [hMk_each ρ (by simp), ih (fun r hr ↦ hMk_each r (by simp [hr]))]
    have hlen_le : (Bk.length : ℝ) ≤ C₀ * Real.log (5 + |(k : ℝ)|) := hL_cnt k
    have hMk_nn : 0 ≤ Mk := by dsimp [Mk]; exact le_min (by positivity) (by positivity)
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hlen_le hMk_nn)
  have hsum_buckets := hbuckets.trans (Finset.sum_le_sum fun k _ ↦ hbucket_bound k)
  set S_small : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hS_sub : S_small ⊆ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    have hKM : (K : ℤ) ≤ (M_fin : ℤ) := by exact_mod_cast le_max_right N K
    omega
  rw [← Finset.sum_sdiff hS_sub] at hsum_buckets
  have hsmall_bnd :
      ∑ k ∈ S_small, C₀ * Real.log (5 + |(k : ℝ)|) *
          min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2) ≤
        96 * C₀ * h * h * (Real.log x) ^ 2 := by
    have hterm_small : ∀ k ∈ S_small,
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2) ≤
          (24 * C₀ * h * h * Real.log x) * (1 / (1 + |(k : ℝ)|)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ h := by
        have h1 : -(K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have h2 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hK_le_h
      have h5k : 5 + |(k : ℝ)| ≤ 2 * x := by linarith only [hk_abs, h5h]
      have hlog_k : Real.log (5 + |(k : ℝ)|) ≤ 2 * Real.log x := by
        have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
        calc Real.log (5 + |(k : ℝ)|)
            ≤ Real.log (2 * x) := Real.log_le_log (by linarith [abs_nonneg (k : ℝ)]) h5k
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have hmin_k := min_le_left (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2)
      calc C₀ * Real.log (5 + |(k : ℝ)|) *
            min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2)
          ≤ (C₀ * (2 * Real.log x)) * (12 * h * h / (1 + |(k : ℝ)|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog_k hC₀.le) hmin_k
              (le_min (by positivity) (by positivity)) (by positivity)
        _ = (24 * C₀ * h * h * Real.log x) * (1 / (1 + |(k : ℝ)|)) := by ring
    have hS_map : S_small ⊆
        (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
          (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_or_gt 0 k with hk0 | hk0
      · left; exact ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · right; exact ⟨(-k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    have hsum_inv_S : ∑ k ∈ S_small, (1 : ℝ) / (1 + |(k : ℝ)|) ≤ 4 * Real.log x := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k : ℤ ↦ (1 : ℝ) / (1 + |(k : ℝ)|))
        hS_map (fun k _ _ ↦ by positivity)
      have h2 :
          ∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
              (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)), (1 : ℝ) / (1 + |(k : ℝ)|) ≤
            (∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)), (1 : ℝ) / (1 + |(k : ℝ)|)) +
              (∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)),
                (1 : ℝ) / (1 + |(k : ℝ)|)) := by
        have hui := Finset.sum_union_inter (f := fun k : ℤ ↦ (1 : ℝ) / (1 + |(k : ℝ)|))
          (s₁ := (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)))
          (s₂ := (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)))
        have hinter_nn : 0 ≤ ∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∩
            (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)), (1 : ℝ) / (1 + |(k : ℝ)|) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith only [hui, hinter_nn]
      have hpos_part :
          ∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ (j : ℤ)),
            (1 : ℝ) / (1 + |(k : ℝ)|) ≤ 1 + Real.log ((K : ℝ) + 1) := by
        rw [Finset.sum_image (fun a _ b _ h' ↦ by exact_mod_cast h')]
        have hcongr : ∀ j ∈ Finset.range (K + 1),
            (1 : ℝ) / (1 + |((j : ℤ) : ℝ)|) = (1 : ℝ) / ((j : ℝ) + 1) := by
          intro j _
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j), add_comm]
        rw [Finset.sum_congr rfl hcongr]
        exact sum_inv_add_one_le' K
      have hneg_part :
          ∑ k ∈ (Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℤ)),
            (1 : ℝ) / (1 + |(k : ℝ)|) ≤ 1 + Real.log ((K : ℝ) + 1) := by
        rw [Finset.sum_image (fun a _ b _ h' ↦ by exact_mod_cast neg_inj.mp h')]
        have hcongr : ∀ j ∈ Finset.range (K + 1),
            (1 : ℝ) / (1 + |((-(j : ℤ) : ℤ) : ℝ)|) = (1 : ℝ) / ((j : ℝ) + 1) := by
          intro j _
          rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg j), add_comm]
        rw [Finset.sum_congr rfl hcongr]
        exact sum_inv_add_one_le' K
      have hlogK1 : 1 + Real.log ((K : ℝ) + 1) ≤ 2 * Real.log x := by
        have hK1_le : (K : ℝ) + 1 ≤ x := by
          have hsq : h * h = x := Real.mul_self_sqrt hx_pos.le
          nlinarith only [hK_le_h, hh500, hsq]
        have hlog_le : Real.log ((K : ℝ) + 1) ≤ Real.log x :=
          Real.log_le_log (by positivity) hK1_le
        linarith only [hlog_le, hlogx_ge1]
      linarith only [h1, h2, hpos_part, hneg_part, hlogK1]
    calc ∑ k ∈ S_small, C₀ * Real.log (5 + |(k : ℝ)|) *
            min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2)
        ≤ ∑ k ∈ S_small, (24 * C₀ * h * h * Real.log x) * (1 / (1 + |(k : ℝ)|)) :=
          Finset.sum_le_sum hterm_small
      _ = (24 * C₀ * h * h * Real.log x) * ∑ k ∈ S_small, (1 : ℝ) / (1 + |(k : ℝ)|) := by
          rw [← Finset.mul_sum]
      _ ≤ (24 * C₀ * h * h * Real.log x) * (4 * Real.log x) :=
          mul_le_mul_of_nonneg_left hsum_inv_S (by positivity)
      _ = 96 * C₀ * h * h * (Real.log x) ^ 2 := by ring
  have hlarge_bnd :
      ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
        C₀ * Real.log (5 + |(k : ℝ)|) *
          min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2) ≤
        5200 * C₀ * h * h * (Real.log x) ^ 2 := by
    have hlog5h : Real.log (5 + h) ≤ 2 * Real.log x := by
      have h2 : Real.log (5 + h) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) h5h
      have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2
      linarith only [h2, hlog2]
    have hterm_large : ∀ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2) ≤
          (216 * C₀ * x * h) *
            ((Real.log (5 + h) / |(k : ℝ)| ^ 2) +
              2 * h ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
      have hnot : ¬ (-(K : ℤ) ≤ k ∧ k ≤ (K : ℤ)) := hk.2
      have hk_gt : (K : ℝ) < |(k : ℝ)| := by
        rcases le_or_gt 0 k with hk0 | hk0
        · have hk_gt_int : (K : ℤ) < k := by omega
          have h1 : (K : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt_int
          rwa [abs_of_nonneg (by exact_mod_cast hk0)]
        · have hk_lt_int : k < -(K : ℤ) := by omega
          have h1 : (k : ℝ) < -(K : ℝ) := by exact_mod_cast hk_lt_int
          rw [abs_of_neg (by exact_mod_cast hk0)]
          linarith only [h1]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hk_pos : 0 < |(k : ℝ)| := by linarith only [hk_gt, hK_nn]
      have h_lt_k : h < |(k : ℝ)| := by
        have hK1_le_k : (K : ℝ) + 1 ≤ |(k : ℝ)| := by
          rcases le_or_gt 0 k with hk0 | hk0
          · have hk_int : (K : ℤ) + 1 ≤ k := by omega
            have h1 : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_int
            rwa [abs_of_nonneg (by exact_mod_cast hk0)]
          · have hk_int : k ≤ -((K : ℤ) + 1) := by omega
            have h1 : (k : ℝ) ≤ -((K : ℝ) + 1) := by exact_mod_cast hk_int
            rw [abs_of_neg (by exact_mod_cast hk0)]
            linarith only [h1]
        exact hh_lt_K1.trans_le hK1_le_k
      have hratio : (5 + |(k : ℝ)|) / (5 + h) ≤ |(k : ℝ)| / h := by
        rw [div_le_div_iff₀ (by linarith only [hsqrt_pos]) hsqrt_pos]
        nlinarith only [h_lt_k, hh500]
      have hlog_k :
          Real.log (5 + |(k : ℝ)|) ≤
            Real.log (5 + h) + 2 * h ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (5 + |(k : ℝ)|) =
            Real.log (5 + h) + Real.log ((5 + |(k : ℝ)|) / (5 + h)) := by
          rw [Real.log_div (by linarith only [hk_pos]) (by linarith only [hsqrt_pos])]
          ring
        have h2 : Real.log ((5 + |(k : ℝ)|) / (5 + h)) ≤ Real.log (|(k : ℝ)| / h) :=
          Real.log_le_log (by positivity) hratio
        have h3 : Real.log (|(k : ℝ)| / h) ≤ 2 * Real.sqrt (|(k : ℝ)| / h) := by
          have hs_pos : 0 < Real.sqrt (|(k : ℝ)| / h) := Real.sqrt_pos.mpr (div_pos hk_pos hsqrt_pos)
          have hsq : Real.sqrt (|(k : ℝ)| / h) ^ 2 = |(k : ℝ)| / h :=
            Real.sq_sqrt (div_pos hk_pos hsqrt_pos).le
          calc Real.log (|(k : ℝ)| / h) = Real.log (Real.sqrt (|(k : ℝ)| / h) ^ 2) := by rw [hsq]
            _ = 2 * Real.log (Real.sqrt (|(k : ℝ)| / h)) := by rw [Real.log_pow]; norm_num
            _ ≤ 2 * (Real.sqrt (|(k : ℝ)| / h) - 1) := by
                have := Real.log_le_sub_one_of_pos hs_pos
                linarith only [this]
            _ ≤ 2 * Real.sqrt (|(k : ℝ)| / h) := by linarith
        have h4 : Real.sqrt (|(k : ℝ)| / h) = h ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_div hk_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            Real.rpow_neg hsqrt_pos.le, div_eq_mul_inv, mul_comm]
        linarith only [h1, h2, h3, h4]
      have hmin_k := min_le_right (12 * h * h / (1 + |(k : ℝ)|))
        (216 * x * h / (1 + |(k : ℝ)|) ^ 2)
      have hden_k : 216 * x * h / (1 + |(k : ℝ)|) ^ 2 ≤ 216 * x * h / |(k : ℝ)| ^ 2 := by
        have hsq : |(k : ℝ)| ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith only [abs_nonneg (k : ℝ)]
        gcongr
      have hdiv_rpow : |(k : ℝ)| ^ (1 / 2 : ℝ) / |(k : ℝ)| ^ 2 = |(k : ℝ)| ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast |(k : ℝ)| 2, ← Real.rpow_sub hk_pos]
        congr 1
        norm_num
      calc C₀ * Real.log (5 + |(k : ℝ)|) *
            min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2)
          ≤ (C₀ * (Real.log (5 + h) + 2 * h ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ))) *
              (216 * x * h / |(k : ℝ)| ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_k hC₀.le)
              (hmin_k.trans hden_k) (le_min (by positivity) (by positivity)) ?_
            exact mul_nonneg hC₀.le (add_nonneg (Real.log_nonneg (by linarith))
              (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hsqrt_pos.le _))
                (Real.rpow_nonneg (abs_nonneg _) _)))
        _ = (216 * C₀ * x * h) *
              (Real.log (5 + h) / |(k : ℝ)| ^ 2 +
                2 * h ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (1 / 2 : ℝ) / |(k : ℝ)| ^ 2)) := by ring
        _ = (216 * C₀ * x * h) *
              (Real.log (5 + h) / |(k : ℝ)| ^ 2 +
                2 * h ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by rw [hdiv_rpow]
    have hIco_map :
        Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small ⊆
          (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
            (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_or_gt 0 k with hk0 | hk0
      · left; exact ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨(-k).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    let g_tail : ℤ → ℝ := fun k ↦
      Real.log (5 + h) / |(k : ℝ)| ^ 2 +
        2 * h ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))
    have hg_nn : ∀ k : ℤ, 0 ≤ g_tail k := fun k ↦ by
      dsimp [g_tail]
      have h1 : 0 ≤ Real.log (5 + h) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ h ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hsqrt_pos.le _
      have h3 : 0 ≤ |(k : ℝ)| ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      exact add_nonneg (div_nonneg h1 (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) h2) h3)
    have hsum_tail_one :
        ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), g_tail (j : ℤ) ≤
          Real.log (5 + h) * (1 / (K : ℝ)) +
            2 * h ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hsplit_g :
          ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), g_tail (j : ℤ) =
            Real.log (5 + h) * ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (1 : ℝ) / (j : ℝ) ^ 2 +
              2 * h ^ (-(1 / 2 : ℝ)) *
                ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hcongr : ∀ j ∈ Finset.Ico (K + 1) (M_fin + 1),
            g_tail (j : ℤ) = Real.log (5 + h) * ((1 : ℝ) / (j : ℝ) ^ 2) +
              2 * h ^ (-(1 / 2 : ℝ)) * ((j : ℝ) ^ (-(3 / 2 : ℝ))) := by
          intro j _
          dsimp [g_tail]
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg j), div_eq_mul_inv, ← one_div]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      rw [hsplit_g]
      have hK_le_M : K ≤ M_fin := le_max_right N K
      have hs1 := sum_inv_sq_le' hK_ge1 hK_le_M
      have hs2 := sum_rpow_neg_three_halves_le' hK_ge1 hK_le_M
      have hlog5h_nn : 0 ≤ Real.log (5 + h) := Real.log_nonneg (by linarith)
      gcongr
    have hK_inv_le : (1 : ℝ) / (K : ℝ) ≤ 2 / h := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
      rw [div_le_div_iff₀ hK_pos hsqrt_pos]
      linarith only [hh_le_2K]
    have hK_half_le : (K : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * h ^ (-(1 / 2 : ℝ)) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
      have h1 : Real.sqrt h ≤ Real.sqrt (2 * (K : ℝ)) := Real.sqrt_le_sqrt hh_le_2K
      have h2 : Real.sqrt (2 * (K : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
      rw [Real.rpow_neg hK_pos.le, Real.rpow_neg hsqrt_pos.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow]
      have hrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
      have hrth_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hsqrt_pos
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hrtK_pos hrth_pos]
      nlinarith only [h1, h2, hrtK_pos, hrth_pos]
    have hhalf_sq : h ^ (-(1 / 2 : ℝ)) * h ^ (-(1 / 2 : ℝ)) = h⁻¹ := by
      rw [← Real.rpow_add hsqrt_pos]
      norm_num
      exact Real.rpow_neg_one h
    have hbound_one :
        Real.log (5 + h) * (1 / (K : ℝ)) +
            2 * h ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          (12 * Real.log x) / h := by
      have hlog5h_nn : 0 ≤ Real.log (5 + h) := Real.log_nonneg (by linarith)
      have ht1 : Real.log (5 + h) * (1 / (K : ℝ)) ≤ Real.log (5 + h) * (2 / h) :=
        mul_le_mul_of_nonneg_left hK_inv_le hlog5h_nn
      have ht2 : 2 * h ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          2 * h ^ (-(1 / 2 : ℝ)) * (2 * (2 * h ^ (-(1 / 2 : ℝ)))) := by
        gcongr
      calc Real.log (5 + h) * (1 / (K : ℝ)) +
            2 * h ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ Real.log (5 + h) * (2 / h) + 8 * (h ^ (-(1 / 2 : ℝ)) * h ^ (-(1 / 2 : ℝ))) := by
            linarith only [ht1, ht2]
        _ = (2 * Real.log (5 + h) + 8) / h := by rw [hhalf_sq]; ring
        _ ≤ (12 * Real.log x) / h :=
            div_le_div_of_nonneg_right (by linarith only [hlog5h, hlogx_ge1]) hsqrt_pos.le
    have hsum_pos :
        ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), g_tail k ≤
          (12 * Real.log x) / h := by
      rw [Finset.sum_image (fun a _ b _ h' ↦ by exact_mod_cast h')]
      exact hsum_tail_one.trans hbound_one
    have hsum_neg :
        ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k ≤
          (12 * Real.log x) / h := by
      rw [Finset.sum_image (fun a _ b _ h' ↦ by exact_mod_cast neg_inj.mp h')]
      have heq : ∀ j : ℕ, g_tail (-(j : ℤ)) = g_tail (j : ℤ) := fun j ↦ by
        dsimp [g_tail]; simp [abs_neg]
      simp_rw [heq]
      exact hsum_tail_one.trans hbound_one
    have hg_sum : ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, g_tail k ≤
        (24 * Real.log x) / h := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hIco_map (fun k _ _ ↦ hg_nn k)
      have h2 :
          ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
              (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k ≤
            (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), g_tail k) +
              (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k) := by
        have hui := Finset.sum_union_inter (f := g_tail)
          (s₁ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)))
          (s₂ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)))
        have hinter_nn : 0 ≤ ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∩
            (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k :=
          Finset.sum_nonneg fun k _ ↦ hg_nn k
        linarith only [hui, hinter_nn]
      exact h1.trans (h2.trans ((add_le_add hsum_pos hsum_neg).trans_eq (by ring)))
    calc ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            min (12 * h * h / (1 + |(k : ℝ)|)) (216 * x * h / (1 + |(k : ℝ)|) ^ 2)
        ≤ ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
            (216 * C₀ * x * h) * g_tail k := Finset.sum_le_sum hterm_large
      _ = (216 * C₀ * x * h) *
            ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, g_tail k := by
          rw [← Finset.mul_sum]
      _ ≤ (216 * C₀ * x * h) * ((24 * Real.log x) / h) :=
          mul_le_mul_of_nonneg_left hg_sum (by positivity)
      _ = 5184 * C₀ * x * Real.log x := by field_simp [hsqrt_pos.ne']; ring
      _ = 5184 * C₀ * (h * h) * Real.log x := by rw [Real.mul_self_sqrt hx_pos.le]
      _ ≤ 5184 * C₀ * (h * h) * (Real.log x) ^ 2 := by
          have hlog_le_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx_ge1]
          gcongr
      _ ≤ 5200 * C₀ * h * h * (Real.log x) ^ 2 := by
          have : 0 ≤ C₀ * h * h * (Real.log x) ^ 2 := by positivity
          linarith only [this]
  have h96_5200 : 96 * C₀ * h * h * (Real.log x) ^ 2 + 5200 * C₀ * h * h * (Real.log x) ^ 2 ≤
      5300 * C₀ * h * h * (Real.log x) ^ 2 := by
    have : 0 ≤ C₀ * h * h * (Real.log x) ^ 2 := by positivity
    linarith only [this]
  rw [add_comm] at hsum_buckets
  exact hnorm_list.trans (hsum_buckets.trans (add_le_add hsmall_bnd hlarge_bnd |>.trans h96_5200))

private lemma smoothed_diff_bound_of_rh
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hVert : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|) ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hDecomp : ∀ T : ℝ, 2 ≤ T →
      ∃ (L : List ℂ) (T' : ℝ) (G : ℂ → ℂ),
        T ≤ T' ∧ T' ≤ T + 1 ∧
        Differentiable ℂ G ∧
        (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -(T + 1) ≤ w.im → w.im ≤ T + 1 → G w ≠ 0) ∧
        (∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w = G w * (L.map (fun ρ ↦ w - ρ)).prod) ∧
        (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 3 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T') ∧
        (∀ k : ℤ,
          ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
            C₀ * Real.log (5 + |(k : ℝ)|)) ∧
        (∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 →
          ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
            C₁ * (Real.log (6 + T)) ^ 2 ∧
          ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
            C₁ * (Real.log (6 + T)) ^ 2))
    {x a b : ℝ} (hx : 250000 ≤ x) (ha : x / 2 ≤ a) (hb_eq : b = a + Real.sqrt x)
    (hbx : b ≤ 2 * x) :
    |(psiOne b - b ^ 2 / 2) - (psiOne a - a ^ 2 / 2)| ≤
      (20300 * C₁ + 5300 * C₀ + 1) * Real.sqrt x * Real.sqrt x * (Real.log x) ^ 2 := by
  set h : ℝ := Real.sqrt x
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < h := Real.sqrt_pos.mpr hx_pos
  have hh500 : 500 ≤ h := by
    have : (500 : ℝ) ^ 2 ≤ x := by linarith
    simpa [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt this
  have ha_pos : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hlogx_gt : 4.8 < Real.log x := by
    have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
    have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
      Real.le_log_of_pow_le (by norm_num) hpow
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by linarith
  have hlogx_sq_ge1 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
  have hT_ge2 : 2 ≤ x ^ (4 : ℕ) := by
    have h2 : 2 ≤ x := by linarith
    have hsq : 4 ≤ x ^ 2 := by nlinarith
    nlinarith
  obtain ⟨L, T', G, hT_le, hT'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp (x ^ (4 : ℕ)) hT_ge2
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity : (0 : ℝ) < x ^ (4 : ℕ)) hT_le
  have hG_nz' : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0 :=
    fun w hw1 hw2 hw3 hw4 ↦ hG_nz w hw1 hw2 (by linarith) (by linarith)
  have hL_mem' : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T' :=
    fun ρ hρ ↦ ⟨(hL_mem ρ hρ).1, (hL_mem ρ hρ).2.2.1, (hL_mem ρ hρ).2.2.2⟩
  have hi_a := integrable_smoothedPerron_one_re2' (fun t ↦ (hVert t).2) hC₁ ha1
  have hi_b := integrable_smoothedPerron_one_re2' (fun t ↦ (hVert t).2) hC₁ hb1
  have hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) b ((2 : ℂ) + (t : ℂ) * Complex.I) -
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) a ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      ext t
      dsimp [smoothedPerronIntegrand, myDiffKernel]
      ring
    rw [heq]
    exact hi_b.sub hi_a
  have hcomb :
      (((psiOne b - b ^ 2 / 2) - (psiOne a - a ^ 2 / 2) : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          (h : ℂ) := by
    have hpa := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two ha1
    have hpb := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two hb1
    have h_int_sub :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) b
                ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) a
                ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← mul_sub, ← MeasureTheory.integral_sub hi_b hi_a]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp [smoothedPerronIntegrand, myDiffKernel]
      ring
    have hba : (b : ℂ) - (a : ℂ) = (h : ℂ) := by
      have : b - a = h := by linarith only [hb_eq]
      exact_mod_cast this
    push_cast at hpb hpa ⊢
    rw [hpb, hpa, ← hba, ← h_int_sub]
    ring
  have hK_diff : DifferentiableOn ℂ (myDiffKernel a b)
      (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
    refine (differentiableOn_myDiffKernel ha_pos (by linarith)).mono fun s hs ↦ ?_
    have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at hre
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
  have hsplit :
      (∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T')..T',
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hF₂_int]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
  have hsh := rect_shift_logDeriv_quarter_of_factorization
    (f := entireL (1 : DirichletCharacter ℂ 1)) (G := G) (K := myDiffKernel a b)
    (L := L) (T' := T') hT'_pos hG_diff hG_nz' hProd hL_mem' hK_diff
  have hlog_re14_cont :
      ContinuousOn (fun t : ℝ ↦
        -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
        (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun t : ℝ ↦ (1 / 4 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s; exact logDeriv_apply _ s
    rw [hld_eq]
    have hnum : Continuous (fun t : ℝ ↦
        deriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL 1 _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
        fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL (1 : DirichletCharacter ℂ 1) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL 1).continuous.comp hs_cont
    refine (hnum.continuousOn.div hden.continuousOn fun t ht ↦ ?_).neg
    let w : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I
    change entireL (1 : DirichletCharacter ℂ 1) w ≠ 0
    rw [hProd w]
    refine mul_ne_zero
      (hG_nz' w (by simp [w]) (by simp [w]; norm_num) (by simp [w]; linarith [ht.1])
        (by simp [w]; linarith [ht.2]))
      (list_prod_sub_ne_zero' L w fun ρ hρ h0 ↦ ?_)
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  have hC_tail_bnd := myDiff_tail_bnd hC₁ hx ha_pos (by linarith) hbx hT_le
    (fun t ↦ (hVert t).2) hHoriz hF₂_int
  have hB_quarter_bnd := myDiff_quarter_bnd hC₁ hx ha_pos hb_eq hbx hT_le
    (fun t ↦ (hVert t).1) hlog_re14_cont
  have hzero_sum_bnd :
      ‖((L.filter (fun ρ ↦ |ρ.im| < T')).map (myDiffKernel a b)).sum‖ ≤
        5300 * C₀ * h * h * (Real.log x) ^ 2 :=
    myDiff_zero_sum_bnd hC₀ hx ha_pos hb_eq hbx hL_mem hL_cnt
  have h1_le_hhlog : 1 ≤ h * h * (Real.log x) ^ 2 := by
    have : 1 ≤ h * h := by nlinarith only [hh500]
    nlinarith only [this, hlogx_sq_ge1]
  have h_le_hhlog : h ≤ h * h * (Real.log x) ^ 2 := by
    have : 1 ≤ h * (Real.log x) ^ 2 := by nlinarith only [hh500, hlogx_sq_ge1]
    calc h = h * 1 := by ring
      _ ≤ h * (h * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left this hsqrt_pos.le
      _ = h * h * (Real.log x) ^ 2 := by ring
  have hnorm_lhs :
      ‖(((psiOne b - b ^ 2 / 2) - (psiOne a - a ^ 2 / 2) : ℝ) : ℂ)‖ =
        |(psiOne b - b ^ 2 / 2) - (psiOne a - a ^ 2 / 2)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_lhs, hcomb, hsplit, mul_add, hsh]
  let Z : ℂ := -((L.filter (fun ρ ↦ |ρ.im| < T')).map (myDiffKernel a b)).sum
  let Q : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ y : ℝ in (-T')..T',
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
      myDiffKernel a b ((1 / 4 : ℂ) + (y : ℂ) * Complex.I))
  let H₁ : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
      myDiffKernel a b ((u : ℂ) + (T' : ℂ) * Complex.I))
  let H₂ : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
        ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
      myDiffKernel a b ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I))
  let R : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      myDiffKernel a b ((2 : ℂ) + (t : ℂ) * Complex.I))
  have hrearrange : ((Z + Q + H₁ - H₂) + R) - (h : ℂ) = ((Z + Q) + (H₁ - H₂ + R)) - (h : ℂ) := by
    ring
  change ‖((Z + Q + H₁ - H₂) + R) - (h : ℂ)‖ ≤ _
  rw [hrearrange]
  have htri1 := norm_sub_le ((Z + Q) + (H₁ - H₂ + R)) (h : ℂ)
  have htri2 := norm_add_le (Z + Q) (H₁ - H₂ + R)
  have htri3 := norm_add_le Z Q
  have hZ_norm : ‖Z‖ ≤ 5300 * C₀ * h * h * (Real.log x) ^ 2 := by
    dsimp [Z]; rw [norm_neg]; exact hzero_sum_bnd
  have hQ_norm : ‖Q‖ ≤ 300 * C₁ * h * h * (Real.log x) ^ 2 := by
    dsimp [Q, h] at hB_quarter_bnd ⊢; exact hB_quarter_bnd
  have hC_tail_norm : ‖H₁ - H₂ + R‖ ≤ 20000 * C₁ := hC_tail_bnd
  have hnorm_h : ‖(h : ℂ)‖ = h := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have hC_tail_mul : 20000 * C₁ ≤ 20000 * C₁ * h * h * (Real.log x) ^ 2 := by
    calc 20000 * C₁ = (20000 * C₁) * 1 := by ring
      _ ≤ (20000 * C₁) * (h * h * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left h1_le_hhlog (by positivity)
      _ = 20000 * C₁ * h * h * (Real.log x) ^ 2 := by ring
  linarith only [htri1, htri2, htri3, hZ_norm, hQ_norm, hC_tail_norm, hC_tail_mul, hnorm_h, h_le_hhlog]

private lemma exists_abs_psi_sub_self_le_of_rh (hRH : RiemannHypothesis) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hVert, hDecomp⟩ := exists_quarterLine_zero_factorization_of_rh hRH
  set A₀ : ℝ := 20300 * C₁ + 5300 * C₀ + 1
  have hA₀_nn : 0 ≤ A₀ := by dsimp [A₀]; positivity
  set A : ℝ := max (A₀ + 1) 4000000
  refine ⟨A, by positivity, fun x hx2 ↦ ?_⟩
  rcases lt_or_ge x 250000 with hx_lt | hx_ge
  · have hx_nn : 0 ≤ x := by linarith
    have hpsi_nn : 0 ≤ Chebyshev.psi x := by
      unfold Chebyshev.psi
      exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    have hpsi_le : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
      Chebyshev.psi_le_const_mul_self hx_nn
    have hlog4_le : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have h2 := Real.log_two_lt_d9
      norm_num
      linarith
    have hpsi_abs : |Chebyshev.psi x - x| ≤ 1500000 := by
      have h1 : Chebyshev.psi x ≤ 6 * x := by nlinarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsqrt_ge1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlogx_gt : (0.69 : ℝ) ≤ Real.log x := by
      have h1 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
      linarith [Real.log_two_gt_d9]
    have hlog_sq_ge : (0.4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    have hA_ge : 4000000 ≤ A := le_max_right _ _
    calc |Chebyshev.psi x - x|
        ≤ 1500000 := hpsi_abs
      _ ≤ 4000000 * 1 * 0.4 := by norm_num
      _ ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by gcongr
  · set h : ℝ := Real.sqrt x
    have hx_pos : 0 < x := by linarith
    have hsqrt_pos : 0 < h := Real.sqrt_pos.mpr hx_pos
    have hh500 : 500 ≤ h := by
      have : (500 : ℝ) ^ 2 ≤ x := by linarith
      simpa [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt this
    have hh_le_half : h ≤ x / 2 := by
      have hsq : h * h = x := Real.mul_self_sqrt hx_pos.le
      nlinarith
    have hlogx_gt : 4.8 < Real.log x := by
      have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
      have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
        Real.le_log_of_pow_le (by norm_num) hpow
      have h2 := Real.log_two_gt_d9
      norm_num at hlog7
      linarith
    have hlog_sq_ge1 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
    have hfwd_abs := smoothed_diff_bound_of_rh hC₀ hC₁ hVert hDecomp
      (x := x) (a := x) (b := x + h) hx_ge (by linarith) rfl (by linarith)
    have hbwd_abs := smoothed_diff_bound_of_rh hC₀ hC₁ hVert hDecomp
      (x := x) (a := x - h) (b := x) hx_ge (by linarith) (by ring) (by linarith)
    have hfwd := psi_le_psiOne_forward_diff x hsqrt_pos
    have hbwd := psiOne_backward_diff_le_psi x hsqrt_pos
    have h_upper : Chebyshev.psi x - x ≤ (A₀ + 1) * h * (Real.log x) ^ 2 := by
      have h1 : (psiOne (x + h) - psiOne x) / h - x =
          h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        field_simp [hsqrt_pos.ne']
        ring
      have h2 : ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
          A₀ * h * (Real.log x) ^ 2 := by
        rw [div_le_iff₀ hsqrt_pos]
        have h3 := (abs_le.mp hfwd_abs).2
        linarith
      have hh2_le : h / 2 ≤ h * (Real.log x) ^ 2 := by nlinarith
      linarith
    have h_lower : x - Chebyshev.psi x ≤ (A₀ + 1) * h * (Real.log x) ^ 2 := by
      have h1 : x - (psiOne x - psiOne (x - h)) / h =
          h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        field_simp [hsqrt_pos.ne']
        ring
      have h2 : ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
          A₀ * h * (Real.log x) ^ 2 := by
        rw [div_le_iff₀ hsqrt_pos]
        have h3 := (abs_le.mp hbwd_abs).1
        linarith
      have hh2_le : h / 2 ≤ h * (Real.log x) ^ 2 := by nlinarith
      linarith
    have hA1_le : A₀ + 1 ≤ A := le_max_left _ _
    have hmul_le : (A₀ + 1) * h * (Real.log x) ^ 2 ≤ A * h * (Real.log x) ^ 2 := by
      gcongr
    exact (abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩).trans hmul_le

/-- **T58.1**: Integral comparison bounds on `∑ m ∈ Finset.Ioc 1 M, Real.log m` (`2 ≤ M`):
`M * log M - M + 1 ≤ ∑ m ∈ Ioc 1 M, log m ≤ M * log M - M + 1 + log M`. -/
theorem sum_Ioc_one_log_bounds {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 ≤
        (∑ m ∈ Finset.Ioc 1 M, Real.log (m : ℝ)) ∧
      (∑ m ∈ Finset.Ioc 1 M, Real.log (m : ℝ)) ≤
        (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hIoc : Finset.Ioc 1 2 = {2} := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hIoc, Finset.sum_singleton]
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast
    exact ⟨by linarith, by linarith⟩
  | succ M hM ih =>
    have hIoc : Finset.Ioc 1 (M + 1) = insert (M + 1) (Finset.Ioc 1 M) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Ioc 1 M := by simp
    rw [hIoc, Finset.sum_insert hnot]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hlog_upper : (M : ℝ) * (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) ≤ 1 := by
      have h1 : Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) = Real.log (((M : ℝ) + 1) / (M : ℝ)) :=
        (Real.log_div hM1_pos.ne' hM_pos.ne').symm
      have h2 : Real.log (((M : ℝ) + 1) / (M : ℝ)) ≤ ((M : ℝ) + 1) / (M : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hM1_pos hM_pos)
      have h3 : ((M : ℝ) + 1) / (M : ℝ) - 1 = 1 / (M : ℝ) := by
        field_simp [hM_pos.ne']
        ring
      have h4 : Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) ≤ 1 / (M : ℝ) := by linarith
      calc (M : ℝ) * (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ))
          ≤ (M : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left h4 hM_pos.le
        _ = 1 := by field_simp [hM_pos.ne']
    have hlog_lower : 1 ≤ ((M : ℝ) + 1) * (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) := by
      have h1 : Real.log (M : ℝ) - Real.log ((M : ℝ) + 1) = Real.log ((M : ℝ) / ((M : ℝ) + 1)) :=
        (Real.log_div hM_pos.ne' hM1_pos.ne').symm
      have h2 : Real.log ((M : ℝ) / ((M : ℝ) + 1)) ≤ (M : ℝ) / ((M : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hM_pos hM1_pos)
      have h3 : (M : ℝ) / ((M : ℝ) + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by
        field_simp [hM1_pos.ne']
        ring
      have h4 : 1 / ((M : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) := by linarith
      calc (1 : ℝ) = ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1)) := by field_simp [hM1_pos.ne']
        _ ≤ ((M : ℝ) + 1) * (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left h4 hM1_pos.le
    push_cast
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- **T58.2 (γ-Free Mertens + Harmonic Cancellation via Symmetric Hyperbola on `[1, D^2]`)**:
Given `|Chebyshev.psi x - x| ≤ A * √x * (log x)^2` for `x ≥ 2`, evaluating
`sum_log_Ioc_eq_dirichlet_hyperbola_psi` at `p = 1, U = D ^ 2` (`D ≥ 4`) and dividing by `D ^ 2`
proves `|(∑_{k=2}^D Λ(k)/k) + (∑_{d=2}^D 1/d) - (2 * log D - 1)| ≤ C_M * (log D)^2 / √D` without
ever defining Euler's constant `γ`! -/
theorem mertens_add_harmonic_of_psi_bound {A : ℝ} (hA : 0 ≤ A)
    (hPsi : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2) :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ D : ℕ, 4 ≤ D →
        |(∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) -
            (2 * Real.log (D : ℝ) - 1)| ≤
          C_M * (Real.log (D : ℝ)) ^ 2 / Real.sqrt (D : ℝ) := by
  refine ⟨10 * A + 5, by linarith, fun D hD ↦ ?_⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hsqrt_ge2 : 2 ≤ Real.sqrt (D : ℝ) := by
    have : (2 : ℝ) ^ 2 ≤ (D : ℝ) := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt this
  have hlogD_gt1 : 1 < Real.log (D : ℝ) := by
    have hexp : Real.exp 1 < (D : ℝ) := Real.exp_one_lt_d9.trans (by linarith)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
  have hlogD_le_sq : Real.log (D : ℝ) ≤ (Real.log (D : ℝ)) ^ 2 := by nlinarith
  have h1_le_logD_sq : 1 ≤ (Real.log (D : ℝ)) ^ 2 := by nlinarith
  have hD2_ge2 : 2 ≤ D ^ 2 := by nlinarith
  have hIoc_bnds := sum_Ioc_one_log_bounds hD2_ge2
  have hIoc_err :
      |(∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) -
          (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1)| ≤ 3 * (Real.log (D : ℝ)) ^ 2 := by
    push_cast at hIoc_bnds
    have hlogD2 : Real.log ((D : ℝ) ^ 2) = 2 * Real.log (D : ℝ) := by
      rw [Real.log_pow]
      norm_num
    rw [hlogD2] at hIoc_bnds
    rw [abs_le]
    constructor <;> linarith [hIoc_bnds.1, hIoc_bnds.2]
  have hhyp := sum_log_Ioc_one_sq_hyperbola (by omega : 2 ≤ D)
  set S_lo := ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k * ((D ^ 2 / k : ℕ) : ℝ)
  set S_hi := ∑ d ∈ Finset.Icc 1 D, (Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - Chebyshev.psi (D : ℝ))
  have hpsiD_bnd : |Chebyshev.psi (D : ℝ) - (D : ℝ)| ≤ A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 :=
    hPsi (D : ℝ) (by linarith)
  have hpsiD_le : Chebyshev.psi (D : ℝ) ≤ (D : ℝ) + A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 :=
    by linarith [(abs_le.mp hpsiD_bnd).2]
  have hlo_err :
      |S_lo - (D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)| ≤
        (D : ℝ) + A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
    have hdiff_eq :
        S_lo - (D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) =
          ∑ k ∈ Finset.Icc 2 D,
            ArithmeticFunction.vonMangoldt k * (((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ)) := by
      dsimp [S_lo]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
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
        rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
        linarith
      have habs : |((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc ArithmeticFunction.vonMangoldt k * |((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ)|
          ≤ ArithmeticFunction.vonMangoldt k * 1 :=
            mul_le_mul_of_nonneg_left habs ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt k := mul_one _
    have hsum_abs := (norm_sum_le (Finset.Icc 2 D)
      (fun k ↦ ArithmeticFunction.vonMangoldt k * (((D ^ 2 / k : ℕ) : ℝ) - (D : ℝ) ^ 2 / (k : ℝ)))).trans
      (Finset.sum_le_sum hterm_le)
    rw [Real.norm_eq_abs] at hsum_abs
    have hpsiD_ge : ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k ≤ Chebyshev.psi (D : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢
      omega
    exact hsum_abs.trans (hpsiD_ge.trans hpsiD_le)
  have hhi_main_eq :
      (D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) =
        ∑ d ∈ Finset.Icc 1 D, ((D : ℝ) ^ 2 / (d : ℝ) - (D : ℝ)) := by
    have hIcc : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 D := by simp
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, Finset.mul_sum]
    have hcard_eq : ((D + 1 - 2 : ℕ) : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ D + 1)]
      push_cast
      ring
    rw [hcard_eq]
    have hsum_congr :
        ∑ d ∈ Finset.Icc 2 D, (D : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ)) =
          ∑ d ∈ Finset.Icc 2 D, (D : ℝ) ^ 2 / (d : ℝ) := by
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsum_congr]
    simp only [Nat.cast_one, div_one]
    ring
  have hhi_err :
      |S_hi - (D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)| ≤
        9 * A * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 + (D : ℝ) := by
    rw [hhi_main_eq]
    have hdiff_eq :
        S_hi - ∑ d ∈ Finset.Icc 1 D, ((D : ℝ) ^ 2 / (d : ℝ) - (D : ℝ)) =
          ∑ d ∈ Finset.Icc 1 D,
            ((Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
              (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)) -
              (Chebyshev.psi (D : ℝ) - (D : ℝ))) := by
      dsimp [S_hi]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hdiff_eq]
    have hterm_le : ∀ d ∈ Finset.Icc 1 D,
        ‖(Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
            (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)) -
            (Chebyshev.psi (D : ℝ) - (D : ℝ))‖ ≤
          4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2 * ((1 : ℝ) / Real.sqrt (d : ℝ)) +
            1 + A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
      have hdiv_ge_D : D ≤ D ^ 2 / d := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_
        nlinarith
      have hdiv_ge2 : (2 : ℝ) ≤ ((D ^ 2 / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ D ^ 2 / d)
      have hdiv_le : ((D ^ 2 / d : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (D ^ 2) d : (D ^ 2 / d) * d ≤ D ^ 2)
      have hdiv_le_D2 : ((D ^ 2 / d : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 := by
        have : (D : ℝ) ^ 2 / (d : ℝ) ≤ (D : ℝ) ^ 2 :=
          div_le_self (by positivity) (by exact_mod_cast hd1)
        linarith
      have hpsi_y := hPsi ((D ^ 2 / d : ℕ) : ℝ) hdiv_ge2
      have hsqrt_y : Real.sqrt ((D ^ 2 / d : ℕ) : ℝ) ≤ (D : ℝ) / Real.sqrt (d : ℝ) := by
        have h1 : Real.sqrt ((D ^ 2 / d : ℕ) : ℝ) ≤ Real.sqrt ((D : ℝ) ^ 2 / (d : ℝ)) :=
          Real.sqrt_le_sqrt hdiv_le
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hD_pos.le] at h1
        exact h1
      have hlog_y : Real.log ((D ^ 2 / d : ℕ) : ℝ) ≤ 2 * Real.log (D : ℝ) := by
        have h1 := Real.log_le_log (by linarith) hdiv_le_D2
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlog_y_nn : 0 ≤ Real.log ((D ^ 2 / d : ℕ) : ℝ) := Real.log_nonneg (by linarith)
      have hpsi_y_bnd :
          |Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)| ≤
            4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2 * ((1 : ℝ) / Real.sqrt (d : ℝ)) := by
        calc |Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)|
            ≤ A * Real.sqrt ((D ^ 2 / d : ℕ) : ℝ) * (Real.log ((D ^ 2 / d : ℕ) : ℝ)) ^ 2 := hpsi_y
          _ ≤ A * ((D : ℝ) / Real.sqrt (d : ℝ)) * (2 * Real.log (D : ℝ)) ^ 2 := by gcongr
          _ = 4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2 * ((1 : ℝ) / Real.sqrt (d : ℝ)) := by ring
      have hfl_lower : (D : ℝ) ^ 2 / (d : ℝ) - 1 ≤ ((D ^ 2 / d : ℕ) : ℝ) := by
        have hdm : d * (D ^ 2 / d) + D ^ 2 % d = D ^ 2 := Nat.div_add_mod (D ^ 2) d
        have hmod : D ^ 2 % d < d := Nat.mod_lt (D ^ 2) (by omega)
        have hle_nat : D ^ 2 ≤ (D ^ 2 / d) * d + d := by nlinarith
        have hle_real : (D : ℝ) ^ 2 ≤ ((D ^ 2 / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hle_nat
        rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
        linarith
      have hfl_abs : |((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs]
      have htri1 := abs_sub
        ((Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ)) +
          (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ)))
        (Chebyshev.psi (D : ℝ) - (D : ℝ))
      have htri2 := abs_add_le
        (Chebyshev.psi ((D ^ 2 / d : ℕ) : ℝ) - ((D ^ 2 / d : ℕ) : ℝ))
        (((D ^ 2 / d : ℕ) : ℝ) - (D : ℝ) ^ 2 / (d : ℝ))
      linarith [hpsi_y_bnd, hfl_abs, hpsiD_bnd]
    have hsum_abs := (norm_sum_le (Finset.Icc 1 D) _).trans (Finset.sum_le_sum hterm_le)
    rw [Real.norm_eq_abs] at hsum_abs
    have hsum_rhs :
        ∑ d ∈ Finset.Icc 1 D,
            (4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2 * ((1 : ℝ) / Real.sqrt (d : ℝ)) +
              1 + A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2) =
          (4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2) *
              (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / Real.sqrt (d : ℝ)) +
            (D : ℝ) + (D : ℝ) * (A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
      have hcard : ((D + 1 - 1 : ℕ) : ℝ) = (D : ℝ) := by simp
      rw [hcard]
      ring
    rw [hsum_rhs] at hsum_abs
    have hinv_sqrt := sum_inv_sqrt_Icc_le D
    have hmul_inv : (4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2) *
        (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / Real.sqrt (d : ℝ)) ≤
        8 * A * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
      calc (4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2) *
            (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / Real.sqrt (d : ℝ))
          ≤ (4 * A * (D : ℝ) * (Real.log (D : ℝ)) ^ 2) * (2 * Real.sqrt (D : ℝ)) := by gcongr
        _ = 8 * A * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by ring
    linarith
  have hD_sq_err :
      |(D : ℝ) ^ 2 * ((∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) - (2 * Real.log (D : ℝ) - 1))| ≤
        (10 * A + 5) * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
    have hid :
        (D : ℝ) ^ 2 * ((∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) - (2 * Real.log (D : ℝ) - 1)) =
          ((D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) - S_lo) +
            ((D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) - S_hi) +
            ((∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) -
              (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1)) := by
      rw [hhyp]
      ring
    rw [hid]
    have htri1 := abs_add_le
      (((D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) - S_lo) +
        ((D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) - S_hi))
      ((∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ)) -
        (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1))
    have htri2 := abs_add_le
      ((D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) - S_lo)
      ((D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) - S_hi)
    rw [abs_sub_comm] at hlo_err hhi_err
    have h3_le : 3 * (Real.log (D : ℝ)) ^ 2 ≤ 3 * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
      have h1 : 1 ≤ (D : ℝ) * Real.sqrt (D : ℝ) := by nlinarith only [hD_ge4, hsqrt_ge2]
      nlinarith only [h1, sq_nonneg (Real.log (D : ℝ))]
    have h2D_le : 2 * (D : ℝ) ≤ 2 * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
      have h1 : 1 ≤ Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
        nlinarith only [hsqrt_ge2, h1_le_logD_sq]
      nlinarith only [h1, hD_pos]
    have hA_le : A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 ≤
        A * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
      have hnn : 0 ≤ A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by positivity
      calc A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2
          = 1 * (A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2) := by ring
        _ ≤ (D : ℝ) * (A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hD_ge4]) hnn
        _ = A * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by ring
    calc |(D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) - S_lo +
            ((D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) - S_hi) +
            (∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ) -
              (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1))|
        ≤ |(D : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ) - S_lo| +
            |(D : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) - S_hi| +
            |∑ m ∈ Finset.Ioc 1 (D ^ 2), Real.log (m : ℝ) -
              (D : ℝ) ^ 2 * (2 * Real.log (D : ℝ) - 1)| :=
          htri1.trans (add_le_add htri2 le_rfl)
      _ ≤ ((D : ℝ) + A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2) +
            (9 * A * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 + (D : ℝ)) +
            3 * (Real.log (D : ℝ)) ^ 2 := add_le_add (add_le_add hlo_err hhi_err) hIoc_err
      _ ≤ (10 * A + 5) * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
          linarith only [h3_le, h2D_le, hA_le]
  have hD2_pos : 0 < (D : ℝ) ^ 2 := sq_pos_of_pos hD_pos
  rw [abs_mul, abs_of_pos hD2_pos] at hD_sq_err
  rw [le_div_iff₀ hsqrt_pos]
  have hmul := div_le_div_of_nonneg_right hD_sq_err hD2_pos.le
  rw [mul_div_cancel_left₀ _ hD2_pos.ne'] at hmul
  have hsqrt_div :
      (10 * A + 5) * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 / (D : ℝ) ^ 2 *
          Real.sqrt (D : ℝ) =
        (10 * A + 5) * (Real.log (D : ℝ)) ^ 2 := by
    have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt hD_pos.le
    field_simp [hD_pos.ne']
    nlinarith [hsq]
  calc |(∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) - (2 * Real.log (D : ℝ) - 1)| *
          Real.sqrt (D : ℝ)
      ≤ ((10 * A + 5) * (D : ℝ) * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 / (D : ℝ) ^ 2) *
          Real.sqrt (D : ℝ) := mul_le_mul_of_nonneg_right hmul hsqrt_pos.le
    _ = (10 * A + 5) * (Real.log (D : ℝ)) ^ 2 := hsqrt_div

/-- **T58.3 (Endgame Gateway 3I — Centered Cofactor Fluctuation Gateway Under `RiemannHypothesis`)**:
Substitutes `mertens_add_harmonic_of_psi_bound` + `exists_perronPsiLogSqBound` into
`andricaAt_of_symmetric_hyperbola_psi_bound` (`T45c`): all `H * log p_n` and `γ` main terms cancel,
leaving a full `(2 / 5) * H ≈ (4 / 5) * √p_n` positive margin for the centered cofactor sum! -/
theorem exists_centered_cofactor_gateway_of_rh (hRH : RiemannHypothesis) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (2 / 5 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨A, hA_nn, hPsi⟩ := exists_abs_psi_sub_self_le_of_rh hRH
  obtain ⟨C_M, hCM_pos, hMert⟩ := mertens_add_harmonic_of_psi_bound hA_nn hPsi
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  set P₀ : ℝ := max 100000 (max ((25600 : ℝ) ^ 4)
    (max ((6400 * C_M) ^ 8) ((6400 * A) ^ 8)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hp_atTop.eventually_ge_atTop P₀)
  refine ⟨N₀, fun n hn hcentered ↦ ?_⟩
  set p := nthPrime n
  set U := counterexampleUpper n
  set H := andricaSpan n
  set D := Nat.sqrt U
  have hp_ge_P₀ : P₀ ≤ (p : ℝ) := hN₀ n hn
  have hp_ge_100k : (100000 : ℝ) ≤ (p : ℝ) := (le_max_left _ _).trans hp_ge_P₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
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
  have hD_le_sqrt_p_add_one : (D : ℝ) ≤ Real.sqrt (p : ℝ) + 1 := by
    have hD2 : D ^ 2 ≤ U := Nat.sqrt_le' U
    have h1 : (D : ℝ) ^ 2 ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 :=
      le_trans (by exact_mod_cast hD2) hU_le_sq
    nlinarith
  have hD_le_2sqrt : (D : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by linarith
  have hD_le_half_H : (D : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) + 1 := by linarith [hH_bounds.1]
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
  have hp14_ge : (25600 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (25600 : ℝ) ^ 4 ≤ (p : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge_P₀
    have h2 : ((25600 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((25600 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 25600 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hp18_ge_CM : 6400 * C_M ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (6400 * C_M) ^ 8 ≤ (p : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_ge_P₀))
    have h2 : ((6400 * C_M) ^ 8) ^ (1 / 8 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((6400 * C_M) ^ 8) ^ (1 / 8 : ℝ) = 6400 * C_M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hp18_ge_A : 6400 * A ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (6400 * A) ^ 8 ≤ (p : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_ge_P₀))
    have h2 : ((6400 * A) ^ 8) ^ (1 / 8 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((6400 * A) ^ 8) ^ (1 / 8 : ℝ) = 6400 * A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hp14_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hp18_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp_pos _
  have hpiece1 : 2 * (Real.log (U : ℝ)) ^ 2 ≤ (1 / 50 : ℝ) * (H : ℝ) := by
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
    calc 2 * (Real.log (U : ℝ)) ^ 2 ≤ 2 * (64 * (U : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ ≤ 2 * (64 * (2 * (p : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = 256 * (p : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (1 / 25 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
          have : 256 ≤ (1 / 25 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by linarith
          calc 256 * (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 / 25 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right this hp14_pos.le
            _ = _ := by ring
      _ = (1 / 25 : ℝ) * Real.sqrt (p : ℝ) := by rw [mul_assoc, hp12_eq]
      _ ≤ (1 / 50 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hpiece2 : (H : ℝ) * (C_M * (Real.log (D : ℝ)) ^ 2 / Real.sqrt (D : ℝ)) ≤ (1 / 50 : ℝ) * (H : ℝ) := by
    have hlogD_sq := hlog_sq_le_64_rpow (D : ℝ) hD_ge1
    have hD_rpow : (D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (D : ℝ) = ((D : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow]
      have hsq : (D : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) = (D : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hD_pos]; norm_num
      have hD14_pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hD_pos _
      rw [← hsq, div_mul_cancel_left₀ hD14_pos.ne', one_div]
    have hD14_lower : (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (Real.sqrt (p : ℝ) / 2) ^ (1 / 4 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hD_ge_half_sqrt_p (by norm_num)
      have h2 : (Real.sqrt (p : ℝ) / 2) ^ (1 / 4 : ℝ) =
          (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (Real.sqrt_nonneg _) (by norm_num),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le, mul_comm]
        norm_num
      have hhalf_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      nlinarith
    have hinv_le : ((D : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ 2 / (p : ℝ) ^ (1 / 8 : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _) hp18_pos]
      linarith
    have hCM_le : C_M * (Real.log (D : ℝ)) ^ 2 / Real.sqrt (D : ℝ) ≤ 1 / 50 := by
      calc C_M * (Real.log (D : ℝ)) ^ 2 / Real.sqrt (D : ℝ)
          ≤ C_M * (64 * (D : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt (D : ℝ) := by gcongr
        _ = 64 * C_M * ((D : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (D : ℝ)) := by ring
        _ = 64 * C_M * ((D : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by rw [hD_rpow]
        _ ≤ 64 * C_M * (2 / (p : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
        _ = (128 * C_M) / (p : ℝ) ^ (1 / 8 : ℝ) := by ring
        _ ≤ 1 / 50 := by
            rw [div_le_div_iff₀ hp18_pos (by norm_num)]
            linarith
    exact (mul_le_mul_of_nonneg_left hCM_le hH_pos.le).trans_eq (mul_comm _ _)
  have hpiece3 : A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 ≤ (1 / 50 : ℝ) * (H : ℝ) := by
    have hlogD_sq := hlog_sq_le_64_rpow (D : ℝ) hD_ge1
    have hD34_le : Real.sqrt (D : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (p : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 : Real.sqrt (D : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) = (D : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD_pos]; norm_num
      have h2 : (D : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hD_pos.le hD_le_2sqrt (by norm_num)
      have h3 : (2 * Real.sqrt (p : ℝ)) ^ (3 / 4 : ℝ) =
          (2 : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hp_pos.le]
        norm_num
      have h2_34 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        have hpow : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
      have hp38_nn : 0 ≤ (p : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg hp_pos.le _
      rw [h1]
      exact h2.trans (h3 ▸ mul_le_mul_of_nonneg_right h2_34 hp38_nn)
    have hp38_18 : (p : ℝ) ^ (3 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, show (3 / 8 : ℝ) + (1 / 8 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    have hp38_nn : 0 ≤ (p : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg hp_pos.le _
    calc A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2
        ≤ A * Real.sqrt (D : ℝ) * (64 * (D : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = 64 * A * (Real.sqrt (D : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 64 * A * (2 * (p : ℝ) ^ (3 / 8 : ℝ)) := by gcongr
      _ = (128 * A) * (p : ℝ) ^ (3 / 8 : ℝ) := by ring
      _ ≤ ((1 / 50 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ)) * (p : ℝ) ^ (3 / 8 : ℝ) := by
          have : 128 * A ≤ (1 / 50 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this hp38_nn
      _ = (1 / 50 : ℝ) * ((p : ℝ) ^ (3 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = (1 / 50 : ℝ) * Real.sqrt (p : ℝ) := by rw [hp38_18]
      _ ≤ (1 / 50 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hpiece4 : (6 : ℝ) ≤ (1 / 50 : ℝ) * (H : ℝ) := by linarith [hH_bounds.1]
  have hMert_D := hMert D hD_ge4
  have hMert_upper :
      (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        2 * Real.log (D : ℝ) - 1 + C_M * (Real.log (D : ℝ)) ^ 2 / Real.sqrt (D : ℝ) := by
    linarith [(abs_le.mp hMert_D).2]
  have hpsiD_upper :
      Chebyshev.psi (D : ℝ) ≤ (D : ℝ) + A * Real.sqrt (D : ℝ) * (Real.log (D : ℝ)) ^ 2 := by
    have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
    linarith [(abs_le.mp (hPsi (D : ℝ) hD_ge2)).2]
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
  refine andricaAt_of_symmetric_hyperbola_psi_bound ?_
  change 2 * (Real.log (U : ℝ)) ^ 2 +
      (∑ d ∈ Finset.Icc 2 D,
        (Chebyshev.psi ((U / d : ℕ) : ℝ) -
          Chebyshev.psi ((max D (p / d) : ℕ) : ℝ))) +
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
      Chebyshev.psi (D : ℝ) ≤
    (H : ℝ) * Real.log (p : ℝ)
  have hcomb_mert :
      (H : ℝ) * (∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
          (H : ℝ) * (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) ≤
        (H : ℝ) * (2 * Real.log (D : ℝ)) - (H : ℝ) +
          (H : ℝ) * (C_M * (Real.log (D : ℝ)) ^ 2 / Real.sqrt (D : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hMert_upper hH_pos.le
    linarith
  have hcomb_log : (H : ℝ) * (2 * Real.log (D : ℝ)) ≤ (H : ℝ) * Real.log (p : ℝ) + 5 := by
    linarith [hH_log_diff]
  linarith [hcentered, hcof_split, hcomb_mert, hcomb_log, hpsiD_upper, hD_le_half_H,
    hpiece1, hpiece2, hpiece3, hpiece4]

/-- **T58.4**: Direct specialization of `exists_centered_cofactor_gateway_of_rh` under solved GRH
(`[Fact DirichletLNonvanishingRightOfHalf]`). -/
theorem exists_centered_cofactor_gateway_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (2 / 5 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n :=
  exists_centered_cofactor_gateway_of_rh riemannHypothesis

end Andrica

