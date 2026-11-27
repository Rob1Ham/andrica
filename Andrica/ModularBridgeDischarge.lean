import Andrica.PrimesInAP
import Andrica.CramerBridgeDischarge
import Andrica.QuarterLineL2
import Andrica.SelbergBridgeDischarge
import Andrica.DirichletCharQuarterLine
import Andrica.CharSecondDiffBounds
import Andrica.CharSharpL2
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Task `T48` — Orthogonality Reduction & Discharge of `ModularGRHGapBridge` & `ModularSelbergSecondMomentBridge`

Isolated Neon proof task (`Andrica/Tasks/T48_ModularBridgeDischarge.lean`).
Read `research/mathlib_kb/15_wave12_modular_ap_buchstab.md`, `Andrica/PrimesInAP.lean`,
`Andrica/CramerBridgeDischarge.lean`, and `Andrica/SelbergBridgeDischarge.lean` first!

Combines:
1. `DirichletCharacter.sum_char_inv_mul_char_eq ℂ` (`Mathlib.NumberTheory.DirichletCharacter.Orthogonality`)
   splitting `n ≡ a [MOD q]` into `χ = 1` (principal character, differing from `Chebyshev.psi` / `psiOne` only on
   prime powers `p^k` with `p ∣ q`) plus `χ ≠ 1` (`Finset.univ.erase 1`),
2. `exists_secondDiffPsiOne_bound_of_rh` (`CramerBridgeDischarge.lean`) + `hCharPt` (`T47B`) to discharge
   `ModularGRHGapBridge q a c N₀` (`T48.1`), and
3. `exists_symSecondDiff_sharp_L2_of_rh` (`QuarterLineL2.lean`) + `hCharL2` (`T47C`) +
   `eventually_exists_prime_modEq_mem_Ioc` (`PrimesInAP.lean`, bounding large dyadic gaps
   `primeGapModEq q a k ≤ nthPrimeModEq q a k < 2 * X` for `X ≥ X₁(q, a)`) + finite prefix `2 ≤ X < X₀`
   to discharge `ModularSelbergSecondMomentBridge q a C` (`T48.2`)!

Careful note on prime-free progression intervals `(u, b]` (`b = u * (1 + η)^2`):
If `(u, b]` contains NO primes `p ≡ a [MOD q]`, every `n ∈ (u, b]` with `n ≡ a [MOD q]` and `Λ(n) ≠ 0`
is a non-prime (`¬ n.Prime`), so `∑_{u < n ≤ b, n ≡ a [MOD q]} Λ(n) ≤ (Chebyshev.psi b - Chebyshev.theta b) -
(Chebyshev.psi u - Chebyshev.theta u) ≤ 2 * (1 + η * √u) * (Real.log (2 * b)) ^ 2`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-! ### Common Modular Orthogonality & Ramp Helpers -/

private noncomputable def psiModEq (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt n

private noncomputable def thetaModEq (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ a [MOD q]),
    Real.log (p : ℝ)

private noncomputable def psiOneModEq (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))

private noncomputable def psiOneNonCoprime (q : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬ n.Coprime q),
    ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))

private noncomputable def psiOneCharSum (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((x : ℂ) - (n : ℂ))

private noncomputable def fwdDiff2 (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f (x + 2 * h) - 2 * f (x + h) + f x

private noncomputable def fwdDiff2C (f : ℝ → ℂ) (x h : ℝ) : ℂ :=
  f (x + 2 * h) - 2 * f (x + h) + f x

private noncomputable def symDiff2 (f : ℝ → ℝ) (u η : ℝ) : ℝ :=
  f (u * (1 + η) ^ 2) - (2 + η) * f (u * (1 + η)) + (1 + η) * f u

private noncomputable def symDiff2C (f : ℝ → ℂ) (u η : ℝ) : ℂ :=
  f (u * (1 + η) ^ 2) - ((2 + η : ℝ) : ℂ) * f (u * (1 + η)) + ((1 + η : ℝ) : ℂ) * f u

private noncomputable def symSecondDiffPsiOneModEqErr (q a : ℕ) (u η : ℝ) : ℝ :=
  (Nat.totient q : ℝ) * symDiff2 (psiOneModEq q a) u η -
    (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)

private lemma icc_one_eq_ioc_zero (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

open Classical in
private lemma totient_mul_psiOneModEq_eq {q a : ℕ} [NeZero q] (ha : a.Coprime q) (y : ℝ) :
    ((Nat.totient q : ℝ) : ℂ) * (psiOneModEq q a y : ℂ) =
      ((psiOne y - psiOneNonCoprime q y : ℝ) : ℂ) +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ (a : ZMod q)⁻¹ * psiOneCharSum q χ y := by
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hLHS :
      ((Nat.totient q : ℝ) : ℂ) * (psiOneModEq q a y : ℂ) =
        ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          (if n ≡ a [MOD q] then (Nat.totient q : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) := by
    unfold psiOneModEq
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  have hOrth : ∀ n : ℕ,
      (if n ≡ a [MOD q] then (Nat.totient q : ℂ) else 0) =
        ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
    intro n
    have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha_unit (n : ZMod q)
    rw [h]
    congr 1
    rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm]
  have hSum :
      ((Nat.totient q : ℝ) : ℂ) * (psiOneModEq q a y : ℂ) =
        ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ y := by
    rw [hLHS]
    calc
      ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          (if n ≡ a [MOD q] then (Nat.totient q : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ)))
        = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
            (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) := by
            refine Finset.sum_congr rfl fun n _ ↦ by rw [hOrth n]
      _ = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
            ∑ χ : DirichletCharacter ℂ q,
              χ (a : ZMod q)⁻¹ *
                (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = ∑ χ : DirichletCharacter ℂ q,
            ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
              χ (a : ZMod q)⁻¹ *
                (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) :=
            Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ y := by
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            unfold psiOneCharSum
            rw [icc_one_eq_ioc_zero, Finset.mul_sum]
  rw [hSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
  congr 1
  have ha_inv_unit : IsUnit ((a : ZMod q)⁻¹) :=
    ⟨⟨(a : ZMod q)⁻¹, (a : ZMod q),
      (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl,
      by rw [mul_comm]; exact (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl⟩, rfl⟩
  have h1_inv : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 :=
    MulChar.one_apply ha_inv_unit
  have h1_char : ∀ n : ℕ,
      (1 : DirichletCharacter ℂ q) (n : ZMod q) = if n.Coprime q then (1 : ℂ) else 0 := by
    intro n
    split_ifs with hn
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn)
    · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp hn)
  have h1_sum :
      psiOneCharSum q 1 y =
        ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ)) := by
    unfold psiOneCharSum
    rw [icc_one_eq_ioc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [h1_char n]
    split_ifs <;> ring
  have hsplit :
      psiOne y =
        (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * (y - (n : ℝ))) +
        psiOneNonCoprime q y := by
    unfold psiOne psiOneNonCoprime
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊) (fun n ↦ n.Coprime q)
      (fun n ↦ ArithmeticFunction.vonMangoldt n * (y - (n : ℝ)))).symm
  rw [h1_inv, one_mul, h1_sum]
  have hsplitC :
      (psiOne y : ℂ) =
        (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ))) +
        (psiOneNonCoprime q y : ℂ) := by
    have h := congr_arg (fun r : ℝ ↦ (r : ℂ)) hsplit
    push_cast at h
    exact h
  rw [Complex.ofReal_sub, hsplitC]
  ring

private lemma sum_filter_eq_sum_max {P : ℕ → Prop} [DecidablePred P] (f : ℕ → ℝ)
    {y B : ℝ} (hyB : y ≤ B) :
    ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter P, f n * (y - (n : ℝ)) =
      ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter P, f n * max (y - (n : ℝ)) 0 := by
  by_cases hy : y < 0
  · rw [Nat.floor_of_nonpos hy.le, Finset.Ioc_eq_empty_of_le (Nat.zero_le 0),
      Finset.filter_empty, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    rw [max_eq_right (by linarith), mul_zero]
  · push Not at hy
    have hsub : (Finset.Ioc 0 ⌊y⌋₊).filter P ⊆ (Finset.Ioc 0 ⌊B⌋₊).filter P :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyB))
    have hsum1 :
        ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter P, f n * (y - (n : ℝ)) =
          ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter P, f n * max (y - (n : ℝ)) 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ y :=
        (Nat.le_floor_iff hy).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
    rw [hsum1]
    refine Finset.sum_subset hsub fun n hn hn_not ↦ ?_
    have hn_mem := Finset.mem_filter.mp hn
    have hn_pos := (Finset.mem_Ioc.mp hn_mem.1).1
    have hn_gt : ⌊y⌋₊ < n := by
      by_contra hle
      exact hn_not (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn_pos, Nat.le_of_not_lt hle⟩, hn_mem.2⟩)
    have hlt : y < (n : ℝ) := by
      have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]

private lemma psiOneCharSum_eq_sum_max {q : ℕ} (χ : DirichletCharacter ℂ q)
    {y B : ℝ} (hyB : y ≤ B) :
    psiOneCharSum q χ y =
      ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊,
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ) := by
  unfold psiOneCharSum
  rw [icc_one_eq_ioc_zero]
  by_cases hy : y < 0
  · rw [Nat.floor_of_nonpos hy.le, Finset.Ioc_eq_empty_of_le (Nat.zero_le 0), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    rw [max_eq_right (by linarith), Complex.ofReal_zero, mul_zero]
  · push Not at hy
    have hsub : Finset.Ioc 0 ⌊y⌋₊ ⊆ Finset.Ioc 0 ⌊B⌋₊ :=
      Finset.Ioc_subset_Ioc_right (Nat.floor_mono hyB)
    have hsum1 :
        ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((y : ℂ) - (n : ℂ)) =
          ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
            χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Finset.mem_Ioc.mp hn).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
      push_cast
      rfl
    rw [hsum1]
    refine Finset.sum_subset hsub fun n hn hn_not ↦ ?_
    have hn_pos := (Finset.mem_Ioc.mp hn).1
    have hn_gt : ⌊y⌋₊ < n := by
      by_contra hle
      exact hn_not (Finset.mem_Ioc.mpr ⟨hn_pos, Nat.le_of_not_lt hle⟩)
    have hlt : y < (n : ℝ) := by
      have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    rw [max_eq_right (sub_nonpos.mpr hlt.le), Complex.ofReal_zero, mul_zero]

private lemma fwdDiff2_ramp_bounds (n : ℕ) {x h : ℝ} (hh : 0 ≤ h) :
    0 ≤ fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h ∧
      fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h ≤ h := by
  unfold fwdDiff2
  dsimp
  set a : ℝ := x - (n : ℝ)
  have ha1 : x + h - (n : ℝ) = a + h := by dsimp [a]; ring
  have ha2 : x + 2 * h - (n : ℝ) = a + 2 * h := by dsimp [a]; ring
  rw [ha1, ha2]
  rcases le_or_gt 0 a with ha_nn | ha_neg
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left ha_nn]
    constructor <;> linarith
  · rcases le_or_gt 0 (a + h) with hah_nn | hah_neg
    · rw [max_eq_left (by linarith), max_eq_left hah_nn, max_eq_right ha_neg.le]
      constructor <;> linarith
    · rcases le_or_gt 0 (a + 2 * h) with ha2h_nn | ha2h_neg
      · rw [max_eq_left ha2h_nn, max_eq_right hah_neg.le, max_eq_right ha_neg.le]
        constructor <;> linarith
      · rw [max_eq_right ha2h_neg.le, max_eq_right hah_neg.le, max_eq_right ha_neg.le]
        constructor <;> linarith

private lemma fwdDiff2_ramp_eq_zero_of_le (n : ℕ) {x h : ℝ} (hh : 0 ≤ h) (hn : (n : ℝ) ≤ x) :
    fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h = 0 := by
  unfold fwdDiff2
  dsimp
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma vonMangoldt_noncoprime_dvd_bound {q n : ℕ} [NeZero q]
    (hnc : ¬ n.Coprime q) (hvm : ArithmeticFunction.vonMangoldt n ≠ 0) :
    ∃ r k : ℕ, r.Prime ∧ r ∣ q ∧ r ∈ Finset.Icc 2 q ∧ 0 < k ∧ r ^ k = n ∧
      ArithmeticFunction.vonMangoldt n ≤ Real.log (q : ℝ) := by
  have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm
  rcases hpp with ⟨r, k, hr_nat_prime, hk_pos, hrk⟩
  have hr : r.Prime := Nat.prime_iff.mpr hr_nat_prime
  have hrc : ¬ r.Coprime q := by
    intro hcop
    apply hnc
    rw [← hrk]
    exact hcop.pow_left k
  have hdvd : r ∣ q := (hr.coprime_iff_not_dvd).not_left.mp hrc
  have hle : r ≤ q := Nat.le_of_dvd (NeZero.pos q) hdvd
  have hvm_eq : ArithmeticFunction.vonMangoldt n = Real.log (r : ℝ) := by
    rw [← hrk, ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hr]
  have hlog_le : Real.log (r : ℝ) ≤ Real.log (q : ℝ) := by
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast hr.pos
    · exact_mod_cast hle
  exact ⟨r, k, hr, hdvd, Finset.mem_Icc.mpr ⟨hr.two_le, hle⟩, hk_pos, hrk, hvm_eq.le.trans hlog_le⟩

/-! ### Part 1 (`T48.1`): Discharge of `ModularGRHGapBridge` -/

private lemma fwdDiff2_psiOneModEq_le_mul_psiModEq_sub {q a : ℕ} {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) :
    fwdDiff2 (psiOneModEq q a) x h ≤ h * (psiModEq q a (x + 2 * h) - psiModEq q a x) := by
  set B : ℝ := x + 2 * h
  have hxB : x ≤ B := by dsimp [B]; linarith
  have hxhB : x + h ≤ B := by dsimp [B]; linarith
  have hx_fl : ⌊x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hxB
  have hsub :
      (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]) ⊆
        (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]) :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hx_fl)
  have hdiff_psi :
      psiModEq q a B - psiModEq q a x =
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n := by
    unfold psiModEq
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    congr 1
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnB⟩, hmod⟩, hnot⟩
      refine ⟨⟨?_, hnB⟩, hmod⟩
      by_contra hle
      exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hmod⟩
    · rintro ⟨⟨hnx, hnB⟩, hmod⟩
      refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnx, hnB⟩, hmod⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      omega
  have hdiff2_eq :
      fwdDiff2 (psiOneModEq q a) x h =
        ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h := by
    unfold fwdDiff2 psiOneModEq
    rw [sum_filter_eq_sum_max _ le_rfl, sum_filter_eq_sum_max _ hxhB,
      sum_filter_eq_sum_max _ hxB]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hdiff2_eq, hdiff_psi, Finset.mul_sum]
  rw [← Finset.sum_sdiff hsub]
  have hlow_zero :
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ x :=
      (Nat.le_floor_iff hx).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    rw [fwdDiff2_ramp_eq_zero_of_le n hh.le hn_le, mul_zero]
  rw [hlow_zero, add_zero]
  have hsdiff_eq :
      (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]) \
          (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ n ≡ a [MOD q]) =
        (Finset.Ioc ⌊x⌋₊ ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnB⟩, hmod⟩, hnot⟩
      refine ⟨⟨?_, hnB⟩, hmod⟩
      by_contra hle
      exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hmod⟩
    · rintro ⟨⟨hnx, hnB⟩, hmod⟩
      refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnx, hnB⟩, hmod⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      omega
  rw [hsdiff_eq]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hle := (fwdDiff2_ramp_bounds (x := x) n hh.le).2
  calc ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h
      ≤ ArithmeticFunction.vonMangoldt n * h :=
        mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg
    _ = h * ArithmeticFunction.vonMangoldt n := mul_comm _ _

private lemma abs_fwdDiff2_psiOneNonCoprime_le {q : ℕ} [NeZero q] {x h : ℝ}
    (hx : 250000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4) :
    |fwdDiff2 (psiOneNonCoprime q) x h| ≤
      (5 * (q : ℝ) * Real.log (q : ℝ)) * h * Real.sqrt x * Real.log x := by
  set B : ℝ := x + 2 * h
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hxB : x ≤ B := by dsimp [B]; linarith
  have hxhB : x + h ≤ B := by dsimp [B]; linarith
  have hB_le_2x : B ≤ 2 * x := by dsimp [B]; linarith
  have hdiff2_eq :
      fwdDiff2 (psiOneNonCoprime q) x h =
        ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h := by
    unfold fwdDiff2 psiOneNonCoprime
    rw [sum_filter_eq_sum_max _ le_rfl, sum_filter_eq_sum_max _ hxhB,
      sum_filter_eq_sum_max _ hxB]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hdiff2_nn : 0 ≤ fwdDiff2 (psiOneNonCoprime q) x h := by
    rw [hdiff2_eq]
    exact Finset.sum_nonneg fun n _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (fwdDiff2_ramp_bounds (x := x) n hh_pos.le).1
  rw [abs_of_nonneg hdiff2_nn, hdiff2_eq]
  let S : Finset ℕ := (Finset.Ioc 0 ⌊B⌋₊).filter
    (fun n ↦ ¬ n.Coprime q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_sub0 : S ⊆ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ ¬ n.Coprime q) := by
    intro n hn
    have hm := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  have hsum_S :
      ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h =
        ∑ n ∈ S,
          ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h := by
    symm
    refine Finset.sum_subset hS_sub0 fun n hn hnot ↦ ?_
    have hn_mem := Finset.mem_filter.mp hn
    have hvm0 : ArithmeticFunction.vonMangoldt n = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hn_mem.1, hn_mem.2, hne⟩)
    rw [hvm0, zero_mul]
  rw [hsum_S]
  set L : ℕ := Nat.log 2 ⌊B⌋₊
  have hS_sub : S ⊆ ((Finset.Icc 2 q) ×ˢ (Finset.range (L + 1))).image
      (fun rk : ℕ × ℕ ↦ rk.1 ^ rk.2) := by
    intro n hn
    have hn_mem := Finset.mem_filter.mp hn
    have hn_ioc := Finset.mem_Ioc.mp hn_mem.1
    obtain ⟨r, k, hr, _, hr_icc, hk_pos, hrk, _⟩ :=
      vonMangoldt_noncoprime_dvd_bound hn_mem.2.1 hn_mem.2.2
    have hpow2 : 2 ^ k ≤ ⌊B⌋₊ := by
      calc 2 ^ k ≤ r ^ k := Nat.pow_le_pow_left hr.two_le k
        _ = n := hrk
        _ ≤ ⌊B⌋₊ := hn_ioc.2
    have hk_le : k ≤ L := Nat.le_log_of_pow_le (by norm_num) hpow2
    refine Finset.mem_image.mpr ⟨(r, k), Finset.mem_product.mpr ⟨hr_icc, ?_⟩, hrk⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
  have hS_card : S.card ≤ q * (L + 1) := by
    have h1 := Finset.card_le_card hS_sub
    have h2 : (((Finset.Icc 2 q) ×ˢ (Finset.range (L + 1))).image
        (fun rk : ℕ × ℕ ↦ rk.1 ^ rk.2)).card ≤
          ((Finset.Icc 2 q) ×ˢ (Finset.range (L + 1))).card := Finset.card_image_le
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range] at h2
    have h3 : (q + 1 - 2) * (L + 1) ≤ q * (L + 1) := Nat.mul_le_mul_right (L + 1) (by omega)
    exact h1.trans (h2.trans h3)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
  have hterm_le : ∀ n ∈ S,
      ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h ≤
        h * Real.log (q : ℝ) := by
    intro n hn
    have hn_mem := Finset.mem_filter.mp hn
    obtain ⟨_, _, _, _, _, _, _, hvm_le⟩ :=
      vonMangoldt_noncoprime_dvd_bound hn_mem.2.1 hn_mem.2.2
    have hram := (fwdDiff2_ramp_bounds (x := x) n hh_pos.le).2
    calc ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h
        ≤ Real.log (q : ℝ) * h :=
          mul_le_mul hvm_le hram (fwdDiff2_ramp_bounds (x := x) n hh_pos.le).1 hlog_q_nn
      _ = h * Real.log (q : ℝ) := by ring
  have hsum_bound :
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h ≤
        ((q : ℝ) * ((L : ℝ) + 1)) * (h * Real.log (q : ℝ)) := by
    calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h
        ≤ ∑ _n ∈ S, (h * Real.log (q : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * (h * Real.log (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q : ℝ) * ((L : ℝ) + 1)) * (h * Real.log (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hh_pos.le hlog_q_nn)
          exact_mod_cast hS_card
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hhalf_log2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp1 : Real.exp 1 ≤ x := (Real.exp_one_lt_d9.le).trans (by linarith)
  have hlog_x_ge1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hexp1
  have hL_bound : (L : ℝ) + 1 ≤ 5 * Real.log x := by
    have hB_ge2 : (2 : ℝ) ≤ B := by linarith
    have hB_fl_ne : ⌊B⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have h2L : (2 : ℝ) ^ L ≤ B := by
      have h1 : (2 : ℝ) ^ L ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hB_fl_ne
      exact h1.trans (Nat.floor_le (by linarith))
    have hlogL : (L : ℝ) * Real.log 2 ≤ Real.log B := Real.le_log_of_pow_le (by norm_num) h2L
    have hL_div : (L : ℝ) ≤ Real.log B / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hlogL
    have hlogB_le : Real.log B ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hB_le_2x
    have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) hx_pos.ne'
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hdiv_le : Real.log B / Real.log 2 ≤ 2 * Real.log B := by
      rw [div_le_iff₀ hlog2_pos]
      have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
      nlinarith
    linarith
  have hsqrt_x_ge1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * fwdDiff2 (fun y ↦ max (y - (n : ℝ)) 0) x h
      ≤ ((q : ℝ) * ((L : ℝ) + 1)) * (h * Real.log (q : ℝ)) := hsum_bound
    _ ≤ ((q : ℝ) * (5 * Real.log x)) * (h * Real.log (q : ℝ)) := by gcongr
    _ = ((5 * (q : ℝ) * Real.log (q : ℝ)) * h * Real.log x) * 1 := by ring
    _ ≤ ((5 * (q : ℝ) * Real.log (q : ℝ)) * h * Real.log x) * Real.sqrt x := by
        refine mul_le_mul_of_nonneg_left hsqrt_x_ge1 ?_
        have : 0 ≤ Real.log x := by linarith
        positivity
    _ = (5 * (q : ℝ) * Real.log (q : ℝ)) * h * Real.sqrt x * Real.log x := by ring

private lemma modularGRHGapBridge_of_uniform_bound {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {B_tot : ℝ} (hB_tot_nn : 0 ≤ B_tot)
    (hBound : ∀ {x h : ℝ}, 250000 ≤ x → 1 ≤ h → h ≤ x / 4 →
      |(Nat.totient q : ℝ) * fwdDiff2 (psiOneModEq q a) x h - h ^ 2| ≤
        B_tot * h * Real.sqrt x * Real.log x) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (primeGapModEq q a n : ℝ) ≤
        c * (Nat.totient q : ℝ) * Real.sqrt (nthPrimeModEq q a n : ℝ) *
          Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) := by
  set φ : ℝ := (Nat.totient q : ℝ)
  have hφ_ge1 : 1 ≤ φ := by
    dsimp [φ]
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ_pos : 0 < φ := by linarith
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  set K : ℝ := B_tot + 37 * φ
  have hK_pos : 0 < K := by dsimp [K]; linarith
  set c : ℝ := 2 * (B_tot / φ + 37)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set N₀ : ℕ := max 250000 (Nat.ceil ((16 * (K + 1)) ^ 4))
  refine ⟨c, hc_pos, N₀, fun n hn ↦ ?_⟩
  set p : ℝ := (nthPrimeModEq q a n : ℝ)
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
  have hn_le_p : (n : ℝ) ≤ p := by
    dsimp [p, nthPrimeModEq]
    exact_mod_cast (Nat.nth_strictMono hinf).id_le n
  have hp_250k : 250000 ≤ p := by
    have h1 : 250000 ≤ N₀ := le_max_left _ _
    have h2 : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
    linarith
  have hp_pos : 0 < p := by linarith
  have hlog_gt1 : 1 < Real.log p := by
    have hexp1_lt : Real.exp 1 < p := (Real.exp_one_lt_d9.trans (by norm_num)).trans_le hp_250k
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  have hlog_pos : 0 < Real.log p := by linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hceil_le : (16 * (K + 1)) ^ 4 ≤ p := by
    have h1 : Nat.ceil ((16 * (K + 1)) ^ 4) ≤ N₀ := le_max_right _ _
    have h2 : (Nat.ceil ((16 * (K + 1)) ^ 4) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
    exact (Nat.le_ceil _).trans (h2.trans hn_le_p)
  set q4 : ℝ := Real.sqrt (Real.sqrt p)
  have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr hsqrt_pos
  have hq4_sq : q4 ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
  have hq4_pow4 : q4 ^ 4 = p := by
    calc q4 ^ 4 = (q4 ^ 2) ^ 2 := by ring
      _ = (Real.sqrt p) ^ 2 := by rw [hq4_sq]
      _ = p := Real.sq_sqrt hp_pos.le
  have h16_le_q4 : 16 * (K + 1) ≤ q4 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq4_pos.le ?_
    simpa [hq4_pow4] using hceil_le
  have hlog_p_lt : Real.log p < 4 * q4 := by
    have hlog_p_eq : Real.log p = 4 * Real.log q4 := by
      rw [← hq4_pow4, Real.log_pow]
      norm_num
    have hlog_q4_lt : Real.log q4 < q4 :=
      (Real.log_le_sub_one_of_pos hq4_pos).trans_lt (by linarith)
    linarith
  set h : ℝ := K * Real.sqrt p * Real.log p
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hK_ge37 : 37 ≤ K := by dsimp [K]; linarith
  have hsqrt_ge500 : 500 ≤ Real.sqrt p := by
    have h500 : (500 : ℝ) ^ 2 ≤ p := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt h500
  have hh_ge1 : 1 ≤ h := by
    dsimp [h]
    have h1 : 1 ≤ K * Real.sqrt p := by nlinarith
    nlinarith
  have hh_le : h ≤ p / 4 := by
    have h1 : K * Real.log p < K * (4 * q4) := mul_lt_mul_of_pos_left hlog_p_lt hK_pos
    have h2 : K * (4 * q4) ≤ (1 / 4) * (q4 * q4) := by
      calc K * (4 * q4) = (4 * K) * q4 := by ring
        _ ≤ ((1 / 4 : ℝ) * q4) * q4 := mul_le_mul_of_nonneg_right (by linarith) hq4_pos.le
        _ = (1 / 4) * (q4 * q4) := by ring
    have h3 : K * Real.log p < Real.sqrt p / 4 := by linarith [hq4_sq]
    have h4 : h < Real.sqrt p * (Real.sqrt p / 4) := by
      calc h = Real.sqrt p * (K * Real.log p) := by dsimp [h]; ring
        _ < Real.sqrt p * (Real.sqrt p / 4) := mul_lt_mul_of_pos_left h3 hsqrt_pos
    rw [← mul_div_assoc, Real.mul_self_sqrt hp_pos.le] at h4
    exact h4.le
  have hnorm_tot := hBound hp_250k hh_ge1 hh_le
  have h2nd_lower :
      h ^ 2 - B_tot * h * Real.sqrt p * Real.log p ≤ φ * fwdDiff2 (psiOneModEq q a) p h := by
    linarith [(abs_le.mp hnorm_tot).1]
  have hunsmooth := fwdDiff2_psiOneModEq_le_mul_psiModEq_sub (q := q) (a := a) hp_pos.le hh_pos
  have hmul_le :
      (φ * h) * (37 * Real.sqrt p * Real.log p) ≤
        (φ * h) * (psiModEq q a (p + 2 * h) - psiModEq q a p) := by
    have hid : h ^ 2 - B_tot * h * Real.sqrt p * Real.log p =
        (φ * h) * (37 * Real.sqrt p * Real.log p) := by
      dsimp [h, K]
      ring
    have hmul_unsmooth : φ * fwdDiff2 (psiOneModEq q a) p h ≤
        (φ * h) * (psiModEq q a (p + 2 * h) - psiModEq q a p) := by
      have := mul_le_mul_of_nonneg_left hunsmooth hφ_pos.le
      linarith
    linarith
  have hpsi_diff :
      37 * Real.sqrt p * Real.log p ≤ psiModEq q a (p + 2 * h) - psiModEq q a p :=
    le_of_mul_le_mul_left hmul_le (mul_pos hφ_pos hh_pos)
  have htheta_le_psi : thetaModEq q a p ≤ psiModEq q a p := by
    unfold thetaModEq psiModEq
    have hsub :
        (Finset.Ioc 0 ⌊p⌋₊).filter (fun r ↦ r.Prime ∧ r ≡ a [MOD q]) ⊆
          (Finset.Ioc 0 ⌊p⌋₊).filter (fun r ↦ r ≡ a [MOD q]) := by
      intro r hr
      have hm := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
    calc ∑ r ∈ (Finset.Ioc 0 ⌊p⌋₊).filter (fun r ↦ r.Prime ∧ r ≡ a [MOD q]), Real.log (r : ℝ)
        = ∑ r ∈ (Finset.Ioc 0 ⌊p⌋₊).filter (fun r ↦ r.Prime ∧ r ≡ a [MOD q]),
            ArithmeticFunction.vonMangoldt r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hr).2.1]
      _ ≤ ∑ r ∈ (Finset.Ioc 0 ⌊p⌋₊).filter (fun r ↦ r ≡ a [MOD q]),
            ArithmeticFunction.vonMangoldt r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi_sub_theta_mod :
      psiModEq q a (p + 2 * h) - thetaModEq q a (p + 2 * h) ≤
        3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) := by
    have h1 :
        psiModEq q a (p + 2 * h) - thetaModEq q a (p + 2 * h) =
          ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ ¬ r.Prime ∧ r ≡ a [MOD q]),
            ArithmeticFunction.vonMangoldt r := by
      unfold psiModEq thetaModEq
      have hsplit :
          ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r ≡ a [MOD q]),
              ArithmeticFunction.vonMangoldt r =
            (∑ r ∈ ((Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r ≡ a [MOD q])).filter Nat.Prime,
                ArithmeticFunction.vonMangoldt r) +
              ∑ r ∈ ((Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r ≡ a [MOD q])).filter
                  (fun r ↦ ¬ r.Prime),
                ArithmeticFunction.vonMangoldt r :=
        (Finset.sum_filter_add_sum_filter_not _ Nat.Prime _).symm
      have hfilt1 :
          ((Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r ≡ a [MOD q])).filter Nat.Prime =
            (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r.Prime ∧ r ≡ a [MOD q]) := by
        ext r; simp only [Finset.mem_filter]; tauto
      have hfilt2 :
          ((Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r ≡ a [MOD q])).filter (fun r ↦ ¬ r.Prime) =
            (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ ¬ r.Prime ∧ r ≡ a [MOD q]) := by
        ext r; simp only [Finset.mem_filter]; tauto
      have hsum_pr :
          ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r.Prime ∧ r ≡ a [MOD q]),
              ArithmeticFunction.vonMangoldt r =
            ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ r.Prime ∧ r ≡ a [MOD q]),
              Real.log (r : ℝ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hr).2.1]
      rw [hfilt1, hfilt2, hsum_pr] at hsplit
      linarith
    have h2 :
        ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ ¬ r.Prime ∧ r ≡ a [MOD q]),
            ArithmeticFunction.vonMangoldt r ≤
          ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ ¬ r.Prime),
            ArithmeticFunction.vonMangoldt r := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      intro r hr
      have hm := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
    have h3 :
        ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter (fun r ↦ ¬ r.Prime),
            ArithmeticFunction.vonMangoldt r =
          Chebyshev.psi (p + 2 * h) - Chebyshev.theta (p + 2 * h) := by
      rw [Chebyshev.psi, Chebyshev.theta]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊p + 2 * h⌋₊)
        Nat.Prime ArithmeticFunction.vonMangoldt).symm
      have hsum_pr :
          ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter Nat.Prime,
              ArithmeticFunction.vonMangoldt r =
            ∑ r ∈ (Finset.Ioc 0 ⌊p + 2 * h⌋₊).filter Nat.Prime, Real.log (r : ℝ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hr).2]
      rw [hsum_pr] at hsplit
      linarith
    exact h1.trans_le (h2.trans (h3.trans_le (psi_sub_theta_le_explicit (p + 2 * h))))
  have hsqrt_p2h : Real.sqrt (p + 2 * h) ≤ 2 * Real.sqrt p := by
    have hle4p : p + 2 * h ≤ 2 ^ 2 * p := by linarith
    have hsq4p : Real.sqrt (2 ^ 2 * p) = 2 * Real.sqrt p := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt hle4p).trans_eq hsq4p
  have hlog4_lt2 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    norm_num at hlog2_lt1 ⊢
    linarith
  have hcost_lt : 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) <
      37 * Real.sqrt p * Real.log p := by
    have h1 : 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) ≤ 18 * Real.sqrt (p + 2 * h) := by
      have h18 : 3 * (Real.log 4 + 4) ≤ 18 := by linarith
      exact mul_le_mul_of_nonneg_right h18 (Real.sqrt_nonneg _)
    have h2 : 18 * Real.sqrt (p + 2 * h) ≤ 36 * Real.sqrt p := by linarith
    have h3 : 36 * Real.sqrt p < 37 * Real.sqrt p * Real.log p := by nlinarith
    linarith
  have htheta_lt : thetaModEq q a p < thetaModEq q a (p + 2 * h) := by linarith
  obtain ⟨r, hr_prime, hr_mod, hr_mem⟩ := exists_prime_modEq_of_sum_log_lt htheta_lt
  have hr_gt : nthPrimeModEq q a n < r := Nat.cast_lt.mp hr_mem.1
  have hsucc_le : nthPrimeModEq q a (n + 1) ≤ r :=
    (Nat.nth_add_one_le_iff hinf ⟨hr_prime, hr_mod⟩).mpr hr_gt
  have hsucc_le_p2h : (nthPrimeModEq q a (n + 1) : ℝ) ≤ p + 2 * h :=
    (Nat.cast_le.mpr hsucc_le).trans hr_mem.2
  have hgap_cast : (primeGapModEq q a n : ℝ) = (nthPrimeModEq q a (n + 1) : ℝ) - p := by
    unfold primeGapModEq
    rw [Nat.cast_sub (nthPrimeModEq_lt_succ ha n).le]
  have hlog_p_le_qp : Real.log p ≤ Real.log ((q : ℝ) * p) := by
    refine Real.log_le_log hp_pos ?_
    exact le_mul_of_one_le_left hp_pos.le hq_ge1
  have h2K_eq : 2 * K = c * φ := by
    dsimp [c, K]
    field_simp [hφ_pos.ne']
  calc (primeGapModEq q a n : ℝ) ≤ 2 * h := by linarith
    _ = (2 * K) * Real.sqrt p * Real.log p := by dsimp [h]; ring
    _ = c * φ * Real.sqrt p * Real.log p := by rw [h2K_eq]
    _ ≤ c * φ * Real.sqrt p * Real.log ((q : ℝ) * p) := by gcongr

open Classical in
theorem exists_modularGRHGapBridge_of_char_bounds {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (hCharPt : DirichletLNonvanishingRightOfHalf →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ {x h : ℝ}, 100000 ≤ x → 1 ≤ h → h ≤ x / 4 →
          ‖(∑ n ∈ Finset.Icc 1 ⌊x + 2 * h⌋₊,
                χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((x + 2 * h : ℝ) : ℂ) - (n : ℂ))) -
              2 * (∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊,
                χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((x + h : ℝ) : ℂ) - (n : ℂ))) +
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((x : ℂ) - (n : ℂ)))‖ ≤
            B * h * Real.sqrt x * Real.log x) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ModularGRHGapBridge q a c N₀ := by
  by_cases hGRH : DirichletLNonvanishingRightOfHalf
  · have : Fact DirichletLNonvanishingRightOfHalf := ⟨hGRH⟩
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_secondDiffPsiOne_bound_of_rh
    let B_fn : DirichletCharacter ℂ q → ℝ := fun χ ↦
      if hχ : χ = 1 then 0 else Classical.choose (hCharPt hGRH χ hχ)
    have hB_fn_nn : ∀ χ, 0 ≤ B_fn χ := by
      intro χ
      dsimp [B_fn]
      split_ifs with hχ
      · exact le_rfl
      · exact (Classical.choose_spec (hCharPt hGRH χ hχ)).1
    have hB_fn_bound : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ∀ {x h : ℝ}, 100000 ≤ x → 1 ≤ h → h ≤ x / 4 →
          ‖fwdDiff2C (psiOneCharSum q χ) x h‖ ≤ B_fn χ * h * Real.sqrt x * Real.log x := by
      intro χ hχ x h hx hh1 hh2
      have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
      dsimp [B_fn]
      split_ifs with h1
      · exact absurd h1 hne
      · exact (Classical.choose_spec (hCharPt hGRH χ h1)).2 hx hh1 hh2
    set B_chars : ℝ := ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), B_fn χ
    have hB_chars_nn : 0 ≤ B_chars := Finset.sum_nonneg fun χ _ ↦ hB_fn_nn χ
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
    set B_tot : ℝ := B₀ + 5 * (q : ℝ) * Real.log (q : ℝ) + B_chars
    have hB_tot_nn : 0 ≤ B_tot := by dsimp [B_tot]; positivity
    have hBound : ∀ {x h : ℝ}, 250000 ≤ x → 1 ≤ h → h ≤ x / 4 →
        |(Nat.totient q : ℝ) * fwdDiff2 (psiOneModEq q a) x h - h ^ 2| ≤
          B_tot * h * Real.sqrt x * Real.log x := by
      intro x h hx hh1 hh2
      have hx_100k : 100000 ≤ x := by linarith
      have hsplit_eq :
          (((Nat.totient q : ℝ) * fwdDiff2 (psiOneModEq q a) x h - h ^ 2 : ℝ) : ℂ) =
            (((fwdDiff2 psiOne x h - h ^ 2 : ℝ) : ℂ)) -
              (fwdDiff2 (psiOneNonCoprime q) x h : ℂ) +
              ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h := by
        have he0 := totient_mul_psiOneModEq_eq ha x
        have he1 := totient_mul_psiOneModEq_eq ha (x + h)
        have he2 := totient_mul_psiOneModEq_eq ha (x + 2 * h)
        unfold fwdDiff2 fwdDiff2C
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_pow] at he0 he1 he2 ⊢
        have hsum_comb :
            (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * psiOneCharSum q χ (x + 2 * h)) -
              2 * (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * psiOneCharSum q χ (x + h)) +
              (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * psiOneCharSum q χ x) =
              ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ *
                  (psiOneCharSum q χ (x + 2 * h) - 2 * psiOneCharSum q χ (x + h) + psiOneCharSum q χ x) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun χ _ ↦ by ring
        rw [← hsum_comb]
        linear_combination he2 - 2 * he1 + he0
      have hmain : |fwdDiff2 psiOne x h - h ^ 2| ≤ B₀ * h * Real.sqrt x * Real.log x :=
        hB₀ riemannHypothesis hx hh1 hh2
      have hnc : |fwdDiff2 (psiOneNonCoprime q) x h| ≤
          (5 * (q : ℝ) * Real.log (q : ℝ)) * h * Real.sqrt x * Real.log x :=
        abs_fwdDiff2_psiOneNonCoprime_le hx hh1 hh2
      have hchars :
          ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h‖ ≤
            B_chars * h * Real.sqrt x * Real.log x := by
        calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h‖
            ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                ‖χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h‖ := norm_sum_le _ _
          _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                B_fn χ * h * Real.sqrt x * Real.log x := by
              refine Finset.sum_le_sum fun χ hχ ↦ ?_
              rw [norm_mul]
              have hχ_le1 : ‖χ (a : ZMod q)⁻¹‖ ≤ 1 := norm_dirichletCharacter_le_one χ _
              have hχ_bd := hB_fn_bound χ hχ hx_100k hh1 hh2
              calc ‖χ (a : ZMod q)⁻¹‖ * ‖fwdDiff2C (psiOneCharSum q χ) x h‖
                  ≤ 1 * ‖fwdDiff2C (psiOneCharSum q χ) x h‖ :=
                    mul_le_mul_of_nonneg_right hχ_le1 (norm_nonneg _)
                _ = ‖fwdDiff2C (psiOneCharSum q χ) x h‖ := one_mul _
                _ ≤ B_fn χ * h * Real.sqrt x * Real.log x := hχ_bd
          _ = B_chars * h * Real.sqrt x * Real.log x := by
              dsimp [B_chars]
              simp_rw [Finset.sum_mul]
      have hnorm_lhs :
          |(Nat.totient q : ℝ) * fwdDiff2 (psiOneModEq q a) x h - h ^ 2| =
            ‖(((Nat.totient q : ℝ) * fwdDiff2 (psiOneModEq q a) x h - h ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_lhs, hsplit_eq]
      have htri1 := norm_add_le
        (((fwdDiff2 psiOne x h - h ^ 2 : ℝ) : ℂ) - (fwdDiff2 (psiOneNonCoprime q) x h : ℂ))
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h)
      have htri2 := norm_sub_le
        ((fwdDiff2 psiOne x h - h ^ 2 : ℝ) : ℂ) (fwdDiff2 (psiOneNonCoprime q) x h : ℂ)
      have hn1 : ‖((fwdDiff2 psiOne x h - h ^ 2 : ℝ) : ℂ)‖ = |fwdDiff2 psiOne x h - h ^ 2| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hn2 : ‖(fwdDiff2 (psiOneNonCoprime q) x h : ℂ)‖ =
          |fwdDiff2 (psiOneNonCoprime q) x h| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn1, hn2] at htri2
      have htri :
          ‖((fwdDiff2 psiOne x h - h ^ 2 : ℝ) : ℂ) -
              (fwdDiff2 (psiOneNonCoprime q) x h : ℂ) +
              ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h‖ ≤
            |fwdDiff2 psiOne x h - h ^ 2| + |fwdDiff2 (psiOneNonCoprime q) x h| +
              ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h‖ := by
        linarith
      calc ‖((fwdDiff2 psiOne x h - h ^ 2 : ℝ) : ℂ) -
              (fwdDiff2 (psiOneNonCoprime q) x h : ℂ) +
              ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h‖
          ≤ |fwdDiff2 psiOne x h - h ^ 2| + |fwdDiff2 (psiOneNonCoprime q) x h| +
              ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ (a : ZMod q)⁻¹ * fwdDiff2C (psiOneCharSum q χ) x h‖ := htri
        _ ≤ B₀ * h * Real.sqrt x * Real.log x +
              (5 * (q : ℝ) * Real.log (q : ℝ)) * h * Real.sqrt x * Real.log x +
              B_chars * h * Real.sqrt x * Real.log x := add_le_add (add_le_add hmain hnc) hchars
        _ = B_tot * h * Real.sqrt x * Real.log x := by dsimp [B_tot]; ring
    obtain ⟨c, hc_pos, N₀, hBridge⟩ := modularGRHGapBridge_of_uniform_bound ha hB_tot_nn hBound
    exact ⟨c, hc_pos, N₀, fun _ n hn ↦ hBridge n hn⟩
  · exact ⟨1, zero_lt_one, 0, fun h ↦ absurd h hGRH⟩

/-! ### Part 2 (`T48.2`): Discharge of `ModularSelbergSecondMomentBridge` -/

private lemma symDiff2_ramp_bounds (n : ℕ) {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) :
    0 ≤ symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η ∧
      symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η ≤ (1 + η) * η * u := by
  unfold symDiff2
  dsimp
  have h1 : u ≤ u * (1 + η) := le_mul_of_one_le_right hu (by linarith)
  have h2 : u * (1 + η) ≤ u * (1 + η) ^ 2 := by
    have : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hu
  rcases le_or_gt (n : ℝ) u with hnu | hun
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    have heq :
        (u * (1 + η) ^ 2 - (n : ℝ)) - (2 + η) * (u * (1 + η) - (n : ℝ)) + (1 + η) * (u - (n : ℝ)) = 0 := by
      ring
    rw [heq]
    exact ⟨le_rfl, by positivity⟩
  · rcases le_or_gt (n : ℝ) (u * (1 + η)) with hnu1 | hu1n
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      have heq :
          (u * (1 + η) ^ 2 - (n : ℝ)) - (2 + η) * (u * (1 + η) - (n : ℝ)) + (1 + η) * 0 =
            (1 + η) * ((n : ℝ) - u) := by
        ring
      rw [heq]
      constructor
      · exact mul_nonneg (by linarith) (by linarith)
      · have hle : (n : ℝ) - u ≤ η * u := by linarith
        calc (1 + η) * ((n : ℝ) - u) ≤ (1 + η) * (η * u) :=
              mul_le_mul_of_nonneg_left hle (by linarith)
          _ = (1 + η) * η * u := by ring
    · rcases le_or_gt (n : ℝ) (u * (1 + η) ^ 2) with hnu2 | hu2n
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        have heq :
            (u * (1 + η) ^ 2 - (n : ℝ)) - (2 + η) * 0 + (1 + η) * 0 =
              u * (1 + η) ^ 2 - (n : ℝ) := by
          ring
        rw [heq]
        constructor
        · linarith
        · have hdiff : u * (1 + η) ^ 2 - u * (1 + η) = (1 + η) * η * u := by ring
          linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        simp only [mul_zero, sub_zero, add_zero]
        exact ⟨le_rfl, by positivity⟩

private lemma symDiff2_ramp_eq_zero_of_le (n : ℕ) {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hn : (n : ℝ) ≤ u) :
    symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η = 0 := by
  unfold symDiff2
  dsimp
  have h1 : u ≤ u * (1 + η) := le_mul_of_one_le_right hu (by linarith)
  have h2 : u * (1 + η) ≤ u * (1 + η) ^ 2 := by
    have : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hu
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma symDiff2_psiOneModEq_le_mul_psiModEq_sub {q a : ℕ} {u η : ℝ}
    (hu : 0 ≤ u) (hη : 0 ≤ η) :
    symDiff2 (psiOneModEq q a) u η ≤
      (1 + η) * η * u * (psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u) := by
  set b : ℝ := u * (1 + η) ^ 2
  have hub : u ≤ b := le_mul_of_one_le_right hu (by nlinarith)
  have hu1b : u * (1 + η) ≤ b := by
    dsimp [b]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hu
  have hu_fl : ⌊u⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hub
  have hsub :
      (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]) ⊆
        (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hu_fl)
  have hsdiff_eq :
      (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) \
          (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]) =
        (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnb⟩, hmod⟩, hnot⟩
      refine ⟨⟨?_, hnb⟩, hmod⟩
      by_contra hle
      exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hmod⟩
    · rintro ⟨⟨hnu, hnb⟩, hmod⟩
      refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hmod⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      omega
  have hdiff_psi :
      psiModEq q a b - psiModEq q a u =
        ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n := by
    unfold psiModEq
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff_eq]
  have hdiff2_eq :
      symDiff2 (psiOneModEq q a) u η =
        ∑ n ∈ (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η := by
    unfold symDiff2 psiOneModEq
    rw [sum_filter_eq_sum_max _ le_rfl, sum_filter_eq_sum_max _ hu1b,
      sum_filter_eq_sum_max _ hub]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hdiff2_eq, hdiff_psi, Finset.mul_sum, ← Finset.sum_sdiff hsub]
  have hlow_zero :
      ∑ n ∈ (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ u :=
      (Nat.le_floor_iff hu).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    rw [symDiff2_ramp_eq_zero_of_le n hu hη hn_le, mul_zero]
  rw [hlow_zero, add_zero, hsdiff_eq]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hle := (symDiff2_ramp_bounds (u := u) (η := η) n hu hη).2
  calc ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η
      ≤ ArithmeticFunction.vonMangoldt n * ((1 + η) * η * u) :=
        mul_le_mul_of_nonneg_left hle ArithmeticFunction.vonMangoldt_nonneg
    _ = (1 + η) * η * u * ArithmeticFunction.vonMangoldt n := mul_comm _ _

open Classical in
private lemma abs_symDiff2_psiOneNonCoprime_le {q : ℕ} [NeZero q] {X u η : ℝ}
    (hX : 100000 ≤ X) (hu1 : X ≤ u) (hu2 : u ≤ 3 * X) (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    |symDiff2 (psiOneNonCoprime q) u η| ≤
      (12 * (q : ℝ) * Real.log (q : ℝ)) * η * X := by
  set b : ℝ := u * (1 + η) ^ 2
  have hX_pos : 0 < X := by linarith
  have hu_pos : 0 < u := by linarith
  have hub : u ≤ b := le_mul_of_one_le_right hu_pos.le (by nlinarith)
  have hu1b : u * (1 + η) ≤ b := by dsimp [b]; exact mul_le_mul_of_nonneg_left (by nlinarith) hu_pos.le
  have hb_le_4u : b ≤ 4 * u := by
    dsimp [b]
    have : (1 + η) ^ 2 ≤ 4 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left this hu_pos.le
    linarith
  have hdiff2_eq :
      symDiff2 (psiOneNonCoprime q) u η =
        ∑ n ∈ (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η := by
    unfold symDiff2 psiOneNonCoprime
    rw [sum_filter_eq_sum_max _ le_rfl, sum_filter_eq_sum_max _ hu1b,
      sum_filter_eq_sum_max _ hub]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hdiff2_nn : 0 ≤ symDiff2 (psiOneNonCoprime q) u η := by
    rw [hdiff2_eq]
    exact Finset.sum_nonneg fun n _ ↦
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (symDiff2_ramp_bounds (u := u) (η := η) n hu_pos.le hη0.le).1
  rw [abs_of_nonneg hdiff2_nn, hdiff2_eq]
  have hsub_fl :
      (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Coprime q) ⊆
        (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hub))
  rw [← Finset.sum_sdiff hsub_fl]
  have hlow_zero :
      ∑ n ∈ (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ u :=
      (Nat.le_floor_iff hu_pos.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    rw [symDiff2_ramp_eq_zero_of_le n hu_pos.le hη0.le hn_le, mul_zero]
  rw [hlow_zero, add_zero]
  have hsdiff_eq :
      (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) \
          (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Coprime q) =
        (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hn0, hnb⟩, hnc⟩, hnot⟩
      refine ⟨⟨?_, hnb⟩, hnc⟩
      by_contra hle
      exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hnc⟩
    · rintro ⟨⟨hnu, hnb⟩, hnc⟩
      refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hnc⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      omega
  rw [hsdiff_eq]
  let S : Finset ℕ := (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter
    (fun n ↦ ¬ n.Coprime q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_sub0 : S ⊆ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q) := by
    intro n hn
    have hm := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
  have hsum_S :
      ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η =
        ∑ n ∈ S,
          ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η := by
    symm
    refine Finset.sum_subset hS_sub0 fun n hn hnot ↦ ?_
    have hn_mem := Finset.mem_filter.mp hn
    have hvm0 : ArithmeticFunction.vonMangoldt n = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hn_mem.1, hn_mem.2, hne⟩)
    rw [hvm0, zero_mul]
  rw [hsum_S]
  let Sr : ℕ → Finset ℕ := fun r ↦
    (Finset.Ioc ⌊u⌋₊ ⌊4 * u⌋₊).filter (fun n ↦ ∃ k : ℕ, 0 < k ∧ r ^ k = n)
  have hS_sub_union : S ⊆ (Finset.Icc 2 q).biUnion Sr := by
    intro n hn
    have hn_mem := Finset.mem_filter.mp hn
    have hn_ioc := Finset.mem_Ioc.mp hn_mem.1
    obtain ⟨r, k, _, _, hr_icc, hk_pos, hrk, _⟩ :=
      vonMangoldt_noncoprime_dvd_bound hn_mem.2.1 hn_mem.2.2
    refine Finset.mem_biUnion.mpr ⟨r, hr_icc, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨hn_ioc.1, hn_ioc.2.trans (Nat.floor_mono hb_le_4u)⟩, k, hk_pos, hrk⟩
  have hSr_card : ∀ r ∈ Finset.Icc 2 q, (Sr r).card ≤ 2 := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases hne : (Sr r).Nonempty
    · set n₀ : ℕ := (Sr r).min' hne
      have hn₀_mem : n₀ ∈ Sr r := Finset.min'_mem _ hne
      have hn₀_filt := Finset.mem_filter.mp hn₀_mem
      have hn₀_ioc := Finset.mem_Ioc.mp hn₀_filt.1
      obtain ⟨k₀, hk₀_pos, hrk₀⟩ := hn₀_filt.2
      have hu_lt_n₀ : u < (n₀ : ℝ) := by
        have h1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ioc.1
        linarith
      have hSr_sub2 : Sr r ⊆ ({r ^ k₀, r ^ (k₀ + 1)} : Finset ℕ) := by
        intro n hn
        have hn_filt := Finset.mem_filter.mp hn
        have hn_ioc := Finset.mem_Ioc.mp hn_filt.1
        obtain ⟨k, _, hrk⟩ := hn_filt.2
        have hn₀_le_n : n₀ ≤ n := Finset.min'_le _ n hn
        have hk₀_le_k : k₀ ≤ k := by
          by_contra hlt
          have hlt' : k < k₀ := Nat.lt_of_not_le hlt
          have hpow_lt : r ^ k < r ^ k₀ := Nat.pow_lt_pow_right (by omega) hlt'
          omega
        have hk_lt : k < k₀ + 2 := by
          by_contra hge
          have hge' : k₀ + 2 ≤ k := Nat.le_of_not_lt hge
          have h4n₀ : 4 * n₀ ≤ n := by
            calc 4 * n₀ = 2 ^ 2 * r ^ k₀ := by rw [hrk₀]
              _ ≤ r ^ 2 * r ^ k₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr2 2)
              _ = r ^ (k₀ + 2) := by rw [← pow_add]; ring_nf
              _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hge'
              _ = n := hrk
          have hn_le_4u : (n : ℝ) ≤ 4 * u :=
            (Nat.cast_le.mpr hn_ioc.2).trans (Nat.floor_le (by positivity))
          have h4n₀_real : 4 * (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4n₀
          linarith
        have hcases : k = k₀ ∨ k = k₀ + 1 := by omega
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with hk_eq | hk_eq
        · left; rw [← hrk, hk_eq, hrk₀]
        · right; rw [← hrk, hk_eq]
      exact (Finset.card_le_card hSr_sub2).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      norm_num
  have hS_card : S.card ≤ 2 * q := by
    calc S.card ≤ ((Finset.Icc 2 q).biUnion Sr).card := Finset.card_le_card hS_sub_union
      _ ≤ ∑ r ∈ Finset.Icc 2 q, (Sr r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.Icc 2 q, 2 := Finset.sum_le_sum hSr_card
      _ = (Finset.Icc 2 q).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * q := by rw [Nat.card_Icc]; omega
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
  have hterm_le : ∀ n ∈ S,
      ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η ≤
        (6 * Real.log (q : ℝ)) * η * X := by
    intro n hn
    have hn_mem := Finset.mem_filter.mp hn
    obtain ⟨_, _, _, _, _, _, _, hvm_le⟩ :=
      vonMangoldt_noncoprime_dvd_bound hn_mem.2.1 hn_mem.2.2
    have hram := (symDiff2_ramp_bounds (u := u) (η := η) n hu_pos.le hη0.le).2
    have hram_le : (1 + η) * η * u ≤ 6 * η * X := by
      have h1 : 1 + η ≤ 2 := by linarith
      have h2 : (1 + η) * η * u ≤ 2 * η * (3 * X) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hη0.le) hu2 hu_pos.le (by positivity)
      linarith
    calc ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η
        ≤ Real.log (q : ℝ) * ((1 + η) * η * u) :=
          mul_le_mul hvm_le hram
            (symDiff2_ramp_bounds (u := u) (η := η) n hu_pos.le hη0.le).1 hlog_q_nn
      _ ≤ Real.log (q : ℝ) * (6 * η * X) := mul_le_mul_of_nonneg_left hram_le hlog_q_nn
      _ = (6 * Real.log (q : ℝ)) * η * X := by ring
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * symDiff2 (fun y ↦ max (y - (n : ℝ)) 0) u η
      ≤ ∑ _n ∈ S, ((6 * Real.log (q : ℝ)) * η * X) := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * ((6 * Real.log (q : ℝ)) * η * X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (q : ℝ)) * ((6 * Real.log (q : ℝ)) * η * X) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hS_card
    _ = (12 * (q : ℝ) * Real.log (q : ℝ)) * η * X := by ring

private lemma integrableOn_finset_sum_Icc {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Icc a b)) :
    MeasureTheory.IntegrableOn (fun u ↦ ∑ i ∈ s, f i u) (Set.Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have h1 : MeasureTheory.IntegrableOn (f i) (Set.Icc a b) :=
        hf i (Finset.mem_insert_self i s)
      have h2 : MeasureTheory.IntegrableOn (fun u ↦ ∑ j ∈ s, f j u) (Set.Icc a b) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hsum : (fun u ↦ ∑ j ∈ insert i s, f j u) = fun u ↦ f i u + ∑ j ∈ s, f j u := by
        ext u
        exact Finset.sum_insert hi
      rw [hsum]
      exact h1.add h2

private lemma setIntegral_finset_sum_Icc {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Icc a b)) :
    (∫ u : ℝ in Set.Icc a b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ in Set.Icc a b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have h1 : MeasureTheory.IntegrableOn (f i) (Set.Icc a b) :=
        hf i (Finset.mem_insert_self i s)
      have h2 : MeasureTheory.IntegrableOn (fun u ↦ ∑ j ∈ s, f j u) (Set.Icc a b) :=
        integrableOn_finset_sum_Icc s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hsum : (fun u ↦ ∑ j ∈ insert i s, f j u) = fun u ↦ f i u + ∑ j ∈ s, f j u := by
        ext u
        exact Finset.sum_insert hi
      rw [hsum, MeasureTheory.integral_add h1 h2, Finset.sum_insert hi,
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

open Classical in
private lemma exists_symSecondDiffPsiOneModEqErr_L2 {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hCharL2 : DirichletLNonvanishingRightOfHalf →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
          (∫ u : ℝ in Set.Icc X (3 * X),
            ‖(∑ n ∈ Finset.Icc 1 ⌊u * (1 + η) ^ 2⌋₊,
                  χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((u * (1 + η) ^ 2 : ℝ) : ℂ) - (n : ℂ))) -
                ((2 + η : ℝ) : ℂ) *
                  (∑ n ∈ Finset.Icc 1 ⌊u * (1 + η)⌋₊,
                    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((u * (1 + η) : ℝ) : ℂ) - (n : ℂ))) +
                ((1 + η : ℝ) : ℂ) *
                  (∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
                    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((u : ℂ) - (n : ℂ)))‖ ^ 2) ≤
            K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) :
    ∃ K_mod : ℝ, 0 < K_mod ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2) ≤
        K_mod * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
  have : Fact DirichletLNonvanishingRightOfHalf := ⟨hGRH⟩
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_symSecondDiff_sharp_L2_of_rh riemannHypothesis
  let K_fn : DirichletCharacter ℂ q → ℝ := fun χ ↦
    if hχ : χ = 1 then 0 else Classical.choose (hCharL2 hGRH χ hχ)
  have hK_fn_nn : ∀ χ, 0 ≤ K_fn χ := by
    intro χ
    dsimp [K_fn]
    split_ifs with hχ
    · exact le_rfl
    · exact (Classical.choose_spec (hCharL2 hGRH χ hχ)).1.le
  have hK_fn_bound : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
        (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) ≤
          K_fn χ * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    intro χ hχ X η hX hη1 hη2
    have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    dsimp [K_fn]
    split_ifs with h1
    · exact absurd h1 hne
    · exact (Classical.choose_spec (hCharL2 hGRH χ h1)).2 X η hX hη1 hη2
  set s : Finset (DirichletCharacter ℂ q) := Finset.univ.erase 1
  set K_chars : ℝ := ∑ χ ∈ s, K_fn χ
  have hK_chars_nn : 0 ≤ K_chars := Finset.sum_nonneg fun χ _ ↦ hK_fn_nn χ
  set K_nc : ℝ := 288 * ((q : ℝ) * Real.log (q : ℝ)) ^ 2
  have hK_nc_nn : 0 ≤ K_nc := by dsimp [K_nc]; positivity
  set K_mod : ℝ := 3 * K₀ + 3 * K_nc + 3 * (s.card : ℝ) * K_chars
  have hK_mod_pos : 0 < K_mod := by dsimp [K_mod]; positivity
  refine ⟨K_mod, hK_mod_pos, fun X η hX hη1 hη2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (one_div_pos.mpr hX_pos) hη1
  set B : ℝ := 3 * X * (1 + η) ^ 2
  have hu_le_B : ∀ u ∈ Set.Icc X (3 * X),
      u ≤ B ∧ u * (1 + η) ≤ B ∧ u * (1 + η) ^ 2 ≤ B := by
    intro u hu
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith
    have h2 : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · calc u ≤ 3 * X := hu.2
        _ ≤ 3 * X * (1 + η) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    · calc u * (1 + η) ≤ (3 * X) * (1 + η) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
        _ ≤ 3 * X * (1 + η) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    · exact mul_le_mul_of_nonneg_right hu.2 (by positivity)
  have hInt_psiOne : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2) (Set.Icc X (3 * X)) := by
    let g : ℝ → ℝ := fun y ↦
      ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
    let F : ℝ → ℝ := fun u ↦
      ((g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) -
        (2 + η) * (g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) +
        (1 + η) * (g u - (u - 1) ^ 2 / 2)) ^ 2
    have hF_cont : Continuous F := by
      have hc0 : Continuous (fun u : ℝ ↦ g u - (u - 1) ^ 2 / 2) :=
        hg_cont.sub (((continuous_id.sub continuous_const).pow 2).div_const 2)
      have hc1 : Continuous (fun u : ℝ ↦ g (u * (1 + η)) - (u * (1 + η) - 1) ^ 2 / 2) :=
        (hg_cont.comp (continuous_id.mul continuous_const)).sub
          ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
      have hc2 : Continuous (fun u : ℝ ↦ g (u * (1 + η) ^ 2) - (u * (1 + η) ^ 2 - 1) ^ 2 / 2) :=
        (hg_cont.comp (continuous_id.mul continuous_const)).sub
          ((((continuous_id.mul continuous_const).sub continuous_const).pow 2).div_const 2)
      exact ((hc2.sub (continuous_const.mul hc1)).add (continuous_const.mul hc0)).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneErr u η) ^ 2) F (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symSecondDiffPsiOneErr psiOneCentered psiOne
      have h_eq : ∀ {y : ℝ}, y ≤ B →
          (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n * (y - (n : ℝ))) = g y := by
        intro y hyB
        have h := sum_filter_eq_sum_max (P := fun _ ↦ True)
          (fun n ↦ ArithmeticFunction.vonMangoldt n) hyB
        simpa [g] using h
      rw [h_eq hu3', h_eq hu2', h_eq hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hInt_nc : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (symDiff2 (psiOneNonCoprime q) u η) ^ 2) (Set.Icc X (3 * X)) := by
    let g : ℝ → ℝ := fun y ↦
      ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ ¬ n.Coprime q),
        ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
    let F : ℝ → ℝ := fun u ↦ (symDiff2 g u η) ^ 2
    have hF_cont : Continuous F :=
      (((hg_cont.comp (continuous_id.mul continuous_const)).sub
        (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
        (continuous_const.mul hg_cont)).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ (symDiff2 (psiOneNonCoprime q) u η) ^ 2) F
        (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symDiff2 psiOneNonCoprime
      rw [sum_filter_eq_sum_max _ hu3', sum_filter_eq_sum_max _ hu2', sum_filter_eq_sum_max _ hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hInt_char : ∀ χ : DirichletCharacter ℂ q, MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) (Set.Icc X (3 * X)) := by
    intro χ
    let g : ℝ → ℂ := fun y ↦
      ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊,
        χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((max (y - (n : ℝ)) 0 : ℝ) : ℂ)
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_id.sub continuous_const).max continuous_const))
    let F : ℝ → ℝ := fun u ↦ ‖symDiff2C g u η‖ ^ 2
    have hF_cont : Continuous F :=
      ((((hg_cont.comp (continuous_id.mul continuous_const)).sub
        (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
        (continuous_const.mul hg_cont)).norm).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) F
        (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symDiff2C
      rw [psiOneCharSum_eq_sum_max χ hu3', psiOneCharSum_eq_sum_max χ hu2',
        psiOneCharSum_eq_sum_max χ hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hInt_mod : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2) (Set.Icc X (3 * X)) := by
    let g : ℝ → ℝ := fun y ↦
      ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
        ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
    let F : ℝ → ℝ := fun u ↦
      ((Nat.totient q : ℝ) * symDiff2 g u η - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) ^ 2
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun u : ℝ ↦ (Nat.totient q : ℝ) * symDiff2 g u η) :=
        continuous_const.mul (((hg_cont.comp (continuous_id.mul continuous_const)).sub
          (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
          (continuous_const.mul hg_cont))
      have h2 : Continuous (fun u : ℝ ↦ (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) :=
        ((((continuous_const.mul (continuous_id.pow 2)).mul continuous_const).mul
          continuous_const).mul continuous_const)
      exact (h1.sub h2).pow 2
    have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2) F
        (Set.Icc X (3 * X)) := by
      intro u hu
      obtain ⟨hu1', hu2', hu3'⟩ := hu_le_B u hu
      dsimp [F]
      unfold symSecondDiffPsiOneModEqErr symDiff2 psiOneModEq
      rw [sum_filter_eq_sum_max _ hu3', sum_filter_eq_sum_max _ hu2', sum_filter_eq_sum_max _ hu1']
    exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc
  have hpt_bound : ∀ u : ℝ,
      (symSecondDiffPsiOneModEqErr q a u η) ^ 2 ≤
        3 * (symSecondDiffPsiOneErr u η) ^ 2 +
          3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2 +
          3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 := by
    intro u
    have hsplit :
        ((symSecondDiffPsiOneModEqErr q a u η : ℝ) : ℂ) =
          (symSecondDiffPsiOneErr u η : ℂ) -
            (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η := by
      have he0 := totient_mul_psiOneModEq_eq ha u
      have he1 := totient_mul_psiOneModEq_eq ha (u * (1 + η))
      have he2 := totient_mul_psiOneModEq_eq ha (u * (1 + η) ^ 2)
      have hsum_comb :
          (∑ χ ∈ s, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ (u * (1 + η) ^ 2)) -
            ((2 + η : ℝ) : ℂ) * (∑ χ ∈ s, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ (u * (1 + η))) +
            ((1 + η : ℝ) : ℂ) * (∑ χ ∈ s, χ (a : ZMod q)⁻¹ * psiOneCharSum q χ u) =
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ *
              (psiOneCharSum q χ (u * (1 + η) ^ 2) -
                ((2 + η : ℝ) : ℂ) * psiOneCharSum q χ (u * (1 + η)) +
                ((1 + η : ℝ) : ℂ) * psiOneCharSum q χ u) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun χ _ ↦ by ring
      unfold symSecondDiffPsiOneModEqErr symSecondDiffPsiOneErr psiOneCentered
        symDiff2 symDiff2C
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_div] at he0 he1 he2 hsum_comb ⊢
      rw [← hsum_comb]
      have hmain_id' :
          (((u * (1 + η) ^ 2 : ℂ) - 1) ^ 2 / 2 -
              (2 + (η : ℂ)) * ((u * (1 + η) - 1) ^ 2 / 2) +
              (1 + (η : ℂ)) * ((u - 1) ^ 2 / 2)) =
            1 / 2 * (u : ℂ) ^ 2 * (η : ℂ) ^ 2 * (1 + (η : ℂ)) * (2 + (η : ℂ)) := by
        ring
      linear_combination he2 - (2 + (η : ℂ)) * he1 + (1 + (η : ℂ)) * he0 - hmain_id'
    have hnorm_eq :
        (symSecondDiffPsiOneModEqErr q a u η) ^ 2 =
          ‖((symSecondDiffPsiOneModEqErr q a u η : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq, hsplit]
    set A : ℝ := ‖(symSecondDiffPsiOneErr u η : ℂ)‖
    set B' : ℝ := ‖(symDiff2 (psiOneNonCoprime q) u η : ℂ)‖
    set C' : ℝ := ‖∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖
    have htri1 :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ≤
          ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ)‖ + C' :=
      norm_add_le _ _
    have htri2 :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ)‖ ≤ A + B' :=
      norm_sub_le _ _
    have htri :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ≤ A + B' + C' :=
      by linarith
    have hsq3 :
        ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
            ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 ≤
          3 * A ^ 2 + 3 * B' ^ 2 + 3 * C' ^ 2 := by
      have h1 : (A + B' + C') ^ 2 ≤ 3 * A ^ 2 + 3 * B' ^ 2 + 3 * C' ^ 2 := by
        nlinarith [sq_nonneg (A - B'), sq_nonneg (B' - C'), sq_nonneg (C' - A)]
      have h2 :
          ‖(symSecondDiffPsiOneErr u η : ℂ) - (symDiff2 (psiOneNonCoprime q) u η : ℂ) +
              ∑ χ ∈ s, χ (a : ZMod q)⁻¹ * symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 ≤
            (A + B' + C') ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact h2.trans h1
    have hA_eq : A ^ 2 = (symSecondDiffPsiOneErr u η) ^ 2 := by
      dsimp [A]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hB_eq : B' ^ 2 = (symDiff2 (psiOneNonCoprime q) u η) ^ 2 := by
      dsimp [B']; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hC_le : C' ^ 2 ≤ (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 := by
      have h1 : C' ≤ ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ := by
        dsimp [C']
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
        rw [norm_mul]
        calc ‖χ (a : ZMod q)⁻¹‖ * ‖symDiff2C (psiOneCharSum q χ) u η‖
            ≤ 1 * ‖symDiff2C (psiOneCharSum q χ) u η‖ :=
              mul_le_mul_of_nonneg_right (norm_dirichletCharacter_le_one χ _) (norm_nonneg _)
          _ = ‖symDiff2C (psiOneCharSum q χ) u η‖ := one_mul _
      have h2 : C' ^ 2 ≤ (∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (sq_sum_le_card_mul_sum_sq)
    rw [hA_eq, hB_eq] at hsq3
    nlinarith
  have hInt_sum_chars : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) (Set.Icc X (3 * X)) :=
    integrableOn_finset_sum_Icc s (fun χ u ↦ ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
      fun χ _ ↦ hInt_char χ
  have hInt_rhs : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ 3 * (symSecondDiffPsiOneErr u η) ^ 2 +
        3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2 +
        3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
      (Set.Icc X (3 * X)) :=
    ((hInt_psiOne.const_mul 3).add (hInt_nc.const_mul 3)).add
      (hInt_sum_chars.const_mul (3 * (s.card : ℝ)))
  have hInt_mono :
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2) ≤
        3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
          3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
          3 * (s.card : ℝ) *
            ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) := by
    have h1 := MeasureTheory.setIntegral_mono_on hInt_mod hInt_rhs measurableSet_Icc
      fun u _ ↦ hpt_bound u
    have hAB : MeasureTheory.IntegrableOn
        (fun u : ℝ ↦ 3 * (symSecondDiffPsiOneErr u η) ^ 2 +
          3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) (Set.Icc X (3 * X)) :=
      (hInt_psiOne.const_mul 3).add (hInt_nc.const_mul 3)
    have h2 :
        (∫ u : ℝ in Set.Icc X (3 * X),
            3 * (symSecondDiffPsiOneErr u η) ^ 2 +
              3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2 +
              3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) =
          3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
            3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
            3 * (s.card : ℝ) *
              ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) := by
      calc (∫ u : ℝ in Set.Icc X (3 * X),
              (3 * (symSecondDiffPsiOneErr u η) ^ 2 +
                3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
                3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
          = (∫ u : ℝ in Set.Icc X (3 * X),
                3 * (symSecondDiffPsiOneErr u η) ^ 2 +
                  3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
              ∫ u : ℝ in Set.Icc X (3 * X),
                3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 :=
            MeasureTheory.integral_add hAB (hInt_sum_chars.const_mul (3 * (s.card : ℝ)))
        _ = ((∫ u : ℝ in Set.Icc X (3 * X), 3 * (symSecondDiffPsiOneErr u η) ^ 2) +
                ∫ u : ℝ in Set.Icc X (3 * X), 3 * (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
              ∫ u : ℝ in Set.Icc X (3 * X),
                3 * (s.card : ℝ) * ∑ χ ∈ s, ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2 := by
            congr 1
            exact MeasureTheory.integral_add (hInt_psiOne.const_mul 3) (hInt_nc.const_mul 3)
        _ = 3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
              3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
              3 * (s.card : ℝ) *
                ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const_mul,
              setIntegral_finset_sum_Icc s _ fun χ _ ↦ hInt_char χ]
    exact h1.trans_eq h2
  have hBound_nc :
      (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) ≤
        K_nc * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    have hconst_int :
        MeasureTheory.IntegrableOn
          (fun _ : ℝ ↦ ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2)
          (Set.Icc X (3 * X)) :=
      MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hm :
        (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) ≤
          ∫ _u : ℝ in Set.Icc X (3 * X), ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on hInt_nc hconst_int measurableSet_Icc fun u hu ↦ ?_
      have habs := abs_symDiff2_psiOneNonCoprime_le (q := q) hX hu.1 hu.2 hη_pos hη2
      calc (symDiff2 (psiOneNonCoprime q) u η) ^ 2
          = |symDiff2 (psiOneNonCoprime q) u η| ^ 2 := (sq_abs _).symm
        _ ≤ ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hvol : MeasureTheory.volume.real (Set.Icc X (3 * X)) = 2 * X := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hexp1 : Real.exp 1 ≤ X := (Real.exp_one_lt_d9.le).trans (by linarith)
    have hlog_ge1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hexp1
    have h1_le_logsq : 1 ≤ (Real.log X) ^ 2 := one_le_pow₀ hlog_ge1
    have h1_le_Xeta : 1 ≤ X * η := by
      have := mul_le_mul_of_nonneg_left hη1 hX_pos.le
      rwa [mul_one_div_cancel hX_pos.ne'] at this
    calc (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2)
        ≤ ∫ _u : ℝ in Set.Icc X (3 * X), ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 := hm
      _ = MeasureTheory.volume.real (Set.Icc X (3 * X)) *
            ((12 * (q : ℝ) * Real.log (q : ℝ)) * η * X) ^ 2 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = K_nc * X ^ 3 * η ^ 2 := by rw [hvol]; dsimp [K_nc]; ring
      _ = K_nc * X ^ 3 * η ^ 2 * 1 * 1 := by ring
      _ ≤ K_nc * X ^ 3 * η ^ 2 * (X * η) * (Real.log X) ^ 2 := by gcongr
      _ = K_nc * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by ring
  have hBound_psiOne := hK₀ X η hX hη1 hη2
  have hBound_chars :
      ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) ≤
        K_chars * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    calc ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2)
        ≤ ∑ χ ∈ s, K_fn χ * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 :=
          Finset.sum_le_sum fun χ hχ ↦ hK_fn_bound χ hχ X η hX hη1 hη2
      _ = K_chars * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
          dsimp [K_chars]; simp_rw [Finset.sum_mul]
  calc (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2)
      ≤ 3 * (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) +
          3 * (∫ u : ℝ in Set.Icc X (3 * X), (symDiff2 (psiOneNonCoprime q) u η) ^ 2) +
          3 * (s.card : ℝ) *
            ∑ χ ∈ s, (∫ u : ℝ in Set.Icc X (3 * X), ‖symDiff2C (psiOneCharSum q χ) u η‖ ^ 2) :=
        hInt_mono
    _ ≤ 3 * (K₀ * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) +
          3 * (K_nc * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) +
          3 * (s.card : ℝ) * (K_chars * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) := by
        gcongr
    _ = K_mod * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by dsimp [K_mod]; ring

private lemma psiModEq_sub_le_of_primeFree_mul_sq {q a : ℕ} {u η : ℝ}
    (hu : 1 ≤ u) (hη0 : 0 < η) (hη : η ≤ 1 / 4)
    (hno_primes : ∀ p : ℕ, p.Prime → p ≡ a [MOD q] → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2)) :
    psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u ≤
      2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 := by
  set b : ℝ := u * (1 + η) ^ 2
  have hu_pos : 0 < u := by linarith
  have h1η_ge : 1 ≤ 1 + η := by linarith
  have h1η_sq_ge : 1 ≤ (1 + η) ^ 2 := by nlinarith
  have hub : u ≤ b := le_mul_of_one_le_right hu_pos.le h1η_sq_ge
  have hb1 : 1 ≤ b := hu.trans hub
  have hb_pos : 0 < b := by linarith
  have h2b_eq : 2 * u * (1 + η) ^ 2 = 2 * b := by dsimp [b]; ring
  rw [h2b_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlog2b_nonneg : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have hlogb_le_2b : Real.log b ≤ Real.log (2 * b) := Real.log_le_log hb_pos (by linarith)
  have hpsi_sub_theta_diff :
      psiModEq q a b - psiModEq q a u ≤
        (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) := by
    have hsub_mod :
        (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ n ≡ a [MOD q]) ⊆
          (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hub))
    have hmod_eq :
        psiModEq q a b - psiModEq q a u =
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
            ArithmeticFunction.vonMangoldt n := by
      unfold psiModEq
      rw [← Finset.sum_sdiff hsub_mod, add_sub_cancel_right]
      congr 1
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hn0, hnb⟩, hmod⟩, hnot⟩
        refine ⟨⟨?_, hnb⟩, hmod⟩
        by_contra hle
        exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hmod⟩
      · rintro ⟨⟨hnu, hnb⟩, hmod⟩
        refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hmod⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩
        omega
    have hpsi_theta_eq : ∀ y : ℝ,
        Chebyshev.psi y - Chebyshev.theta y =
          ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
      intro y
      rw [Chebyshev.psi, Chebyshev.theta]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊y⌋₊)
        Nat.Prime ArithmeticFunction.vonMangoldt).symm
      have hpr :
          ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
            ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      rw [hpr] at hsplit
      linarith
    have hsub_np :
        (Finset.Ioc 0 ⌊u⌋₊).filter (fun n ↦ ¬ n.Prime) ⊆
          (Finset.Ioc 0 ⌊b⌋₊).filter (fun n ↦ ¬ n.Prime) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hub))
    have hnp_eq :
        (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) =
          ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊b⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
      rw [hpsi_theta_eq b, hpsi_theta_eq u, ← Finset.sum_sdiff hsub_np, add_sub_cancel_right]
      congr 1
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hn0, hnb⟩, hnp⟩, hnot⟩
        refine ⟨⟨?_, hnb⟩, hnp⟩
        by_contra hle
        exact hnot ⟨⟨hn0, Nat.le_of_not_lt hle⟩, hnp⟩
      · rintro ⟨⟨hnu, hnb⟩, hnp⟩
        refine ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hnu, hnb⟩, hnp⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩
        omega
    rw [hmod_eq, hnp_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    have hm := Finset.mem_filter.mp hn
    have hioc := Finset.mem_Ioc.mp hm.1
    refine Finset.mem_filter.mpr ⟨hm.1, ?_⟩
    intro hn_pr
    have hu_lt_n : u < (n : ℝ) := by
      have h1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hioc.1
      linarith
    have hn_le_b : (n : ℝ) ≤ b :=
      (Nat.cast_le.mpr hioc.2).trans (Nat.floor_le hb_pos.le)
    exact hno_primes n hn_pr hm.2 ⟨hu_lt_n, hn_le_b⟩
  set N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNa : ⌊Real.log u / Real.log 2⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hu_pos hub) hlog2_pos.le)
  have hpsi_b :
      Chebyshev.psi b = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hb_pos.le le_rfl
  have hpsi_u :
      Chebyshev.psi u = ∑ k ∈ Finset.Icc 1 N, Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ))) :=
    Chebyshev.psi_eq_sum_theta' hu_pos.le hNa
  by_cases hN0 : N = 0
  · have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    have hb0 : Chebyshev.psi b = 0 := by rw [hpsi_b, hN0, hIcc0, Finset.sum_empty]
    have hu0 : Chebyshev.psi u = 0 := by rw [hpsi_u, hN0, hIcc0, Finset.sum_empty]
    have htb0 : Chebyshev.theta b = 0 := by
      have h1 := Chebyshev.theta_nonneg b
      have h2 := Chebyshev.theta_le_psi b
      linarith
    have htu0 : Chebyshev.theta u = 0 := by
      have h1 := Chebyshev.theta_nonneg u
      have h2 := Chebyshev.theta_le_psi u
      linarith
    calc psiModEq q a b - psiModEq q a u
        ≤ (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) :=
          hpsi_sub_theta_diff
      _ = 0 := by linarith
      _ ≤ 2 * (1 + η * Real.sqrt u) * (Real.log (2 * b)) ^ 2 := by positivity
  · have hN_ge : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    have hdiff_theta_eq :
        (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) =
          ∑ k ∈ Finset.Icc 2 N,
            (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
              Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ)))) := by
      rw [hpsi_b, hpsi_u, hIcc, Finset.sum_insert h1_not, Finset.sum_insert h1_not]
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      have hcancel :
          Chebyshev.theta b + ∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ (1 / (x : ℝ))) -
              Chebyshev.theta b -
            (Chebyshev.theta u + ∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (u ^ (1 / (x : ℝ))) -
              Chebyshev.theta u) =
            (∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ (1 / (x : ℝ)))) -
              ∑ x ∈ Finset.Icc 2 N, Chebyshev.theta (u ^ (1 / (x : ℝ))) := by
        ring
      rw [hcancel, ← Finset.sum_sub_distrib]
    have hterm_le :
        ∀ k ∈ Finset.Icc 2 N,
          Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
            Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ))) ≤
              (1 + η * Real.sqrt u) * Real.log (2 * b) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      set α : ℝ := (1 : ℝ) / (k : ℝ)
      have hα0 : 0 < α := by dsimp [α]; positivity
      have hα_half : α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_real
      have hα1 : α ≤ 1 := by linarith
      have hpow_le : (1 + η) ^ 2 ≤ (1 + η) ^ k := pow_le_pow_right₀ h1η_ge hk2
      have hb_le_pow : b ≤ u * (1 + η) ^ k := mul_le_mul_of_nonneg_left hpow_le hu_pos.le
      have hrpow_le : b ^ α ≤ u ^ α * (1 + η) := by
        calc b ^ α ≤ (u * (1 + η) ^ k) ^ α := Real.rpow_le_rpow hb_pos.le hb_le_pow hα0.le
          _ = u ^ α * ((1 + η) ^ k) ^ α := Real.mul_rpow hu_pos.le (by positivity)
          _ = u ^ α * (1 + η) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + η)]
              have hkα : (k : ℝ) * α = 1 := by dsimp [α]; field_simp [hk_pos.ne']
              rw [hkα, Real.rpow_one]
      have hu_rpow_le_sqrt : u ^ α ≤ Real.sqrt u := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hu hα_half
      have hdiff_le : b ^ α - u ^ α ≤ η * Real.sqrt u := by
        calc b ^ α - u ^ α ≤ u ^ α * (1 + η) - u ^ α := sub_le_sub_right hrpow_le _
          _ = η * u ^ α := by ring
          _ ≤ η * Real.sqrt u := mul_le_mul_of_nonneg_left hu_rpow_le_sqrt hη0.le
      have hurpow_le : u ^ α ≤ b ^ α := Real.rpow_le_rpow hu_pos.le hub hα0.le
      have hfl_le : ⌊u ^ α⌋₊ ≤ ⌊b ^ α⌋₊ := Nat.floor_mono hurpow_le
      have hcard_le_real : ((Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) ≤ 1 + η * Real.sqrt u := by
        rw [Nat.card_Ioc, Nat.cast_sub hfl_le]
        have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
        have hu_fl : u ^ α < (⌊u ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (u ^ α)
        linarith
      rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
      have hsub :
          (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime ⊆
            (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfl_le)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      have hsdiff_sub :
          (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime ⊆
            Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊ := by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
        refine ⟨Nat.lt_of_not_le fun hle ↦ hp.2 ⟨⟨Nat.zero_le _, hle⟩, hp.1.2⟩, hp.1.1.2⟩
      have hpt_le :
          ∀ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime,
            Real.log (p : ℝ) ≤ Real.log (2 * b) := by
        intro p hp
        have hp_mem := Finset.mem_Ioc.mp (hsdiff_sub hp)
        have hp_le_2b : (p : ℝ) ≤ 2 * b := by
          have hp_fl : (p : ℝ) ≤ (⌊b ^ α⌋₊ : ℝ) := by exact_mod_cast hp_mem.2
          have hfl_b : (⌊b ^ α⌋₊ : ℝ) ≤ b ^ α := Nat.floor_le (by positivity)
          have hb_rpow : b ^ α ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hα1
          have hb_le_2b : b ^ (1 : ℝ) ≤ 2 * b := by rw [Real.rpow_one]; linarith
          exact hp_fl.trans (hfl_b.trans hb_rpow |>.trans hb_le_2b)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hp_mem.1
        exact Real.log_le_log hp_pos hp_le_2b
      calc
        ∑ p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
            (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ∑ _p ∈ (Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime, Real.log (2 * b) :=
            Finset.sum_le_sum hpt_le
        _ = (((Finset.Icc 0 ⌊b ^ α⌋₊).filter Nat.Prime \
              (Finset.Icc 0 ⌊u ^ α⌋₊).filter Nat.Prime).card : ℝ) * Real.log (2 * b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Ioc ⌊u ^ α⌋₊ ⌊b ^ α⌋₊).card : ℝ) * Real.log (2 * b) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog2b_nonneg
            exact_mod_cast Finset.card_le_card hsdiff_sub
        _ ≤ (1 + η * Real.sqrt u) * Real.log (2 * b) :=
            mul_le_mul_of_nonneg_right hcard_le_real hlog2b_nonneg
    have hcard_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log (2 * b) := by
      have hcardN : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
      have hcard_real : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
      have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
        Nat.floor_le (div_nonneg hlogb_nonneg hlog2_pos.le)
      have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv_le : Real.log b / Real.log 2 ≤ 2 * Real.log b := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      exact hcard_real.trans (hN_real.trans (hdiv_le.trans (by linarith)))
    have hfac_nonneg : 0 ≤ (1 + η * Real.sqrt u) * Real.log (2 * b) := by positivity
    calc psiModEq q a b - psiModEq q a u
        ≤ (Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u) :=
          hpsi_sub_theta_diff
      _ = ∑ k ∈ Finset.Icc 2 N,
            (Chebyshev.theta (b ^ ((1 : ℝ) / (k : ℝ))) -
              Chebyshev.theta (u ^ ((1 : ℝ) / (k : ℝ)))) := hdiff_theta_eq
      _ ≤ ∑ _k ∈ Finset.Icc 2 N, (1 + η * Real.sqrt u) * Real.log (2 * b) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc 2 N).card : ℝ) * ((1 + η * Real.sqrt u) * Real.log (2 * b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (2 * b)) * ((1 + η * Real.sqrt u) * Real.log (2 * b)) :=
          mul_le_mul_of_nonneg_right hcard_le hfac_nonneg
      _ = 2 * (1 + η * Real.sqrt u) * (Real.log (2 * b)) ^ 2 := by ring

private lemma half_eta_sq_mul_sq_le_abs_symSecondDiffModEq_of_primeFree {q a : ℕ} [NeZero q]
    {X u η : ℝ}
    (hX : max ((2 : ℝ) ^ (48 : ℕ)) ((1024 * (Nat.totient q : ℝ)) ^ 4) ≤ X)
    (hu1 : X ≤ u) (hu2 : u ≤ 3 * X)
    (hη_lo : 32 * (Nat.totient q : ℝ) * (Real.log (8 * X)) ^ 2 / X ≤ η)
    (hη_hi : η ≤ 1 / 8)
    (hno_primes : ∀ p : ℕ, p.Prime → p ≡ a [MOD q] → ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2)) :
    (1 / 2) * η ^ 2 * u ^ 2 ≤ |symSecondDiffPsiOneModEqErr q a u η| := by
  set φ : ℝ := (Nat.totient q : ℝ)
  have hφ_ge1 : 1 ≤ φ := by
    dsimp [φ]
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφ_pos : 0 < φ := by linarith
  have hX48 : (2 : ℝ) ^ (48 : ℕ) ≤ X := (le_max_left _ _).trans hX
  have hXφ : (1024 * φ) ^ 4 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by
    have : (0 : ℝ) < (2 : ℝ) ^ (48 : ℕ) := by positivity
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le hX_pos hu1
  have hu1_ge : 1 ≤ u := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have h8X_gt1 : 1 < 8 * X := by
    have : (1 : ℝ) < 8 * (2 : ℝ) ^ (48 : ℕ) := by norm_num
    linarith
  have hlog8X_pos : 0 < Real.log (8 * X) := Real.log_pos h8X_gt1
  have hη_pos : 0 < η := by
    have hpos_lo : 0 < 32 * φ * (Real.log (8 * X)) ^ 2 / X := by positivity
    linarith
  have hη_le_quarter : η ≤ 1 / 4 := by linarith
  set delta2 : ℝ := symDiff2 (psiOneModEq q a) u η
  have herr_eq :
      symSecondDiffPsiOneModEqErr q a u η =
        φ * delta2 - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) := rfl
  have hΔ_upper :
      delta2 ≤ (1 + η) * η * u * (psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u) :=
    symDiff2_psiOneModEq_le_mul_psiModEq_sub hu_pos.le hη_pos.le
  have hpsi_diff := psiModEq_sub_le_of_primeFree_mul_sq hu1_ge hη_pos hη_le_quarter hno_primes
  have h2b_le_8X : 2 * u * (1 + η) ^ 2 ≤ 8 * X := by
    have hsq_le : (1 + η) ^ 2 ≤ 4 / 3 := by nlinarith
    calc 2 * u * (1 + η) ^ 2 ≤ 2 * (3 * X) * (4 / 3) :=
          mul_le_mul (by linarith) hsq_le (by positivity) (by positivity)
      _ = 8 * X := by ring
  have h2b_pos : 0 < 2 * u * (1 + η) ^ 2 := by positivity
  have h2b_ge1 : 1 ≤ 2 * u * (1 + η) ^ 2 := by
    have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith
    nlinarith
  have hlog_le_8X : Real.log (2 * u * (1 + η) ^ 2) ≤ Real.log (8 * X) :=
    Real.log_le_log h2b_pos h2b_le_8X
  have hlog_nonneg : 0 ≤ Real.log (2 * u * (1 + η) ^ 2) := Real.log_nonneg h2b_ge1
  have hlog_sq_le_8X : (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (Real.log (8 * X)) ^ 2 :=
    sq_le_sq' (by linarith) hlog_le_8X
  set q8 : ℝ := (8 * X) ^ (1 / 8 : ℝ)
  have hq8_pos : 0 < q8 := by dsimp [q8]; positivity
  have hq8_pow : q8 ^ (8 : ℕ) = 8 * X := by
    dsimp [q8]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog8X_le_8q8 : Real.log (8 * X) ≤ 8 * q8 := by
    calc Real.log (8 * X) = Real.log (q8 ^ (8 : ℕ)) := by rw [hq8_pow]
      _ = 8 * Real.log q8 := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (q8 - 1) := by linarith [Real.log_le_sub_one_of_pos hq8_pos]
      _ ≤ 8 * q8 := by linarith
  have hlog8X_sq_le : (Real.log (8 * X)) ^ 2 ≤ 64 * q8 ^ 2 := by
    calc (Real.log (8 * X)) ^ 2 ≤ (8 * q8) ^ 2 := sq_le_sq' (by linarith) hlog8X_le_8q8
      _ = 64 * q8 ^ 2 := by ring
  have hq8_sq : q8 ^ 2 = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    dsimp [q8]
    calc ((8 * X) ^ (1 / 8 : ℝ)) ^ 2
        = ((8 * X) ^ (1 / 8 : ℝ)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = (8 * X) ^ ((1 / 8 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_mul (by positivity)]
      _ = (8 * X) ^ (1 / 4 : ℝ) := by norm_num
      _ = (8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hX_pos.le
  have h8_rpow : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (8 : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hX_quarter_ge : 1024 * φ ≤ X ^ (1 / 4 : ℝ) := by
    calc 1024 * φ = ((1024 * φ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hXφ (by norm_num)
  have hsqrtX_eq : Real.sqrt X = X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]; norm_num
  have hX4_nonneg : 0 ≤ X ^ (1 / 4 : ℝ) := by positivity
  have h2log_le_quarter_sqrt_u :
      2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 4) * Real.sqrt u := by
    have h1 : 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ 256 * φ * X ^ (1 / 4 : ℝ) := by
      calc 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
          ≤ 2 * φ * (Real.log (8 * X)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le_8X (by positivity)
        _ ≤ 2 * φ * (64 * q8 ^ 2) := mul_le_mul_of_nonneg_left hlog8X_sq_le (by positivity)
        _ = 128 * φ * ((8 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by rw [hq8_sq]; ring
        _ ≤ 128 * φ * (2 * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8_rpow hX4_nonneg) (by positivity)
        _ = 256 * φ * X ^ (1 / 4 : ℝ) := by ring
    have h2 : 256 * φ * X ^ (1 / 4 : ℝ) ≤ (1 / 4) * Real.sqrt X := by
      rw [hsqrtX_eq]
      calc 256 * φ * X ^ (1 / 4 : ℝ) = (1 / 4) * (1024 * φ * X ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (1 / 4) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_quarter_ge hX4_nonneg) (by norm_num)
    have h3 : (1 / 4) * Real.sqrt X ≤ (1 / 4) * Real.sqrt u :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu1) (by norm_num)
    exact h1.trans (h2.trans h3)
  have hpiece1 : 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 16) * η * u := by
    have hηX : 32 * φ * (Real.log (8 * X)) ^ 2 ≤ η * X := (div_le_iff₀ hX_pos).mp hη_lo
    calc 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
        ≤ 2 * φ * (Real.log (8 * X)) ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_le_8X (by positivity)
      _ ≤ (1 / 16) * (η * X) := by linarith
      _ = (1 / 16) * η * X := by ring
      _ ≤ (1 / 16) * η * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
  have hpiece2 : 2 * φ * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 ≤ (1 / 4) * η * u := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    calc 2 * φ * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2
        = η * Real.sqrt u * (2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2) := by ring
      _ ≤ η * Real.sqrt u * ((1 / 4) * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h2log_le_quarter_sqrt_u (mul_nonneg hη_pos.le hsqrt_nonneg)
      _ = (1 / 4) * η * (Real.sqrt u * Real.sqrt u) := by ring
      _ = (1 / 4) * η * u := by rw [Real.mul_self_sqrt hu_pos.le]
  have hbound_eta_u :
      φ * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2) ≤ (1 / 2) * η * u := by
    calc φ * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2)
        = 2 * φ * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 +
            2 * φ * (η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2 := by ring
      _ ≤ (1 / 16) * η * u + (1 / 4) * η * u := add_le_add hpiece1 hpiece2
      _ ≤ (1 / 2) * η * u := by
          have hηu : 0 ≤ η * u := by positivity
          calc (1 / 16) * η * u + (1 / 4) * η * u = (5 / 16) * (η * u) := by ring
            _ ≤ (1 / 2) * (η * u) := mul_le_mul_of_nonneg_right (by norm_num) hηu
            _ = (1 / 2) * η * u := by ring
  have hΔ_bound : φ * delta2 ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by
    calc φ * delta2
        ≤ φ * ((1 + η) * η * u * (psiModEq q a (u * (1 + η) ^ 2) - psiModEq q a u)) :=
          mul_le_mul_of_nonneg_left hΔ_upper hφ_pos.le
      _ ≤ φ * ((1 + η) * η * u * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpsi_diff (by positivity)) hφ_pos.le
      _ = (1 + η) * η * u * (φ * (2 * (1 + η * Real.sqrt u) * (Real.log (2 * u * (1 + η) ^ 2)) ^ 2)) := by
          ring
      _ ≤ (1 + η) * η * u * ((1 / 2) * η * u) :=
          mul_le_mul_of_nonneg_left hbound_eta_u (by positivity)
      _ = (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) := by ring
  have herr_le : symSecondDiffPsiOneModEqErr q a u η ≤ -((1 / 2) * η ^ 2 * u ^ 2) := by
    rw [herr_eq]
    have hsq1 : (1 : ℝ) ≤ (1 + η) ^ 2 := one_le_pow₀ (by linarith)
    have hmul : (1 / 2) * η ^ 2 * u ^ 2 ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsq1
    have hmain :
        (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) -
            (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) =
          -((1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2) := by ring
    calc φ * delta2 - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)
        ≤ (1 / 2) * η ^ 2 * u ^ 2 * (1 + η) -
            (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η) := sub_le_sub_right hΔ_bound _
      _ = -((1 / 2) * η ^ 2 * u ^ 2 * (1 + η) ^ 2) := hmain
      _ ≤ -((1 / 2) * η ^ 2 * u ^ 2) := neg_le_neg hmul
  exact (le_neg.mpr herr_le).trans (neg_le_abs _)

private lemma integrableOn_symSecondDiffPsiOneModEqErr_sq {q a : ℕ} {X η : ℝ}
    (hX : 0 ≤ X) (hη : 0 ≤ η) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2)
      (Set.Icc X (3 * X)) := by
  set B : ℝ := 3 * X * (1 + η) ^ 2
  let g : ℝ → ℝ := fun y ↦
    ∑ n ∈ (Finset.Ioc 0 ⌊B⌋₊).filter (fun n ↦ n ≡ a [MOD q]),
      ArithmeticFunction.vonMangoldt n * max (y - (n : ℝ)) 0
  have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  let F : ℝ → ℝ := fun u ↦
    ((Nat.totient q : ℝ) * symDiff2 g u η - (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) ^ 2
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun u : ℝ ↦ (Nat.totient q : ℝ) * symDiff2 g u η) :=
      continuous_const.mul (((hg_cont.comp (continuous_id.mul continuous_const)).sub
        (continuous_const.mul (hg_cont.comp (continuous_id.mul continuous_const)))).add
        (continuous_const.mul hg_cont))
    have h2 : Continuous (fun u : ℝ ↦ (1 / 2) * u ^ 2 * η ^ 2 * (1 + η) * (2 + η)) :=
      ((((continuous_const.mul (continuous_id.pow 2)).mul continuous_const).mul
        continuous_const).mul continuous_const)
    exact (h1.sub h2).pow 2
  have hcongr : Set.EqOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2) F
      (Set.Icc X (3 * X)) := by
    intro u hu
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith
    have h2 : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    have hu_le1 : u ≤ B := by
      dsimp [B]
      calc u ≤ 3 * X := hu.2
        _ ≤ 3 * X * (1 + η) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    have hu_le2 : u * (1 + η) ≤ B := by
      dsimp [B]
      calc u * (1 + η) ≤ (3 * X) * (1 + η) := mul_le_mul_of_nonneg_right hu.2 (by linarith)
        _ ≤ 3 * X * (1 + η) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hu_le3 : u * (1 + η) ^ 2 ≤ B := by
      dsimp [B]; exact mul_le_mul_of_nonneg_right hu.2 (by positivity)
    dsimp [F]
    unfold symSecondDiffPsiOneModEqErr symDiff2 psiOneModEq
    rw [sum_filter_eq_sum_max _ hu_le3, sum_filter_eq_sum_max _ hu_le2,
      sum_filter_eq_sum_max _ hu_le1]
  exact (hF_cont.continuousOn.congr hcongr).integrableOn_compact isCompact_Icc

private lemma sum_biUnion_le_sum_mod {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h_ui :
        ∑ a ∈ t i ∪ s.biUnion t, f a + ∑ a ∈ t i ∩ s.biUnion t, f a =
          ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a :=
      Finset.sum_union_inter
    have h_nonneg : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a :=
      Finset.sum_nonneg fun a _ ↦ hf a
    linarith

private lemma sum_primeGapModEq_sq_shell_j_le {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {K_mod X H : ℝ}
    (hL2 : ∀ X' η : ℝ, 100000 ≤ X' → 1 / X' ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X' (3 * X'), (symSecondDiffPsiOneModEqErr q a u η) ^ 2) ≤
        K_mod * X' ^ 4 * η ^ 3 * (Real.log X') ^ 2)
    (hX_100k : 100000 ≤ X)
    (hX_big : max ((2 : ℝ) ^ (48 : ℕ)) ((1024 * (Nat.totient q : ℝ)) ^ 4) ≤ X)
    (hH_lo : 512 * (Nat.totient q : ℝ) * (Real.log (8 * X)) ^ 2 ≤ H) (hH_hi : H < 2 * X)
    (sh : Finset ℕ)
    (hsh_sub : ∀ k ∈ sh, X ≤ (nthPrimeModEq q a k : ℝ) ∧ (nthPrimeModEq q a k : ℝ) < 2 * X ∧
      H ≤ (primeGapModEq q a k : ℝ) ∧ (primeGapModEq q a k : ℝ) < 2 * H) :
    ∑ k ∈ sh, (primeGapModEq q a k : ℝ) ^ 2 ≤ 2048 * K_mod * X * (Real.log X) ^ 2 := by
  set φ : ℝ := (Nat.totient q : ℝ)
  have hφ_ge1 : 1 ≤ φ := by
    dsimp [φ]
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hX_pos : 0 < X := by linarith
  have hlog8X_ge1 : 1 ≤ Real.log (8 * X) := by
    have h4 : (4 : ℝ) ≤ 8 * X := by linarith
    have h1 : 1 < Real.log 4 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        norm_num
      linarith [Real.log_two_gt_d9]
    exact (h1.trans_le (Real.log_le_log (by norm_num) h4)).le
  have hH_ge_512 : 512 ≤ H := by
    have hsq : 1 ≤ (Real.log (8 * X)) ^ 2 := one_le_pow₀ hlog8X_ge1
    nlinarith
  have hH_pos : 0 < H := by linarith
  set η : ℝ := H / (16 * X)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lo_32 : 32 * φ * (Real.log (8 * X)) ^ 2 / X ≤ η := by
    dsimp [η]
    rw [div_le_div_iff₀ hX_pos (by positivity)]
    have hmul : 512 * φ * (Real.log (8 * X)) ^ 2 * X ≤ H * X :=
      mul_le_mul_of_nonneg_right hH_lo hX_pos.le
    linarith
  have hη_hi_8 : η ≤ 1 / 8 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hη_low_1 : 1 / X ≤ η := by
    have h1 : 1 ≤ 32 * φ * (Real.log (8 * X)) ^ 2 := by
      have hsq : 1 ≤ (Real.log (8 * X)) ^ 2 := one_le_pow₀ hlog8X_ge1
      nlinarith
    have h2 : 1 / X ≤ 32 * φ * (Real.log (8 * X)) ^ 2 / X :=
      div_le_div_of_nonneg_right h1 hX_pos.le
    exact h2.trans hη_lo_32
  have hη_high_2 : η ≤ 1 / 2 := by linarith
  have hL2_X := hL2 X η hX_100k hη_low_1 hη_high_2
  have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
  let I : ℕ → Set ℝ := fun k ↦
    Set.Icc ((nthPrimeModEq q a k : ℝ) + 1) ((nthPrimeModEq q a k : ℝ) + H / 4)
  have hI_sub : ∀ k ∈ sh, I k ⊆ Set.Icc X (3 * X) := by
    intro k hk u hu
    have hk_X := hsh_sub k hk
    exact ⟨by linarith [hu.1, hk_X.1], by linarith [hu.2, hk_X.2.1, hH_hi]⟩
  have hgap_ge_H : ∀ k ∈ sh, (nthPrimeModEq q a k : ℝ) + H ≤ (nthPrimeModEq q a (k + 1) : ℝ) := by
    intro k hk
    have hH_le : H ≤ (primeGapModEq q a k : ℝ) := (hsh_sub k hk).2.2.1
    have hgap_eq : (primeGapModEq q a k : ℝ) =
        (nthPrimeModEq q a (k + 1) : ℝ) - (nthPrimeModEq q a k : ℝ) := by
      unfold primeGapModEq
      rw [Nat.cast_sub (nthPrimeModEq_lt_succ ha k).le]
    linarith
  have hI_disj : Set.Pairwise (↑sh : Set ℕ) (fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsucc : k₁ + 1 ≤ k₂ := hlt
      have hp_le : (nthPrimeModEq q a (k₁ + 1) : ℝ) ≤ (nthPrimeModEq q a k₂ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono hinf).monotone hsucc
      have hgap1 := hgap_ge_H k₁ hk₁
      linarith [hu₁.2, hu₂.1]
    · have hsucc : k₂ + 1 ≤ k₁ := hlt
      have hp_le : (nthPrimeModEq q a (k₂ + 1) : ℝ) ≤ (nthPrimeModEq q a k₁ : ℝ) := by
        exact_mod_cast (Nat.nth_strictMono hinf).monotone hsucc
      have hgap2 := hgap_ge_H k₂ hk₂
      linarith [hu₂.2, hu₁.1]
  have hI_lower :
      ∀ k ∈ sh, ∀ u ∈ I k, (1 / 4) * η ^ 4 * X ^ 4 ≤ (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
    intro k hk u hu
    have hu_sub := hI_sub k hk hu
    have hu1 : X ≤ u := hu_sub.1
    have hu2 : u ≤ 3 * X := hu_sub.2
    have hu_lt_next : u * (1 + η) ^ 2 < (nthPrimeModEq q a (k + 1) : ℝ) := by
      have hquad : 2 * η + η ^ 2 ≤ 3 * η := by nlinarith
      have hmul_bound : u * (2 * η + η ^ 2) ≤ (9 / 16) * H := by
        calc u * (2 * η + η ^ 2) ≤ (3 * X) * (3 * η) :=
              mul_le_mul hu2 hquad (by positivity) (by positivity)
          _ = 9 * X * (H / (16 * X)) := by dsimp [η]; ring
          _ = (9 / 16) * H := by field_simp [hX_pos.ne']
      have hgapk := hgap_ge_H k hk
      calc u * (1 + η) ^ 2 = u + u * (2 * η + η ^ 2) := by ring
        _ ≤ ((nthPrimeModEq q a k : ℝ) + H / 4) + (9 / 16) * H := add_le_add hu.2 hmul_bound
        _ = (nthPrimeModEq q a k : ℝ) + (13 / 16) * H := by ring
        _ < (nthPrimeModEq q a k : ℝ) + H := by linarith
        _ ≤ (nthPrimeModEq q a (k + 1) : ℝ) := hgapk
    have hno_primes : ∀ p : ℕ, p.Prime → p ≡ a [MOD q] →
        ¬(u < (p : ℝ) ∧ (p : ℝ) ≤ u * (1 + η) ^ 2) := by
      intro p hp hmod ⟨_, hpb⟩
      have hp_gt : nthPrimeModEq q a k < p := by
        have : (nthPrimeModEq q a k : ℝ) < (p : ℝ) := by linarith [hu.1]
        exact_mod_cast this
      have hp_lt : p < nthPrimeModEq q a (k + 1) := by
        exact_mod_cast hpb.trans_lt hu_lt_next
      have hle_next : nthPrimeModEq q a (k + 1) ≤ p :=
        (Nat.nth_add_one_le_iff hinf ⟨hp, hmod⟩).mpr hp_gt
      omega
    have habs :=
      half_eta_sq_mul_sq_le_abs_symSecondDiffModEq_of_primeFree
        hX_big hu1 hu2 hη_lo_32 hη_hi_8 hno_primes
    have hlow : (1 / 2) * η ^ 2 * X ^ 2 ≤ |symSecondDiffPsiOneModEqErr q a u η| := by
      have hX_sq_le : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX_pos.le hu1 2
      calc (1 / 2) * η ^ 2 * X ^ 2 ≤ (1 / 2) * η ^ 2 * u ^ 2 := by nlinarith
        _ ≤ |symSecondDiffPsiOneModEqErr q a u η| := habs
    calc (1 / 4) * η ^ 4 * X ^ 4 = ((1 / 2) * η ^ 2 * X ^ 2) ^ 2 := by ring
      _ ≤ |symSecondDiffPsiOneModEqErr q a u η| ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
      _ = (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := sq_abs _
  have hf_int :
      MeasureTheory.IntegrableOn (fun u : ℝ ↦ (symSecondDiffPsiOneModEqErr q a u η) ^ 2)
        (Set.Icc X (3 * X)) :=
    integrableOn_symSecondDiffPsiOneModEqErr_sq hX_pos.le hη_pos.le
  have hI_int_lb :
      ∀ k ∈ sh, (H / 8) * ((1 / 4) * η ^ 4 * X ^ 4) ≤
        ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
    intro k hk
    have hle_ab : (nthPrimeModEq q a k : ℝ) + 1 ≤ (nthPrimeModEq q a k : ℝ) + H / 4 := by linarith
    have hvol_ne_top : MeasureTheory.volume (I k) ≠ ⊤ := by
      dsimp [I]
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hvol_real : H / 8 ≤ MeasureTheory.volume.real (I k) := by
      dsimp [I]
      rw [Real.volume_real_Icc_of_le hle_ab]
      linarith
    have hset := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Icc hvol_ne_top
      (hI_lower k hk) (hf_int.mono_set (hI_sub k hk))
    calc (H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)
        = ((1 / 4) * η ^ 4 * X ^ 4) * (H / 8) := by ring
      _ ≤ ((1 / 4) * η ^ 4 * X ^ 4) * MeasureTheory.volume.real (I k) :=
          mul_le_mul_of_nonneg_left hvol_real (by positivity)
      _ ≤ ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := hset
  have hsum_int :
      (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
        ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
    have h1 :
        (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) ≤
          ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
      calc (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4))
          = ∑ _k ∈ sh, ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 :=
              Finset.sum_le_sum hI_int_lb
    have h2 :
        ∑ k ∈ sh, ∫ u : ℝ in I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 =
          ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
      symm
      exact MeasureTheory.integral_biUnion_finset sh (fun _ _ ↦ measurableSet_Icc)
        hI_disj (fun k hk ↦ hf_int.mono_set (hI_sub k hk))
    have h3 :
        ∫ u : ℝ in ⋃ k ∈ sh, I k, (symSecondDiffPsiOneModEqErr q a u η) ^ 2 ≤
          ∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneModEqErr q a u η) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_set hf_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall ?_)
      intro u hu
      simp only [Set.mem_iUnion, exists_prop] at hu
      rcases hu with ⟨k, hk, huk⟩
      exact hI_sub k hk huk
    exact h1.trans (h2.le.trans h3)
  have hLHS_eq :
      (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4)) =
        ((sh.card : ℝ) * H ^ 2 / (512 * X)) * (X ^ 4 * η ^ 3) := by
    have hη_eq : η = H / (16 * X) := rfl
    calc (sh.card : ℝ) * ((H / 8) * ((1 / 4) * η ^ 4 * X ^ 4))
        = (sh.card : ℝ) * (H * η / 32) * (X ^ 4 * η ^ 3) := by ring
      _ = (sh.card : ℝ) * (H * (H / (16 * X)) / 32) * (X ^ 4 * η ^ 3) := by
            conv_lhs => rw [hη_eq]
      _ = ((sh.card : ℝ) * H ^ 2 / (512 * X)) * (X ^ 4 * η ^ 3) := by
            field_simp [hX_pos.ne']
            ring
  have hRHS_eq : K_mod * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 =
      (K_mod * (Real.log X) ^ 2) * (X ^ 4 * η ^ 3) := by ring
  have hcomb :
      ((sh.card : ℝ) * H ^ 2 / (512 * X)) * (X ^ 4 * η ^ 3) ≤
        (K_mod * (Real.log X) ^ 2) * (X ^ 4 * η ^ 3) := by
    linarith [hsum_int, hL2_X]
  have hfac_pos : 0 < X ^ 4 * η ^ 3 := by positivity
  have hdiv_le : (sh.card : ℝ) * H ^ 2 / (512 * X) ≤ K_mod * (Real.log X) ^ 2 :=
    le_of_mul_le_mul_right hcomb hfac_pos
  have hcard_Hsq : (sh.card : ℝ) * H ^ 2 ≤ 512 * K_mod * X * (Real.log X) ^ 2 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 512 * X)).mp hdiv_le
    linarith
  have hgap_sq_le : ∀ k ∈ sh, (primeGapModEq q a k : ℝ) ^ 2 ≤ 4 * H ^ 2 := by
    intro k hk
    have hk_lt : (primeGapModEq q a k : ℝ) < 2 * H := (hsh_sub k hk).2.2.2
    calc (primeGapModEq q a k : ℝ) ^ 2 ≤ (2 * H) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk_lt.le 2
      _ = 4 * H ^ 2 := by ring
  calc ∑ k ∈ sh, (primeGapModEq q a k : ℝ) ^ 2
      ≤ ∑ _k ∈ sh, 4 * H ^ 2 := Finset.sum_le_sum hgap_sq_le
    _ = (sh.card : ℝ) * (4 * H ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * ((sh.card : ℝ) * H ^ 2) := by ring
    _ ≤ 4 * (512 * K_mod * X * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_left hcard_Hsq (by norm_num)
    _ = 2048 * K_mod * X * (Real.log X) ^ 2 := by ring

open Classical in
theorem exists_modularSelbergSecondMomentBridge_of_char_bounds {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (hCharL2 : DirichletLNonvanishingRightOfHalf →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
          (∫ u : ℝ in Set.Icc X (3 * X),
            ‖(∑ n ∈ Finset.Icc 1 ⌊u * (1 + η) ^ 2⌋₊,
                  χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((u * (1 + η) ^ 2 : ℝ) : ℂ) - (n : ℂ))) -
                ((2 + η : ℝ) : ℂ) *
                  (∑ n ∈ Finset.Icc 1 ⌊u * (1 + η)⌋₊,
                    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * (((u * (1 + η) : ℝ) : ℂ) - (n : ℂ))) +
                ((1 + η : ℝ) : ℂ) *
                  (∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
                    χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * ((u : ℂ) - (n : ℂ)))‖ ^ 2) ≤
            K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ModularSelbergSecondMomentBridge q a C := by
  by_cases hGRH : DirichletLNonvanishingRightOfHalf
  · obtain ⟨K_mod, hK_mod_pos, hL2⟩ :=
      exists_symSecondDiffPsiOneModEqErr_L2 ha hGRH hCharL2
    obtain ⟨X_ap, hX_ap⟩ :=
      Filter.eventually_atTop.mp (eventually_exists_prime_modEq_mem_Ioc ha zero_lt_one)
    set φ : ℝ := (Nat.totient q : ℝ)
    have hφ_ge1 : 1 ≤ φ := by
      dsimp [φ]
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hφ_pos : 0 < φ := by linarith
    set X_cut : ℝ := max (max 100000 X_ap) (max ((2 : ℝ) ^ (48 : ℕ)) ((1024 * φ) ^ 4))
    have hX_cut_pos : 0 < X_cut := by
      have : (100000 : ℝ) ≤ X_cut := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    set M_fin : ℕ := ⌊2 * X_cut⌋₊ + 1
    set C_fin : ℝ := ∑ k ∈ Finset.range M_fin, (primeGapModEq q a k : ℝ) ^ 2
    have hC_fin_nn : 0 ≤ C_fin := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    set C : ℝ := C_fin / 2 + 8192 * φ + 8192 * K_mod
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨C, hC_nn, fun _ N X hX2 ↦ ?_⟩
    set S : Finset ℕ :=
      Finset.filter (fun k ↦ X ≤ (nthPrimeModEq q a k : ℝ) ∧ (nthPrimeModEq q a k : ℝ) < 2 * X)
        (Finset.range N)
    have hX_pos : 0 < X := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2X_ge4 : (4 : ℝ) ≤ 2 * X := by linarith
    have hlog2X_gt_one : 1 < Real.log (2 * X) := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        norm_num
      have h1 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2 : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h2X_ge4
      linarith
    have hlog2X_ge1 : 1 ≤ Real.log (2 * X) := hlog2X_gt_one.le
    have hlog2X_pow3_ge1 : 1 ≤ (Real.log (2 * X)) ^ 3 := one_le_pow₀ hlog2X_ge1
    have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
    by_cases hX_lt : X < X_cut
    · have hS_sub : S ⊆ Finset.range M_fin := by
        intro k hk
        have hk_lt : (nthPrimeModEq q a k : ℝ) < 2 * X := (Finset.mem_filter.mp hk).2.2
        have hk_lt_cut : (nthPrimeModEq q a k : ℝ) < 2 * X_cut := by linarith
        have hk_le_fl : nthPrimeModEq q a k < ⌊2 * X_cut⌋₊ + 1 := by
          have h1 : (nthPrimeModEq q a k : ℝ) < ((⌊2 * X_cut⌋₊ + 1 : ℕ) : ℝ) := by
            push_cast
            exact hk_lt_cut.trans (Nat.lt_floor_add_one (2 * X_cut))
          exact Nat.cast_lt.mp h1
        have hk_le_p : k ≤ nthPrimeModEq q a k := (Nat.nth_strictMono hinf).id_le k
        exact Finset.mem_range.mpr (lt_of_le_of_lt hk_le_p hk_le_fl)
      have hsum_le : ∑ k ∈ S, (primeGapModEq q a k : ℝ) ^ 2 ≤ C_fin :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ sq_nonneg _)
      have hC_fin_le : C_fin / 2 ≤ C := by dsimp [C]; linarith
      calc ∑ k ∈ S, (primeGapModEq q a k : ℝ) ^ 2
          ≤ C_fin := hsum_le
        _ = (C_fin / 2) * 2 * 1 := by ring
        _ ≤ (C_fin / 2) * X * (Real.log (2 * X)) ^ 3 := by
            have h1 : (C_fin / 2) * 2 ≤ (C_fin / 2) * X :=
              mul_le_mul_of_nonneg_left hX2 (by positivity)
            calc (C_fin / 2) * 2 * 1
                ≤ (C_fin / 2) * X * 1 := by linarith
              _ ≤ (C_fin / 2) * X * (Real.log (2 * X)) ^ 3 :=
                  mul_le_mul_of_nonneg_left hlog2X_pow3_ge1 (by positivity)
        _ ≤ C * X * (Real.log (2 * X)) ^ 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hC_fin_le hX_pos.le
    · push Not at hX_lt
      have hX_cut_le : X_cut ≤ X := hX_lt
      have hX_100k : 100000 ≤ X :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans hX_cut_le
      have hX_ap_le : X_ap ≤ X :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hX_cut_le
      have hX_big : max ((2 : ℝ) ^ (48 : ℕ)) ((1024 * φ) ^ 4) ≤ X :=
        (le_max_right _ _).trans hX_cut_le
      have hgap_le_self : ∀ k ∈ S, primeGapModEq q a k ≤ nthPrimeModEq q a k := by
        intro k hk
        have hk_ge_X : X ≤ (nthPrimeModEq q a k : ℝ) := (Finset.mem_filter.mp hk).2.1
        have hk_ge_ap : X_ap ≤ (nthPrimeModEq q a k : ℝ) := hX_ap_le.trans hk_ge_X
        obtain ⟨p, hp, hmod, hp1, hp2⟩ := hX_ap _ hk_ge_ap
        have hp_gt : nthPrimeModEq q a k < p := Nat.cast_lt.mp hp1
        have hsucc_le : nthPrimeModEq q a (k + 1) ≤ p :=
          (Nat.nth_add_one_le_iff hinf ⟨hp, hmod⟩).mpr hp_gt
        have hp_le_2 : p ≤ 2 * nthPrimeModEq q a k := by
          have : (p : ℝ) ≤ ((2 * nthPrimeModEq q a k : ℕ) : ℝ) := by
            push_cast
            linarith
          exact Nat.cast_le.mp this
        have hsucc_2 : nthPrimeModEq q a (k + 1) ≤ 2 * nthPrimeModEq q a k := hsucc_le.trans hp_le_2
        unfold primeGapModEq
        omega
      set G₀ : ℝ := 512 * φ * (Real.log (8 * X)) ^ 2
      have h8X_le_sq : 8 * X ≤ (2 * X) ^ 2 := by nlinarith
      have hlog8X_pos : 0 < Real.log (8 * X) := Real.log_pos (by linarith)
      have hlog8X_ge1 : 1 ≤ Real.log (8 * X) := by
        have h1 : Real.log (2 * X) ≤ Real.log (8 * X) := Real.log_le_log (by positivity) (by linarith)
        linarith
      have hG₀_ge_512 : 512 ≤ G₀ := by
        dsimp [G₀]
        have h1 : 1 ≤ (Real.log (8 * X)) ^ 2 := one_le_pow₀ hlog8X_ge1
        nlinarith
      have hG₀_pos : 0 < G₀ := by linarith
      have hlog8X_le_2log2X : Real.log (8 * X) ≤ 2 * Real.log (2 * X) := by
        calc Real.log (8 * X) ≤ Real.log ((2 * X) ^ 2) := Real.log_le_log (by positivity) h8X_le_sq
          _ = 2 * Real.log (2 * X) := by rw [Real.log_pow]; norm_num
      have hG₀_le : G₀ ≤ 2048 * φ * (Real.log (2 * X)) ^ 2 := by
        dsimp [G₀]
        have hsq : (Real.log (8 * X)) ^ 2 ≤ (2 * Real.log (2 * X)) ^ 2 :=
          sq_le_sq' (by linarith) hlog8X_le_2log2X
        calc 512 * φ * (Real.log (8 * X)) ^ 2
            ≤ 512 * φ * (2 * Real.log (2 * X)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2048 * φ * (Real.log (2 * X)) ^ 2 := by ring
      set S_small : Finset ℕ := S.filter (fun k ↦ (primeGapModEq q a k : ℝ) ≤ G₀)
      set S_large : Finset ℕ := S.filter (fun k ↦ G₀ < (primeGapModEq q a k : ℝ))
      have hS_split :
          ∑ k ∈ S, (primeGapModEq q a k : ℝ) ^ 2 =
            ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) ^ 2 +
              ∑ k ∈ S_large, (primeGapModEq q a k : ℝ) ^ 2 := by
        have h := Finset.sum_filter_add_sum_filter_not S (fun k ↦ (primeGapModEq q a k : ℝ) ≤ G₀)
          (fun k ↦ (primeGapModEq q a k : ℝ) ^ 2)
        have hnot : S.filter (fun k ↦ ¬((primeGapModEq q a k : ℝ) ≤ G₀)) = S_large := by
          ext k
          simp [S_large, not_le]
        rw [hnot] at h
        exact h.symm
      have hsmall_bound :
          ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) ^ 2 ≤
            8192 * φ * X * (Real.log (2 * X)) ^ 3 := by
        by_cases hne : S_small.Nonempty
        · set k_max : ℕ := S_small.max' hne
          have hk_max_mem : k_max ∈ S_small := Finset.max'_mem S_small hne
          have hk_max_S : k_max ∈ S := (Finset.mem_filter.mp hk_max_mem).1
          have hk_max_lt : (nthPrimeModEq q a k_max : ℝ) < 2 * X :=
            (Finset.mem_filter.mp hk_max_S).2.2
          have hsub_range : S_small ⊆ Finset.range (k_max + 1) := by
            intro k hk
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_small k hk))
          have hsum_gaps : ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) ≤ 4 * X := by
            have h1 :
                ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) ≤
                  ∑ k ∈ Finset.range (k_max + 1), (primeGapModEq q a k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ ↦ Nat.cast_nonneg _)
            have h2 :
                ∑ k ∈ Finset.range (k_max + 1), (primeGapModEq q a k : ℝ) =
                  (nthPrimeModEq q a (k_max + 1) : ℝ) - (nthPrimeModEq q a 0 : ℝ) := by
              have hcongr :
                  ∑ k ∈ Finset.range (k_max + 1), (primeGapModEq q a k : ℝ) =
                    ∑ k ∈ Finset.range (k_max + 1),
                      ((nthPrimeModEq q a (k + 1) : ℝ) - (nthPrimeModEq q a k : ℝ)) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                unfold primeGapModEq
                rw [Nat.cast_sub (nthPrimeModEq_lt_succ ha k).le]
              rw [hcongr, Finset.sum_range_sub (fun k ↦ (nthPrimeModEq q a k : ℝ)) (k_max + 1)]
            have h3 : (nthPrimeModEq q a (k_max + 1) : ℝ) ≤ 2 * (nthPrimeModEq q a k_max : ℝ) := by
              have hle := hgap_le_self k_max hk_max_S
              unfold primeGapModEq at hle
              have hle_succ := (nthPrimeModEq_lt_succ ha k_max).le
              have : nthPrimeModEq q a (k_max + 1) ≤ 2 * nthPrimeModEq q a k_max := by omega
              exact_mod_cast this
            have h0 : (0 : ℝ) ≤ (nthPrimeModEq q a 0 : ℝ) := Nat.cast_nonneg _
            linarith
          have hsq_le :
              ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) ^ 2 ≤
                G₀ * ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (primeGapModEq q a k : ℝ) ≤ G₀ := (Finset.mem_filter.mp hk).2
            have hk_nonneg : 0 ≤ (primeGapModEq q a k : ℝ) := Nat.cast_nonneg _
            calc (primeGapModEq q a k : ℝ) ^ 2 = (primeGapModEq q a k : ℝ) * (primeGapModEq q a k : ℝ) :=
                  sq _
              _ ≤ G₀ * (primeGapModEq q a k : ℝ) := mul_le_mul_of_nonneg_right hk_le hk_nonneg
          calc ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) ^ 2
              ≤ G₀ * ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) := hsq_le
            _ ≤ G₀ * (4 * X) := mul_le_mul_of_nonneg_left hsum_gaps hG₀_pos.le
            _ ≤ (2048 * φ * (Real.log (2 * X)) ^ 2) * (4 * X) :=
                mul_le_mul_of_nonneg_right hG₀_le (by positivity)
            _ = 8192 * φ * X * (Real.log (2 * X)) ^ 2 * 1 := by ring
            _ ≤ 8192 * φ * X * (Real.log (2 * X)) ^ 2 * Real.log (2 * X) :=
                mul_le_mul_of_nonneg_left hlog2X_ge1 (by positivity)
            _ = 8192 * φ * X * (Real.log (2 * X)) ^ 3 := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          positivity
      set M : ℕ := Nat.log 2 ⌊2 * X⌋₊
      let shell : ℕ → Finset ℕ := fun j ↦
        S_large.filter (fun k ↦ G₀ * (2 : ℝ) ^ j ≤ (primeGapModEq q a k : ℝ) ∧
          (primeGapModEq q a k : ℝ) < 2 * (G₀ * (2 : ℝ) ^ j))
      have h2X_fl_ne : ⌊2 * X⌋₊ ≠ 0 := by
        have : 1 ≤ ⌊2 * X⌋₊ := Nat.le_floor (by norm_num; linarith)
        omega
      have hlarge_sub : S_large ⊆ (Finset.range (M + 1)).biUnion shell := by
        intro k hk
        have hk_S : k ∈ S := (Finset.mem_filter.mp hk).1
        have hk_gt : G₀ < (primeGapModEq q a k : ℝ) := (Finset.mem_filter.mp hk).2
        have hk_lt_2X : (nthPrimeModEq q a k : ℝ) < 2 * X := (Finset.mem_filter.mp hk_S).2.2
        have hgap_lt_2X : (primeGapModEq q a k : ℝ) < 2 * X := by
          have : (primeGapModEq q a k : ℝ) ≤ (nthPrimeModEq q a k : ℝ) :=
            Nat.cast_le.mpr (hgap_le_self k hk_S)
          linarith
        have hratio_gt1 : 1 < (primeGapModEq q a k : ℝ) / G₀ := (one_lt_div hG₀_pos).mpr hk_gt
        have hratio_lt_2X : (primeGapModEq q a k : ℝ) / G₀ < 2 * X := by
          calc (primeGapModEq q a k : ℝ) / G₀ ≤ (primeGapModEq q a k : ℝ) / 1 := by
                refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one (by linarith)
            _ = (primeGapModEq q a k : ℝ) := div_one _
            _ < 2 * X := hgap_lt_2X
        set qk : ℕ := ⌊(primeGapModEq q a k : ℝ) / G₀⌋₊
        have hqk_ge1 : 1 ≤ qk := Nat.le_floor (by norm_num; exact hratio_gt1.le)
        have hqk_ne : qk ≠ 0 := by omega
        have hqk_le_fl : qk ≤ ⌊2 * X⌋₊ := Nat.floor_mono hratio_lt_2X.le
        set j : ℕ := Nat.log 2 qk
        have hj_le_M : j ≤ M :=
          Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hqk_ne).trans hqk_le_fl)
        have hpow_le_qk : 2 ^ j ≤ qk := Nat.pow_log_le_self 2 hqk_ne
        have hqk_lt_pow : qk < 2 ^ (j + 1) :=
          (Nat.log_lt_iff_lt_pow (by norm_num) hqk_ne).mp (Nat.lt_succ_self j)
        have hlow_real : G₀ * (2 : ℝ) ^ j ≤ (primeGapModEq q a k : ℝ) := by
          have h1 : (2 : ℝ) ^ j ≤ (qk : ℝ) := by exact_mod_cast hpow_le_qk
          have h2 : (qk : ℝ) ≤ (primeGapModEq q a k : ℝ) / G₀ := Nat.floor_le (by positivity)
          have h3 := (le_div_iff₀ hG₀_pos).mp (h1.trans h2)
          linarith
        have hhigh_real : (primeGapModEq q a k : ℝ) < 2 * (G₀ * (2 : ℝ) ^ j) := by
          have h1 : (primeGapModEq q a k : ℝ) / G₀ < (qk : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (qk : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hqk_lt_pow
          have h3 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ']
          have hdiv_lt : (primeGapModEq q a k : ℝ) / G₀ < 2 * (2 : ℝ) ^ j := by linarith
          calc (primeGapModEq q a k : ℝ) < 2 * (2 : ℝ) ^ j * G₀ := (div_lt_iff₀ hG₀_pos).mp hdiv_lt
            _ = 2 * (G₀ * (2 : ℝ) ^ j) := by ring
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_M), ?_⟩
        exact Finset.mem_filter.mpr ⟨hk, hlow_real, hhigh_real⟩
      have hshell_bound :
          ∀ j ∈ Finset.range (M + 1),
            ∑ k ∈ shell j, (primeGapModEq q a k : ℝ) ^ 2 ≤
              2048 * K_mod * X * (Real.log X) ^ 2 := by
        intro j _
        by_cases hne_j : (shell j).Nonempty
        · obtain ⟨k₀, hk₀⟩ := hne_j
          set H : ℝ := G₀ * (2 : ℝ) ^ j
          have hk₀_mem := Finset.mem_filter.mp hk₀
          have hk₀_S : k₀ ∈ S := (Finset.mem_filter.mp hk₀_mem.1).1
          have hk₀_lt_2X : (nthPrimeModEq q a k₀ : ℝ) < 2 * X := (Finset.mem_filter.mp hk₀_S).2.2
          have hH_ge_G₀ : G₀ ≤ H := le_mul_of_one_le_right hG₀_pos.le (one_le_pow₀ (by norm_num))
          have hH_lt_2X : H < 2 * X := by
            have h1 : H ≤ (primeGapModEq q a k₀ : ℝ) := hk₀_mem.2.1
            have h2 : (primeGapModEq q a k₀ : ℝ) ≤ (nthPrimeModEq q a k₀ : ℝ) :=
              Nat.cast_le.mpr (hgap_le_self k₀ hk₀_S)
            linarith
          refine sum_primeGapModEq_sq_shell_j_le ha hL2 hX_100k hX_big hH_ge_G₀ hH_lt_2X (shell j)
            fun k hk ↦ ?_
          have hk_mem := Finset.mem_filter.mp hk
          have hk_S : k ∈ S := (Finset.mem_filter.mp hk_mem.1).1
          have hk_X := (Finset.mem_filter.mp hk_S).2
          exact ⟨hk_X.1, hk_X.2, hk_mem.2.1, hk_mem.2.2⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_j, Finset.sum_empty]
          positivity
      have hM_bound : ((M + 1 : ℕ) : ℝ) ≤ 4 * Real.log (2 * X) := by
        have h2M : 2 ^ M ≤ ⌊2 * X⌋₊ := Nat.pow_log_le_self 2 h2X_fl_ne
        have h2M_real : (2 : ℝ) ^ M ≤ 2 * X := by
          have h1 : (2 : ℝ) ^ M ≤ (⌊2 * X⌋₊ : ℝ) := by exact_mod_cast h2M
          exact h1.trans (Nat.floor_le (by positivity))
        have h2M1_real : (2 : ℝ) ^ (M + 1) ≤ 4 * X := by rw [pow_succ']; linarith
        have hlog_mul : ((M + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 * X) :=
          Real.le_log_of_pow_le (by norm_num) h2M1_real
        have hlog4X_le : Real.log (4 * X) ≤ 2 * Real.log (2 * X) := by
          have h4X_le : 4 * X ≤ (2 * X) ^ 2 := by nlinarith
          calc Real.log (4 * X) ≤ Real.log ((2 * X) ^ 2) := Real.log_le_log (by positivity) h4X_le
            _ = 2 * Real.log (2 * X) := by rw [Real.log_pow]; norm_num
        have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv_le : Real.log (4 * X) / Real.log 2 ≤ 2 * Real.log (4 * X) := by
          rw [div_le_iff₀ hlog2_pos]
          have hlog4X_nonneg : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
          nlinarith
        exact ((le_div_iff₀ hlog2_pos).mpr hlog_mul).trans (hdiv_le.trans (by linarith))
      have hlogX_le : (Real.log X) ^ 2 ≤ (Real.log (2 * X)) ^ 2 := by
        have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
        have hle : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX_pos (by linarith)
        exact sq_le_sq' (by linarith) hle
      have hlarge_bound :
          ∑ k ∈ S_large, (primeGapModEq q a k : ℝ) ^ 2 ≤
            8192 * K_mod * X * (Real.log (2 * X)) ^ 3 := by
        calc ∑ k ∈ S_large, (primeGapModEq q a k : ℝ) ^ 2
            ≤ ∑ k ∈ (Finset.range (M + 1)).biUnion shell, (primeGapModEq q a k : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hlarge_sub (fun _ _ _ ↦ sq_nonneg _)
          _ ≤ ∑ j ∈ Finset.range (M + 1), ∑ k ∈ shell j, (primeGapModEq q a k : ℝ) ^ 2 :=
              sum_biUnion_le_sum_mod (Finset.range (M + 1)) shell
                (fun k ↦ (primeGapModEq q a k : ℝ) ^ 2) (fun _ ↦ sq_nonneg _)
          _ ≤ ∑ _j ∈ Finset.range (M + 1), 2048 * K_mod * X * (Real.log X) ^ 2 :=
              Finset.sum_le_sum hshell_bound
          _ = ((M + 1 : ℕ) : ℝ) * (2048 * K_mod * X * (Real.log X) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (4 * Real.log (2 * X)) * (2048 * K_mod * X * (Real.log (2 * X)) ^ 2) := by
              have hfac : 2048 * K_mod * X * (Real.log X) ^ 2 ≤
                  2048 * K_mod * X * (Real.log (2 * X)) ^ 2 :=
                mul_le_mul_of_nonneg_left hlogX_le (by positivity)
              exact mul_le_mul hM_bound hfac (by positivity) (by positivity)
          _ = 8192 * K_mod * X * (Real.log (2 * X)) ^ 3 := by ring
      calc ∑ k ∈ S, (primeGapModEq q a k : ℝ) ^ 2
          = ∑ k ∈ S_small, (primeGapModEq q a k : ℝ) ^ 2 +
              ∑ k ∈ S_large, (primeGapModEq q a k : ℝ) ^ 2 := hS_split
        _ ≤ 8192 * φ * X * (Real.log (2 * X)) ^ 3 +
              8192 * K_mod * X * (Real.log (2 * X)) ^ 3 :=
            add_le_add hsmall_bound hlarge_bound
        _ = (8192 * φ + 8192 * K_mod) * X * (Real.log (2 * X)) ^ 3 := by ring
        _ ≤ C * X * (Real.log (2 * X)) ^ 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
            dsimp [C]
            linarith [hC_fin_nn]
  · exact ⟨0, le_rfl, fun h ↦ absurd h hGRH⟩

/-! ### Unconditional Discharges & Zero-Bridge Modular Theorems (`T48.3`–`T48.7`) -/

/-- **T48.3 (Complete Unconditional Discharge of `ModularGRHGapBridge`)**:
Wires `exists_quarterLine_zero_factorization_of_char_grh` (`T47A`) and
`exists_char_secondDiff_pointwise_of_factorization` (`T47B`) into
`exists_modularGRHGapBridge_of_char_bounds`, eliminating `ModularGRHGapBridge` from `Andrica/PrimesInAP.lean`! -/
theorem exists_modularGRHGapBridge {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ModularGRHGapBridge q a c N₀ :=
  exists_modularGRHGapBridge_of_char_bounds ha fun hGRH χ hχ ↦
    exists_char_secondDiff_pointwise_of_factorization χ
      (fun hx ↦ psiOneChar_eq_smoothedPerron_vertical_two hχ hx)
      (exists_quarterLine_zero_factorization_of_char_grh hχ hGRH)

/-- **T48.4 (Zero-Bridge Asymptotic Modular Logarithmic Root-Gap Bound Under Solved GRH)**:
For every coprime progression `p ≡ a [MOD q]`, `andricaDiffModEq q a n < (c / 2) * φ(q) * log(q * p_n(q, a))`
for all `n ≥ N₀` with **zero** unproved analytic bridges! -/
theorem exists_eventually_andricaDiffModEq_lt_log_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      andricaDiffModEq q a n <
        (c / 2) * (Nat.totient q : ℝ) * Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) := by
  obtain ⟨c, hc, N₀, hbr⟩ := exists_modularGRHGapBridge ha
  exact ⟨c, hc, N₀, fun n hn ↦ andricaDiffModEq_lt_log_of_grh ha hbr hn⟩

/-- **T48.5 (Zero-Bridge All-`n` Modular Logarithmic Root-Gap Bound Under Solved GRH)**:
For every coprime progression `p ≡ a [MOD q]`, there exists `C > 0` such that
`andricaDiffModEq q a n ≤ C * log(q * p_n(q, a))` for **all** `n : ℕ`! -/
theorem exists_all_n_andricaDiffModEq_le_log_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      andricaDiffModEq q a n ≤
        C * Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) := by
  obtain ⟨c, hc, N₀, hbr⟩ := exists_eventually_andricaDiffModEq_lt_log_of_solvedGRH ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M₀ : ℝ := Real.sqrt (nthPrimeModEq q a N₀ : ℝ) / Real.log 2 + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  set C : ℝ := max ((c / 2) * (Nat.totient q : ℝ)) M₀
  have hC_pos : 0 < C := lt_of_lt_of_le hM₀_pos (le_max_right _ _)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hp2 : (2 : ℝ) ≤ (nthPrimeModEq q a n : ℝ) := by exact_mod_cast two_le_nthPrimeModEq ha n
  have hqp2 : (2 : ℝ) ≤ (q : ℝ) * (nthPrimeModEq q a n : ℝ) := by nlinarith
  have hlog_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) :=
    Real.log_le_log zero_lt_two hqp2
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) := hlog2.le.trans hlog_ge
  rcases le_or_gt N₀ n with hn_ge | hn_lt
  · exact (hbr n hn_ge).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
  · have hinf := Nat.infinite_setOfPred_prime_and_modEq (NeZero.ne q) ha
    have hsucc_le : nthPrimeModEq q a (n + 1) ≤ nthPrimeModEq q a N₀ :=
      (Nat.nth_strictMono hinf).monotone hn_lt
    have hdiff_le : andricaDiffModEq q a n ≤ Real.sqrt (nthPrimeModEq q a N₀ : ℝ) := by
      unfold andricaDiffModEq
      have h1 : Real.sqrt (nthPrimeModEq q a (n + 1) : ℝ) ≤ Real.sqrt (nthPrimeModEq q a N₀ : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hsucc_le)
      linarith [Real.sqrt_nonneg (nthPrimeModEq q a n : ℝ)]
    have hsqrt_le_M0 : Real.sqrt (nthPrimeModEq q a N₀ : ℝ) ≤ M₀ * Real.log 2 := by
      dsimp [M₀]
      rw [add_mul, div_mul_cancel₀ _ hlog2.ne']
      linarith
    calc andricaDiffModEq q a n
        ≤ Real.sqrt (nthPrimeModEq q a N₀ : ℝ) := hdiff_le
      _ ≤ M₀ * Real.log 2 := hsqrt_le_M0
      _ ≤ M₀ * Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ge hM₀_pos.le
      _ ≤ C * Real.log ((q : ℝ) * (nthPrimeModEq q a n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn

/-- **T48.6 (Complete Unconditional Discharge of `ModularSelbergSecondMomentBridge`)**:
Wires `exists_quarterLine_zero_factorization_of_char_grh` (`T47A`),
`psiOneChar_eq_smoothedPerron_vertical_two` (`T47B`), and
`exists_char_symSecondDiff_sharp_L2_of_factorization` (`T47C`) into
`exists_modularSelbergSecondMomentBridge_of_char_bounds`, eliminating the **final** modular GRH analytic
bridge predicate in `Andrica/PrimesInAP.lean`! -/
theorem exists_modularSelbergSecondMomentBridge {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ C : ℝ, 0 ≤ C ∧ ModularSelbergSecondMomentBridge q a C :=
  exists_modularSelbergSecondMomentBridge_of_char_bounds ha fun hGRH χ hχ ↦ by
    simpa [symSecondDiffPsiOneChar] using
      exists_char_symSecondDiff_sharp_L2_of_factorization χ
        (fun hx ↦ psiOneChar_eq_smoothedPerron_vertical_two hχ hx)
        (exists_quarterLine_zero_factorization_of_char_grh hχ hGRH)

open Classical in
/-- **T48.7 (Zero-Bridge Global All-`N` `O(log⁴ p_N(q, a))` Exception Sparsity in Every Coprime AP)**:
Direct specialization of `exists_modularSelbergSecondMomentBridge` + `card_not_andricaModEqAt_range_le_log_pow_four_of_grh`
under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem exists_card_not_andricaModEqAt_range_le_log_pow_four_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ AndricaModEqAt q a k) (Finset.range N)).card : ℝ) ≤
        C * (Real.log (2 * (nthPrimeModEq q a N : ℝ))) ^ 4 := by
  obtain ⟨C₀, hC₀, hSel⟩ := exists_modularSelbergSecondMomentBridge ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨C₀ / (4 * Real.log 2), by positivity,
    fun N ↦ card_not_andricaModEqAt_range_le_log_pow_four_of_grh ha hC₀ hSel N⟩

end Andrica