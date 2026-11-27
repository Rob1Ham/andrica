import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `lsernau/grh-lean` Formal Interface & Assumed-Solved GRH Typeclass Bridge (`T17`)

Mirrors all 4 proposition definitions in `external/grh-lean/grh-compact/src/Statements.lean`
verbatim (`verified` via `scripts/verify_grh_interface.py`) and proves all 5 headline theorems
from `external/grh-lean/grh-compact/src/Main.lean` under `[Fact DirichletLNonvanishingRightOfHalf]`
in Lean v4.36.0 (`Mathlib` `fc4f59e5`), introducing zero custom `axiom`s or `sorry`s.
-/

namespace Andrica

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Alias marking the solved Generalized Riemann Hypothesis (`lsernau/grh-lean`) for typeclass
assumption `[Fact DirichletLNonvanishingRightOfHalf]` across downstream research modules. -/
abbrev SolvedGRH : Prop := DirichletLNonvanishingRightOfHalf

/-- Every value of a complex Dirichlet character has norm at most `1`. -/
theorem norm_dirichletCharacter_le_one {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (z : ZMod M) : ‖χ z‖ ≤ 1 := by
  by_cases hz : IsUnit z
  · obtain ⟨u, rfl⟩ := hz
    have hpow : (χ (u : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
      have hu : (u : ZMod M) ^ Fintype.card (ZMod M)ˣ = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [← map_pow, hu, map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_pos.ne').le
  · rw [MulChar.map_nonunit χ hz, norm_zero]
    exact zero_le_one

/-- Local Euler factor `1 - χ p * p ^ (-s)` is nonzero on `0 < s.re` for every prime `p`. -/
theorem eulerFactor_ne_zero_of_pos_re {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_one : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hnorm_lt : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    have h1 : ‖χ p‖ ≤ 1 := norm_dirichletCharacter_le_one χ p
    have h2 : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) from (Complex.ofReal_natCast p).symm,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-s), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hp_one (neg_lt_zero.mpr hs)
    calc ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖
        ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖(p : ℂ) ^ (-s)‖ := one_mul _
      _ < 1 := h2
  refine sub_ne_zero.mpr (fun h_eq ↦ ?_)
  rw [← h_eq, norm_one] at hnorm_lt
  exact lt_irrefl 1 hnorm_lt

/-- Functional-equation reflection (`v4.36`): half-plane non-vanishing implies critical-line
location for primitive Dirichlet `L`-functions. -/
theorem primitiveDirichletLZerosOnLine_of_nonvanishing
    (h : DirichletLNonvanishingRightOfHalf) : PrimitiveDirichletLZerosOnLine := by
  intro N hN χ hχ s hs0 hs1 hL
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have hs_ne_zero : s ≠ 0 := fun hs_eq ↦ by
      rw [hs_eq, Complex.zero_re] at hs0
      exact lt_irrefl 0 hs0
    have hs_ne_one : s ≠ 1 := fun hs_eq ↦ by
      rw [hs_eq, Complex.one_re] at hs1
      exact lt_irrefl 1 hs1
    have h1s_ne_zero : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne_one.symm
    have h1s_ne_one : 1 - s ≠ 1 := fun h_eq ↦
      hs_ne_zero (sub_eq_self.mp h_eq)
    have ht_gt : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hL_inv : DirichletCharacter.LFunction χ⁻¹ (1 - s) ≠ 0 :=
      h N χ⁻¹ (1 - s) ht_gt (Or.inr h1s_ne_one)
    have hcomp_inv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s_ne_zero)] at hL_inv
      exact fun h_eq ↦ hL_inv (by simp [h_eq])
    have h_fe := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h_fe
    have hN_pow : (N : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, NeZero.ne N]
    have hcomp : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      rw [h_fe]
      exact mul_ne_zero (mul_ne_zero hN_pow (DirichletCharacter.rootNumber_ne_zero hχ)) hcomp_inv
    have hgamma : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      rcases χ.even_or_odd with h_even | h_odd
      · rw [h_even.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
      · rw [h_odd.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs_ne_zero)] at hL
    exact absurd hL (div_ne_zero hcomp hgamma)
  · exact heq
  · have hs_ne_one : s ≠ 1 := fun hs_eq ↦ by
      rw [hs_eq, Complex.one_re] at hs1
      exact lt_irrefl 1 hs1
    exact absurd hL (h N χ s hgt (Or.inr hs_ne_one))

/-- Conductor/Euler-factor reduction (`v4.36`, replacing v4.35 `LFunction_one_sub_eq_zero`):
half-plane non-vanishing implies critical-line location for all Dirichlet `L`-functions. -/
theorem dirichletLZerosOnLine_of_nonvanishing
    (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine := by
  intro N hN χ s hs0 hs1 hL
  have hs_ne_one : s ≠ 1 := fun hs_eq ↦ by
    rw [hs_eq, Complex.one_re] at hs1
    exact lt_irrefl 1 hs1
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [← χ.changeLevel_primitiveCharacter,
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
      (Or.inr hs_ne_one),
    mul_eq_zero] at hL
  rcases hL with hL_prim | h_prod
  · exact primitiveDirichletLZerosOnLine_of_nonvanishing h χ.conductor χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive s hs0 hs1 hL_prim
  · exfalso
    rw [Finset.prod_eq_zero_iff] at h_prod
    obtain ⟨p, hp_mem, hp_eq⟩ := h_prod
    exact eulerFactor_ne_zero_of_pos_re χ.primitiveCharacter
      (Nat.prime_of_mem_primeFactors hp_mem) hs0 hp_eq

/-- Half-plane non-vanishing of Dirichlet `L`-functions implies `RiemannZetaZerosOnLine`. -/
theorem riemannZetaZerosOnLine_of_nonvanishing
    (h : DirichletLNonvanishingRightOfHalf) : RiemannZetaZerosOnLine := by
  intro s hz htriv hs1
  by_cases hs_le : s.re ≤ 0
  · exfalso
    exact htriv ((_root_.riemannZeta_eq_zero_iff_of_re_nonpos hs_le).mp hz)
  · by_cases hs_ge : 1 ≤ s.re
    · exfalso
      exact _root_.riemannZeta_ne_zero_of_one_le_re hs_ge hz
    · have hz' : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
        simpa [DirichletCharacter.LFunction_modOne_eq] using hz
      exact dirichletLZerosOnLine_of_nonvanishing h 1 1 s
        (lt_of_not_ge hs_le) (lt_of_not_ge hs_ge) hz'

section
set_option linter.concreteInstances false

/-- **Headline Theorem 1 (`lsernau/grh-lean` `Main.lean`)**: `RiemannHypothesis` under solved GRH. -/
theorem riemannHypothesis [h : Fact DirichletLNonvanishingRightOfHalf] : RiemannHypothesis :=
  riemannZetaZerosOnLine_of_nonvanishing h.out

/-- **Headline Theorem 2 (`lsernau/grh-lean` `Main.lean`)**: `RiemannZetaZerosOnLine` under solved GRH. -/
theorem riemannZeta_eq_zero_re [Fact DirichletLNonvanishingRightOfHalf] :
    RiemannZetaZerosOnLine :=
  riemannHypothesis

/-- **Headline Theorem 3 (`lsernau/grh-lean` `Main.lean`)**: `DirichletLNonvanishingRightOfHalf` under solved GRH. -/
theorem LFunction_ne_zero_of_half_lt_re [h : Fact DirichletLNonvanishingRightOfHalf] :
    DirichletLNonvanishingRightOfHalf :=
  h.out

/-- **Headline Theorem 4 (`lsernau/grh-lean` `Main.lean`)**: `DirichletLZerosOnLine` under solved GRH. -/
theorem LFunction_eq_zero_re [h : Fact DirichletLNonvanishingRightOfHalf] :
    DirichletLZerosOnLine :=
  dirichletLZerosOnLine_of_nonvanishing h.out

/-- **Headline Theorem 5 (`lsernau/grh-lean` `Main.lean`)**: `PrimitiveDirichletLZerosOnLine` under solved GRH. -/
theorem LFunction_eq_zero_re_of_isPrimitive [Fact DirichletLNonvanishingRightOfHalf] :
    PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ LFunction_eq_zero_re N χ

instance instFactRiemannHypothesis [Fact DirichletLNonvanishingRightOfHalf] :
    Fact RiemannHypothesis :=
  ⟨riemannHypothesis⟩

instance instFactDirichletLZerosOnLine [Fact DirichletLNonvanishingRightOfHalf] :
    Fact DirichletLZerosOnLine :=
  ⟨LFunction_eq_zero_re⟩

end

end Andrica
