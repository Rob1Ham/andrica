import Andrica.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Task `T14` — `lsernau/grh-lean` Dirichlet GRH & Zero-Free Hierarchy (`Track F`)

Prove all three theorems below without `sorry`, `axiom`, or `native_decide`, keeping their exact
signatures unchanged. Consult `research/mathlib_kb/07_rh_grh_lfunctions.md` first!
-/

namespace Andrica

/-- **Generalized Riemann Hypothesis for Dirichlet L-functions** (critical-strip form, matching
`LFunction_eq_zero_re` in `lsernau/grh-lean`, Nov 2026). -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- **Generalized Riemann Hypothesis for Dirichlet L-functions** (half-plane non-vanishing form,
matching `LFunction_ne_zero_of_half_lt_re` in `lsernau/grh-lean`, Nov 2026). -/
def DirichletGRHHalfPlane : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- **T14a**: Critical-strip `DirichletGRH` combined with Hadamard–de la Vallée Poussin
non-vanishing on `Re s ≥ 1` (`DirichletCharacter.LFunction_ne_zero_of_one_le_re`) implies
half-plane non-vanishing `DirichletGRHHalfPlane`. -/
theorem dirichletGRHHalfPlane_of_dirichletGRH (hGRH : DirichletGRH) :
    DirichletGRHHalfPlane := by
  intro N _ χ s hs hχs
  by_cases h1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs h1
  · intro hz
    have hlt : s.re < 1 := lt_of_not_ge h1
    have hpos : 0 < s.re := by linarith
    have heq := hGRH N χ s hpos hlt hz
    linarith

/-- **T14b**: Under `RiemannHypothesis`, `riemannZeta s ≠ 0` on the open half-plane `1 / 2 < s.re`
away from the simple pole `s = 1`. -/
theorem riemannZeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have heq := hRH s hz htriv hs1
  linarith

/-- **T14c**: `DirichletGRH` implies Mathlib's `RiemannHypothesis` (specializing modulus `N = 1`
via `DirichletCharacter.LFunction_modOne_eq` on `0 < s.re < 1`, `_root_.riemannZeta_ne_zero_of_one_le_re`
on `1 ≤ s.re`, and `riemannZeta_one_sub` applied at `t = 1 - s` together with `riemannZeta_zero`,
`Complex.Gamma_ne_zero_of_re_pos`, and `Complex.cos_eq_zero_iff` on `s.re ≤ 0`). -/
theorem riemannHypothesis_of_dirichletGRH (hGRH : DirichletGRH) :
    RiemannHypothesis := by
  intro s hz htriv hs1
  by_cases h1 : 1 ≤ s.re
  · exact absurd hz (_root_.riemannZeta_ne_zero_of_one_le_re h1)
  · have hlt : s.re < 1 := lt_of_not_ge h1
    by_cases hpos : 0 < s.re
    · exact hGRH 1 (1 : DirichletCharacter ℂ 1) s hpos hlt (by simpa using hz)
    · exfalso
      have hsle : s.re ≤ 0 := le_of_not_gt hpos
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [riemannZeta_zero] at hz
        norm_num at hz
      let t : ℂ := 1 - s
      have htre : 1 ≤ t.re := by
        simp only [t, Complex.sub_re, Complex.one_re]
        linarith
      have htpos : 0 < t.re := by linarith
      have ht_nat : ∀ n : ℕ, t ≠ -n := by
        intro n hn
        have hre := congr_arg Complex.re hn
        simp only [t, Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht1 : t ≠ 1 := by
        intro h
        apply hs0
        have : s = 1 - t := by simp [t]
        rw [h, sub_self] at this
        exact this
      have hfe := riemannZeta_one_sub ht_nat ht1
      have h1t : 1 - t = s := by simp [t]
      rw [h1t, hz] at hfe
      have h2pi : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 := by
        intro h
        have hbase : (2 * (Real.pi : ℂ)) = 0 := ((Complex.cpow_eq_zero_iff _ _).mp h).1
        have hpi0 : (Real.pi : ℂ) = 0 := by
          have : (2 : ℂ) ≠ 0 := by norm_num
          exact (mul_eq_zero.mp hbase).resolve_left this
        exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi0)
      have hgamma : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos htpos
      have hzeta : riemannZeta t ≠ 0 := _root_.riemannZeta_ne_zero_of_one_le_re htre
      have hcos : Complex.cos ((Real.pi : ℂ) * t / 2) = 0 := by
        have hprod := hfe.symm
        simp only [mul_eq_zero] at hprod
        rcases hprod with (((h | h) | h) | h) | h
        · exfalso; norm_num at h
        · exact absurd h h2pi
        · exact absurd h hgamma
        · exact h
        · exact absurd h hzeta
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have ht_eq : t = 2 * (k : ℂ) + 1 := by
        have hk2 : (Real.pi : ℂ) * t = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) := by
          linear_combination 2 * hk
        rw [mul_comm (2 * (k : ℂ) + 1) (Real.pi : ℂ)] at hk2
        exact mul_left_cancel₀ hpi hk2
      have hs_k : s = -2 * (k : ℂ) := by
        have h1s : s = 1 - t := by simp [t]
        rw [h1s, ht_eq]
        ring
      have hk_pos : 1 ≤ k := by
        have hre : s.re = -2 * (k : ℝ) := by
          rw [hs_k]
          simp
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by linarith
        have hk_ne : k ≠ 0 := by
          rintro rfl
          apply hs0
          simpa using hs_k
        have hk_gt0 : 0 < k := lt_of_le_of_ne (by exact_mod_cast hk_nonneg) (Ne.symm hk_ne)
        omega
      have hn_cast : ((k - 1).toNat : ℂ) + 1 = (k : ℂ) := by
        have hk_int : ((k - 1).toNat : ℤ) + 1 = k := by omega
        exact_mod_cast hk_int
      refine htriv ⟨(k - 1).toNat, ?_⟩
      rw [hn_cast]
      exact hs_k

end Andrica
