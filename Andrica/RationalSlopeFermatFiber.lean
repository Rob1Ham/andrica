import Andrica.Defs
import Mathlib.Data.Int.GCD

/-!
# Rational-Slope `(a, b)` Fermat Identity, Coprime 1D Goldbach Fiber & Exact AM–GM Gap (`T131`)

Establishes the exact `(a, b)` rational-slope Fermat anatomy of semiprimes `m = q₁ * q₂`:
1. `rational_slope_fermat_identity`:
   `4 * a * b * (q₁ * q₂) = (a * q₂ + b * q₁) ^ 2 - (a * q₂ - b * q₁) ^ 2`.
2. `coprime_linear_fiber_iff`:
   Whenever `1 ≤ a, b` and `Nat.Coprime a b`, two integer pairs `(q₁', q₂')` and `(q₁, q₂)` lie on the
   same `u_{ab}`-fiber `(a : ℤ) * q₂' + b * q₁' = a * q₂ + b * q₁` if and only if
   `∃ t : ℤ, q₁' = q₁ - a * t ∧ q₂' = q₂ + b * t`.
3. `rational_slope_am_gm_gap_eq`:
   Exact radical-rationalized AM–GM gap for `0 < a, b, q₁, q₂`:
   `(a * q₂ + b * q₁) - 2 * Real.sqrt (a * b * q₁ * q₂) = (a * q₂ - b * q₁) ^ 2 / ((a * q₂ + b * q₁) + 2 * Real.sqrt (a * b * q₁ * q₂))`.
-/

namespace Andrica

/-- **T131.1 (Rational-Slope `(a, b)` Fermat Difference-of-Squares Identity)**:
For all `a, b, q₁, q₂ : ℤ`, `4 a b (q₁ q₂) = (a q₂ + b q₁)^2 - (a q₂ - b q₁)^2`. -/
theorem rational_slope_fermat_identity (a b q₁ q₂ : ℤ) :
    4 * a * b * (q₁ * q₂) = (a * q₂ + b * q₁) ^ 2 - (a * q₂ - b * q₁) ^ 2 := by
  ring

/-- **T131.2 (Exact Coprime 1D Goldbach Progression on Rational-Slope `u_{ab}`-Fibers)**:
For `1 ≤ a, b` with `Nat.Coprime a b`, `a q₂' + b q₁' = a q₂ + b q₁` iff `q₁' = q₁ - a t` and `q₂' = q₂ + b t` for some `t : ℤ`. -/
theorem coprime_linear_fiber_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b)
    (q₁ q₂ q₁' q₂' : ℤ) :
    (a : ℤ) * q₂' + (b : ℤ) * q₁' = (a : ℤ) * q₂ + (b : ℤ) * q₁ ↔
      ∃ t : ℤ, q₁' = q₁ - (a : ℤ) * t ∧ q₂' = q₂ + (b : ℤ) * t := by
  constructor
  · intro heq
    have _ : 1 ≤ b := hb
    have hbez : (a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b = 1 := by
      have h := Nat.gcd_eq_gcd_ab a b
      rw [hcop] at h
      simpa [eq_comm] using h
    have hcross : (b : ℤ) * (q₁ - q₁') = (a : ℤ) * (q₂' - q₂) := by linarith
    let t : ℤ := (q₁ - q₁') * a.gcdA b + (q₂' - q₂) * a.gcdB b
    have hat : (a : ℤ) * t = q₁ - q₁' := by
      calc (a : ℤ) * t
          = (q₁ - q₁') * ((a : ℤ) * a.gcdA b) + ((a : ℤ) * (q₂' - q₂)) * a.gcdB b := by
              dsimp [t]; ring
        _ = (q₁ - q₁') * ((a : ℤ) * a.gcdA b) + ((b : ℤ) * (q₁ - q₁')) * a.gcdB b := by
              rw [hcross]
        _ = (q₁ - q₁') * ((a : ℤ) * a.gcdA b + (b : ℤ) * a.gcdB b) := by ring
        _ = q₁ - q₁' := by rw [hbez, mul_one]
    refine ⟨t, by linarith, ?_⟩
    have ha0 : (a : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ ha0
    calc (a : ℤ) * q₂'
        = (a : ℤ) * q₂ + (b : ℤ) * (q₁ - q₁') := by linarith
      _ = (a : ℤ) * q₂ + (b : ℤ) * ((a : ℤ) * t) := by rw [hat]
      _ = (a : ℤ) * (q₂ + (b : ℤ) * t) := by ring
  · rintro ⟨t, rfl, rfl⟩
    ring

/-- **T131.3 (Exact Radical-Rationalized Rational-Slope AM–GM Gap)**:
For `0 < a, b, q₁, q₂ : ℝ`, `(a q₂ + b q₁) - 2 √(a b q₁ q₂) = (a q₂ - b q₁)^2 / ((a q₂ + b q₁) + 2 √(a b q₁ q₂))`. -/
theorem rational_slope_am_gm_gap_eq {a b q₁ q₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (a * q₂ + b * q₁) - 2 * Real.sqrt (a * b * q₁ * q₂) =
      (a * q₂ - b * q₁) ^ 2 / ((a * q₂ + b * q₁) + 2 * Real.sqrt (a * b * q₁ * q₂)) := by
  have hden : 0 < (a * q₂ + b * q₁) + 2 * Real.sqrt (a * b * q₁ * q₂) := by positivity
  rw [eq_div_iff hden.ne']
  have hsq : Real.sqrt (a * b * q₁ * q₂) ^ 2 = a * b * q₁ * q₂ := Real.sq_sqrt (by positivity)
  calc (a * q₂ + b * q₁ - 2 * Real.sqrt (a * b * q₁ * q₂)) *
        (a * q₂ + b * q₁ + 2 * Real.sqrt (a * b * q₁ * q₂))
      = (a * q₂ + b * q₁) ^ 2 - 4 * Real.sqrt (a * b * q₁ * q₂) ^ 2 := by ring
    _ = (a * q₂ + b * q₁) ^ 2 - 4 * (a * b * q₁ * q₂) := by rw [hsq]
    _ = (a * q₂ - b * q₁) ^ 2 := by ring

end Andrica
