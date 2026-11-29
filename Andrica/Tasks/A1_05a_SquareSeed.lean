import Andrica.Tasks.A1_04f_SquareRecurrence

namespace Andrica

/-- Isolate the product energy in the last square root of the length recurrence. -/
theorem dirichlet_product_integral_normalized_recurrence
    (M : Finset ℕ) (N u : ℕ) (hu : 0 < u) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T)
    (ha : ∀ m ∈ M, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 N, ‖b n‖ ≤ 1) :
    (∫ t in 0..T, ‖dirichletOn M a t * dirichletOn (Finset.Icc 1 N) b t‖^2) ≤
      416*(N : ℝ)^2*(M.card : ℝ)^2 + 13*((N : ℝ)/u)*(T*(M.card : ℝ)^2) +
      (13*Real.pi^3*Real.sqrt 273)*((N : ℝ)/u)*(maxDivisorsToSquare u : ℝ)*
        Real.sqrt ((M.card : ℝ)*T*nearProductEnergy M (u^2) T) := by
  apply (dirichlet_product_integral_sqrt_recurrence M N u hu a b hT hM ha hb).trans_eq
  let R : ℝ := M.card
  let D : ℝ := maxDivisorsToSquare u
  let E := nearProductEnergy M (u^2) T
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hs : Real.sqrt ((21*T*R)*(13*Real.pi^2*D^2*E)) =
      Real.sqrt 273 * (Real.pi*D) * Real.sqrt (R*T*E) := by
    rw [show (21*T*R)*(13*Real.pi^2*D^2*E) = 273*((Real.pi*D)^2*(R*T*E)) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 273),
      Real.sqrt_mul (sq_nonneg (Real.pi*D)), Real.sqrt_sq (mul_nonneg Real.pi_pos.le hD)]
    ring
  change 416*(N : ℝ)^2*R^2 + 13*((N : ℝ)/u)*(T*R^2 +
    Real.pi^2*Real.sqrt ((21*T*R)*(13*Real.pi^2*D^2*E))) = _
  rw [hs]
  dsimp only [R, D, E]
  ring

/-- The positive energy at an exact square length absorbs its own square root. -/
theorem nearProductEnergy_square_seed
    (M : Finset ℕ) (u : ℕ) (hu : 0 < u) {T : ℝ} (hT : 0 < T)
    (hM : ∀ m ∈ M, 0 < m ∧ (m : ℝ) ≤ T) (hTu : T ≤ (u : ℝ)^3) :
    nearProductEnergy M (u^2) T ≤ 858*(u : ℝ)^4*(M.card : ℝ)^2 +
      (13*Real.pi^3*Real.sqrt 273)^2*(u : ℝ)^2*(M.card : ℝ)*T*(maxDivisorsToSquare u : ℝ)^2 := by
  let R : ℝ := M.card
  let D : ℝ := maxDivisorsToSquare u
  let C := 13*Real.pi^3*Real.sqrt 273
  let E := nearProductEnergy M (u^2) T
  let A := C*(u : ℝ)*D*Real.sqrt (R*T)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hE : 0 ≤ E :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hrec := dirichlet_product_integral_normalized_recurrence M (u^2) u hu
    (fun _ ↦ 1) (fun _ ↦ 1) hT hM (by simp) (by simp)
  change E ≤ 416*((u^2 : ℕ) : ℝ)^2*R^2 + 13*(((u^2 : ℕ) : ℝ)/u)*(T*R^2) +
    C*(((u^2 : ℕ) : ℝ)/u)*D*Real.sqrt (R*T*E) at hrec
  rw [Nat.cast_pow, show (u : ℝ)^2/u = u by field_simp, Real.sqrt_mul (mul_nonneg hR hT.le)] at hrec
  have hcubic := mul_le_mul_of_nonneg_left hTu
    (show 0 ≤ 13*(u : ℝ)*R^2 by positivity)
  have hlinear : E ≤ 429*(u : ℝ)^4*R^2 + A*Real.sqrt E := by
    dsimp only [A]
    linarith only [hrec, hcubic]
  calc
    E ≤ 2*(429*(u : ℝ)^4*R^2) + A^2 := by
      linarith only [hlinear, sq_nonneg (A-Real.sqrt E), Real.sq_sqrt hE]
    _ = _ := by
      dsimp only [A]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hR hT.le)]
      dsimp only [C, R, D]
      ring

end Andrica
